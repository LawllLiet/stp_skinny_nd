"""Check all output and control assignments for legal input colors."""
from itertools import product
import unittest

from model_stp import Model, art, gnd, sc, xor_gate
from test_local import evaluate, truth_table


COLORS = ("", "b", "r", "br", "w")


def art_options(inputs):
    """Enumerate the colors to remove, then charge each to its owner."""
    if "w" in inputs:
        yield "w", (0, 0, 0, 0)
        return
    present = "".join(inputs)
    for removed in ("", "b", "r", "br"):
        if any(present.count(q) < 2 for q in removed):
            continue
        color = "".join(q for q in "br" if q in present and q not in removed)
        costs = tuple(int(q in removed and (q in inputs[0]) == enc)
                      for q in "br" for enc in (True, False))
        yield color, costs


class GateTests(unittest.TestCase):
    def check_gate(self, model, inputs, controls, options):
        full, bits = truth_table(["out_b", "out_w", "out_r", *controls])
        for name, color in inputs.items():
            bits.update({f"{name}_{q}": full if q in color else 0 for q in "bwr"})
        expected = 0
        for color, flags in options:
            row = [q in color for q in "bwr"] + list(flags)
            expected |= 1 << sum(value << i for i, value in enumerate(row))
        self.assertEqual(evaluate(model.assertions, bits, full), expected, inputs)

    def test_sc(self):
        m = Model()
        sc(m, m.cell("x"), m.cell("out"), "lin")
        for color in COLORS:
            options = [("w", (0,)), ("br", (1,))] if color == "br" else [(color, (0,))]
            self.check_gate(m, {"x": color}, ["lin"], options)

    def test_art(self):
        m = Model()
        names = ("x", "k1", "k2", "k3")
        art(m, m.cell("x"), [m.cell(k) for k in names[1:]], m.cell("out"), "art")
        controls = ["art_b_e", "art_b_k", "art_r_e", "art_r_k"]
        for colors in product(COLORS, repeat=4):
            self.check_gate(m, dict(zip(names, colors)), controls, art_options(colors))

    def test_state_xor(self):
        m = Model()
        xor_gate(m, [m.cell("x"), m.cell("y")], m.cell("out"), "xor")
        for colors in product(COLORS, repeat=2):
            options = [(c, (e1 + k1, e2 + k2))
                       for c, (e1, k1, e2, k2) in art_options(colors)]
            self.check_gate(m, dict(zip(("x", "y"), colors)), ["xor_b_e", "xor_r_e"], options)

    def test_gnd(self):
        for enabled in (False, True):
            m = Model()
            gnd(m, m.cell("x"), m.cell("out"), "g", enabled=enabled)
            for color in COLORS:
                options = [(color, (0, 0, 0))]
                if enabled and color == "w":
                    options += [("b", (1, 0, 0)), ("r", (0, 1, 0)), ("br", (0, 0, 1))]
                self.check_gate(m, {"x": color}, ["g_B", "g_R", "g_BR"], options)


if __name__ == "__main__":
    unittest.main()
