"""Exercise the emitted Boolean formulas directly, without a solver."""
from functools import reduce
from itertools import product
import operator
import re
import unittest

from audit import CHOICES, FWD_ROWS, INV_ROWS, match_rank, mc_reference
from model_stp import Model, match_degree, matching, mc


def truth_table(names):
    """Bit i of a Python integer represents row i of a Boolean truth table."""
    full = (1 << (1 << len(names))) - 1
    # Variable j alternates runs of 2**j zeros with runs of 2**j ones.
    bits = {name: full ^ (full // (1 + (1 << (1 << j))))
            for j, name in enumerate(names)}
    bits.update({"#b0": 0, "#b1": full, "true": full, "false": 0})
    return full, bits


def evaluate(assertions, bits, full):
    """Evaluate the one-bit SMT-LIB subset on all rows in parallel."""
    def read(token):
        if token != "(":
            return bits[token]
        op = next(tokens)
        args = [read(t) for t in iter(tokens.__next__, ")")]
        if op == "and":
            return reduce(operator.and_, args, full)
        if op == "or":
            return reduce(operator.or_, args, 0)
        if op == "not":
            return ~args[0]
        if op == "=":
            return ~(args[0] ^ args[1])
        if op == "=>":
            return ~args[0] | args[1]
        raise ValueError(op)

    result = full
    for expression in assertions:
        tokens = iter(re.findall(r"\(|\)|[^()\s]+", expression))
        result &= read(next(tokens))
        if next(tokens, None) is not None:
            raise ValueError(expression)
    return result


def column(m, prefix):
    return [m.cell(f"{prefix}{j}") for j in range(4)]


class LocalTests(unittest.TestCase):
    def test_mc(self):
        for inverse, q in product((False, True), "br"):
            m = Model()
            mc(m, column(m, "i"), column(m, "o"), "mc", inverse=inverse)
            rows = INV_ROWS if inverse else FWD_ROWS
            # All 2**16 assignments of outputs, costs and selector bits, including
            # absent and multiple selectors. Keep the other color inactive.
            full, bits = truth_table(
                [f"o{j}_{c}" for c in (q, "w") for j in range(4)]
                + [f"mc_{q}_e1", f"mc_{q}_e2"] + [f"mc_{q}_z{z}" for z in CHOICES])
            other = "r" if q == "b" else "b"
            bits.update({f"o{j}_{other}": 0 for j in range(4)})
            bits.update({f"mc_{other}_{k}": 0 for k in ("e1", "e2")})
            bits.update({f"mc_{other}_z{z}": full if z == "0" else 0 for z in CHOICES})
            count = 0
            for src in product(("", q, "w"), repeat=4):
                bits.update({f"i{j}_{c}": full if c in cell else 0
                             for j, cell in enumerate(src) for c in "bwr"})
                white = sum(1 << j for j, c in enumerate(src) if c == "w")
                out_w = sum(1 << j for j, row in enumerate(rows) if row & white)
                expected = 0
                for i, z in enumerate(CHOICES):
                    try:
                        out = mc_reference(src, q, z, inverse)
                    except ValueError:
                        continue
                    count += 1
                    out_q = sum(1 << j for j, active in enumerate(out) if active)
                    unary = 0 if z == "0" else (1 << len(z)) - 1
                    index = out_q | (out_w << 4) | (unary << 8) | (1 << (10 + i))
                    expected |= 1 << index
                actual = evaluate(m.assertions, bits, full)
                self.assertTrue(actual == expected, (inverse, q, src, (actual ^ expected).bit_length() - 1))
            self.assertEqual(count, 117)

    def test_matching(self):
        m = Model()
        matching(m, column(m, "i"), column(m, "o"), 0)
        names = [f"{p}{j}_w" for p in "io" for j in range(4)]
        full, bits = truth_table(names + [f"match_0_{h}" for h in range(1, 5)])
        expected = 0
        for mask in range(256):
            whites = tuple((mask >> i) & 1 for i in range(8))
            degree = match_rank(whites)
            self.assertEqual(match_degree(whites), degree, whites)
            expected |= 1 << (mask | (((1 << degree) - 1) << 8))
        self.assertEqual(evaluate(m.assertions, bits, full), expected)


if __name__ == "__main__":
    unittest.main()
