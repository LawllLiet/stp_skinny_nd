"""Regression checks for sizing, exact threshold search and complete witnesses."""

from contextlib import redirect_stdout
from io import StringIO
import json
from math import log2
from pathlib import Path
import shutil
import tempfile
import unittest

from model_stp import Model, build_model, bv16, conditions, count
from solve_stp import (THRESHOLDS, default_solver, main, maximize, solve_split,
                       summary, verify_result)
from solver import run_solver


class ModelTests(unittest.TestCase):
    def test_queries_are_independent(self):
        model = build_model(3, 2, 0)
        base = model.smt()
        self.assertNotIn("(assert (= N_L (_ bv", base)
        self.assertNotIn("bvsub", base)
        self.assertNotIn("bvsge", base)
        self.assertNotIn("get-value", base)
        self.assertIn("(assert (= N_L (_ bv2 16)))", model.smt((10, 1, 2)))
        self.assertEqual(base, model.smt())
        self.assertEqual(count([]), "(_ bv0 16)")
        self.assertEqual(count(["b", "b"]), "(bvadd ((_ zero_extend 15) b) ((_ zero_extend 15) b))")

    def test_upper_round_bound_and_counter_lengths(self):
        m = build_model(128, 127, 0, False)
        self.assertEqual({name: len(bits) for name, bits in m.counters.items()}, {
            "I_b": 16, "I_r": 16, "K_b": 48, "K_r": 48,
            "E_b": 2040, "E_r": 2040, "D_b": 1024, "D_r": 1024,
            "G_B": 2032, "G_R": 2032, "G_BR": 2032, "N_L": 2048, "M": 16,
        })
        self.assertIn("TK3_128_15_r", m.widths)
        self.assertNotIn("X_128_0_b", m.widths)
        self.assertNotIn("P_0_0_w", m.widths)
        self.assertNotIn("mc_0_0_b_e1", m.widths)
        self.assertNotIn("g_0_0_B", m.widths)

    def test_invalid_parameters(self):
        for split in ((1, 0, 0), (129, 0, 1), (2, 1, 1), (3, -1, 0), (3, 0, 3)):
            with self.assertRaises(ValueError):
                build_model(*split)
        for query in ((0, 0, 0), (17, 0, 0), (1, -1, 1), (1, 0, 3)):
            with self.assertRaises(ValueError):
                conditions(*query)


def witness(k, n0):
    return {"score": {"k": k, "n0": n0}}


class SearchTests(unittest.TestCase):
    def test_every_possible_optimum(self):
        alpha = log2(3) / 4
        scores = [k - n0 * alpha for k, n0 in THRESHOLDS]
        self.assertEqual(len(set(scores)), 48)
        self.assertEqual(scores, sorted(scores))
        for cap in range(48):
            def probe(params):
                k, n0, n = params
                if n == 2 and k - n0 * alpha <= scores[cap]:
                    return "sat", witness(k, n0)
                return "unsat", None

            self.assertEqual(maximize(probe), ("optimal", witness(*THRESHOLDS[cap])))
        self.assertEqual(maximize(lambda p: ("unsat", None)), ("unsat", None))

    def test_unknown_may_be_resolved_by_another_lin_count(self):
        def probe(params):
            if params[2] == 1:
                return "sat", witness(16, 0)
            return "unknown", None
        self.assertEqual(maximize(probe), ("optimal", witness(16, 0)))
        self.assertEqual(maximize(lambda p: ("unknown" if p[2] == 1 else "unsat", None)),
                         ("unknown", None))

    def test_timeout_retains_witness_without_claiming_optimality(self):
        self.assertEqual(maximize(lambda p: ("timeout", None)), ("unknown", None))
        answers = iter([("sat", witness(10, 2)), ("timeout", None)])
        status, best = maximize(lambda p: next(answers))
        self.assertEqual((status, best), ("feasible_unproven", witness(10, 2)))
        results = [dict(best, status="optimal"), {"status": "unknown"}]
        self.assertEqual(summary(results)["status"], "feasible_unproven")
        self.assertEqual(summary([{"status": "unknown"}, {"status": "unsat"}])["status"], "unknown")


SOLVER = default_solver()


@unittest.skipUnless(shutil.which(SOLVER), "STP or Z3 required")
class IntegrationTests(unittest.TestCase):
    def test_threshold_boundaries(self):
        # At k=10 and n0=1, n=2 raises only the two key bounds to 11.
        for n, blue, red, match, status in (
            (0, 10, 10, 10, "sat"), (1, 10, 10, 10, "sat"),
            (2, 10, 11, 10, "unsat"), (2, 11, 10, 10, "unsat"),
            (2, 11, 11, 10, "sat"), (2, 11, 11, 9, "unsat"),
        ):
            m = Model()
            for name, value in dict(K_b=blue, K_r=red, M=match, N_L=n,
                                    D_b=0, D_r=0, G_R=0, G_B=0, G_BR=0).items():
                m.declare(name, 16)
                m.equal(name, bv16(value))
            self.assertEqual(run_solver(m.smt((10, 1, n)), SOLVER, 5)[0], status)

    def test_wrapping_split_both_directions_and_guess(self):
        for gnd in (True, False):
            model = build_model(4, 3, 1, gnd)
            model.assertions.append("(= g_0_0_BR #b1)")
            result = solve_split(model, 4, 3, 1, gnd, SOLVER, 10, (1, 1, 2))
            self.assertEqual(result["status"], "sat" if gnd else "unsat")
            if gnd:
                self.assertEqual(verify_result(result), result["score"])
                self.assertEqual(result["values"]["N_L"], 2)
                self.assertGreaterEqual(result["values"]["G_BR"], 1)
                result["values"]["G_BR"] += 1
                with self.assertRaisesRegex(ValueError, "G_BR"):
                    verify_result(result)

    def test_cli_export_all_and_verify(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            args = ["--outdir", tmp, "--tr", "2", "--no-gnd"]
            self.assertEqual(main(args + ["--write-only", "--solver", "missing"]), 0)
            self.assertTrue((Path(tmp) / "TR2_ini0_mat1_no_gnd_base.smt2").is_file())
            self.assertEqual(main(args + ["--all", "--solver", SOLVER, "--time", "10"]), 0)
            report = json.loads((Path(tmp) / "Result_TR2_no_gnd.json").read_text())
            self.assertEqual(report["status"], "optimal")
            self.assertEqual(len(report["splits"]), 2)
            for i in (0, 1):
                stem = Path(tmp) / f"TR2_ini{i}_mat{1-i}_no_gnd"
                path = stem.with_suffix(".json")
                self.assertEqual(main(["--verify", str(path)]), 0)
                result = json.loads(path.read_text())
                self.assertEqual(result["score"]["objective"], 16)
                self.assertIn("匹配端点", stem.with_suffix(".txt").read_text())
                self.assertIn("get-value", stem.with_suffix(".smt2").read_text())
                result["values"]["TK3_2_0_r"] ^= 1
                with self.assertRaises(ValueError):
                    verify_result(result)


if __name__ == "__main__":
    unittest.main()
