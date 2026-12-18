"""Protocol tests, plus small end-to-end checks for solvers on PATH."""

import shutil
import subprocess
import unittest
from unittest.mock import patch

if __package__:
    from .solver import SolverError, local_stp, run_solver
else:
    from solver import SolverError, local_stp, run_solver


QUERY = """(set-logic QF_BV)
(set-option :produce-models true)
(declare-fun x () (_ BitVec 1))
(declare-fun val () (_ BitVec 16))
(assert (= x #b1))
(assert (= val (_ bv31 16)))
(check-sat)
(get-model)
(exit)
"""
GET_VALUE = QUERY.replace("(get-model)", "(get-value (x val))")
EXPECTED = ("sat", {"x": 1, "val": 31})


class ProtocolTests(unittest.TestCase):
    def reply(self, stdout, code=0, stderr="", name="stp", query=QUERY):
        result = subprocess.CompletedProcess([], code, stdout, stderr)
        with patch.object(subprocess, "run", return_value=result) as run:
            value = run_solver(query, name, 5)
        self.command = run.call_args
        return value

    def test_stp(self):
        output = "sat\n((|val| (_ bv31 16))\n(x #b1))\n"
        for query in (QUERY, GET_VALUE):
            self.assertEqual(self.reply(output, 10, query=query), EXPECTED)
            self.assertEqual(self.command.args[0], ["stp", "--SMTLIB2"])
            self.assertEqual(self.command.kwargs["input"], GET_VALUE)

    def test_stp_simple(self):
        output = "sat\n(\n( |x|  #b1 )\n( |val|  #x001F )\n)\n"
        self.assertEqual(self.reply(output, name="/test/stp_simple"), EXPECTED)
        self.assertEqual(self.command.args[0], ["/test/stp_simple"])
        # STP 2.4.1 can print zero assignments even after an unsat answer.
        unsat = "unsat\n(\n( |x|  #b0 )\n( |val|  #x0000 )\n)\n"
        self.assertEqual(self.reply(unsat, name="stp_simple"), ("unsat", {}))

    def test_z3(self):
        output = """sat
        (
          (define-fun |x| () (_ BitVec 1)
            #b1)
          (define-fun val () (_ BitVec 16) #x001f)
        )"""
        self.assertEqual(self.reply(output, name="/test/z3"), EXPECTED)
        self.assertEqual(self.command.args[0], ["/test/z3", "-in", "-smt2"])
        self.assertEqual(self.command.kwargs["input"], QUERY)

    def test_no_model(self):
        self.assertEqual(self.reply("unsat\n", 20), ("unsat", {}))
        self.assertEqual(self.reply("unknown\n"), ("unknown", {}))
        for status in ("unsat", "unknown"):
            output = status + '\n(error "line 8 column 10: model is not available")\n'
            self.assertEqual(self.reply(output, 1, name="z3"), (status, {}))
        self.assertEqual(self.reply("sat\n", query=QUERY.replace("(get-model)", "")), ("sat", {}))

    def test_bad_replies(self):
        for stdout, code, stderr in [
            ("unsat\n", 1, ""),
            ("unsat\n", 10, ""),
            ("unsat\n", 0, "ERROR: syntax error"),
            ('(error "bad syntax")\nunsat\n(error "model is not available")', 1, ""),
            ("unsupported\nunsat\n", 0, ""),
            ("sat\nunsat\n", 0, ""),
            ("sat\n((x #b1))", 0, ""),
            ("sat\n((x #b1) (val #b1))", 0, ""),
            ("sat\n((x #b1) (x #b0) (val #x001f))", 0, ""),
            ("sat\n((x (_ bv2 1)) (val #x001f))", 0, ""),
        ]:
            with self.subTest(stdout=stdout, code=code), self.assertRaises(SolverError):
                self.reply(stdout, code, stderr)

    def test_timeout_and_missing_solver(self):
        with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("stp", 1)):
            self.assertEqual(run_solver(QUERY, "stp", 1), ("timeout", {}))
        with patch.object(subprocess, "run", side_effect=FileNotFoundError):
            with self.assertRaises(SolverError):
                run_solver(QUERY, "missing", None)


class InstalledSolverTests(unittest.TestCase):
    def check_solver(self, solver):
        for query in (QUERY, GET_VALUE):
            self.assertEqual(run_solver(query, solver, 5), EXPECTED)
            unsat = query.replace("(check-sat)", "(assert false)\n(check-sat)")
            self.assertEqual(run_solver(unsat, solver, 5), ("unsat", {}))
        with self.assertRaises(SolverError):
            run_solver(QUERY.replace("= x #b1", "= x true"), solver, 5)

    @unittest.skipUnless(shutil.which("stp"), "STP not on PATH")
    def test_stp(self):
        self.check_solver("stp")

    @unittest.skipUnless(shutil.which("stp_simple") or local_stp(), "stp_simple not installed")
    def test_stp_simple(self):
        self.check_solver(shutil.which("stp_simple") or local_stp())

    @unittest.skipUnless(shutil.which("z3"), "Z3 not on PATH")
    def test_z3(self):
        self.check_solver("z3")


if __name__ == "__main__":
    unittest.main()
