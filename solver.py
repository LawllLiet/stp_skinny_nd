"""Run a single SMT-LIB2 query on STP or Z3, reading scalar bit-vectors."""

from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from typing import Optional


class SolverError(RuntimeError):
    """The solver failed, or its response is not a usable answer."""


def local_stp():
    path = Path(__file__).resolve().parent / ".tools" / "bin" / "stp_simple"
    if sys.platform == "darwin" and platform.machine() == "arm64" and path.is_file():
        return str(path)
    return None


def default_solver():
    return (shutil.which("stp") or shutil.which("stp_simple") or local_stp()
            or shutil.which("z3") or "stp")


_NAME = r"\|[^|]+\||[^\s()|]+"
_DECL = re.compile(
    rf"\(\s*declare-fun\s+({_NAME})\s+\(\s*\)\s+\(_\s+BitVec\s+(\d+)\s*\)\s*\)"
)
_MODEL = re.compile(r"\(\s*get-model\s*\)")
_GET_VALUE = re.compile(r"\(\s*get-value\s*\(")
# STP get-value pairs and Z3 get-model definitions, including multiline ones.
_VALUE = re.compile(
    rf"\(\s*(?:define-fun\s+)?({_NAME})\s+"
    r"(?:\(\s*\)\s+\(_\s+BitVec\s+\d+\s*\)\s+)?"
    r"(#b[01]+|#x[0-9a-fA-F]+|\(_\s+bv\d+\s+\d+\s*\))\s*\)"
)
_NO_MODEL = re.compile(
    r'\(error\s+"(?:line \d+ column \d+: )?model is not available"\)', re.I
)


def _values(output, widths):
    values = {}
    for match in _VALUE.finditer(output):
        name, literal = match.groups()
        name = name.strip("|")
        if name not in widths:
            continue
        if literal.startswith("#"):
            width = (len(literal) - 2) * (1 if literal[1] == "b" else 4)
            value = int(literal[2:], 2 if literal[1] == "b" else 16)
        else:
            value, width = map(int, re.findall(r"\d+", literal))
        if name in values or width != widths[name] or value.bit_length() > width:
            raise SolverError(f"Invalid or duplicate assignment for {name}: {literal}")
        values[name] = value
    if len(values) != len(widths):
        missing = next(name for name in widths if name not in values)
        raise SolverError(f"Incomplete model: missing {missing}")
    return values


def run_solver(smt: str, solver: str, timeout: Optional[float] = None) -> tuple[str, dict[str, int]]:
    """Run one query. A deadline expiry and an unknown result are inconclusive.

    Pass the executable name or path, without shell options. STP receives an
    explicit get-value request so even unconstrained variables are retrieved.
    """
    if timeout is not None and timeout <= 0:
        return "timeout", {}
    name = Path(solver).stem.lower()
    z3 = name.startswith("z3")
    args = [solver]
    if z3:
        args.extend(["-in", "-smt2"])
    elif name != "stp_simple":  # The minimal STP frontend reads SMT2 directly.
        args.append("--SMTLIB2")
    declarations = _DECL.findall(smt)
    model = _MODEL.search(smt)
    request = model or _GET_VALUE.search(smt)
    if model and not z3:
        names = " ".join(name for name, _ in declarations)
        query = f"(get-value ({names}))" if names else ""
        smt = smt[:model.start()] + query + smt[model.end():]
    try:
        proc = subprocess.run(args, input=smt, text=True, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", {}
    except OSError as exc:
        raise SolverError(f"Cannot run {solver}: {exc}") from exc

    output, err = proc.stdout.strip(), proc.stderr.strip()
    statuses = re.findall(r"(?m)^\s*(sat|unsat|unknown)\s*$", output)
    status = statuses[0] if len(statuses) == 1 else None
    # Z3 exits with 1 if get-model follows an unsat/unknown response. Accept
    # only this specific diagnostic, never a preceding parse/type error.
    accepted = {0}
    if status in ("unsat", "unknown") and request:
        if _NO_MODEL.fullmatch(output.partition("\n")[2].strip()):
            accepted.add(1)
            output = status
    if status in ("sat", "unsat"):
        accepted.add(10 if status == "sat" else 20)
    if (not status or proc.returncode not in accepted
            or re.search(r"(?im)^\s*(?:\(?error\b|unsupported\b|fatal\b)", output + "\n" + err)):
        raise SolverError(f"{solver} failed (exit {proc.returncode}): {err[:1000]}\n{output[:1000]}")
    if status != "sat" or not request:
        return status, {}
    widths = {name.strip("|"): int(width) for name, width in declarations}
    return status, _values(output, widths)
