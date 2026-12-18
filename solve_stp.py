#!/usr/bin/env python3
"""生成、求解和复核 SKINNY-64-192 五色抽象模型。"""

import argparse
import json
import math
from pathlib import Path
import sys
import time

if __package__:
    from .audit import audit
    from .model_stp import build_model, conditions
    from .report import format_report
    from .solver import default_solver, run_solver
else:
    from audit import audit
    from model_stp import build_model, conditions
    from report import format_report
    from solver import default_solver, run_solver


# 0 < 2*alpha < 1, so each group of three precedes the next integer group.
THRESHOLDS = [(k, n0) for k in range(1, 17) for n0 in (2, 1, 0)]


def maximize(probe):
    """Probe a threshold for each LIN count until one audited witness suffices."""
    lo, hi = 0, len(THRESHOLDS) - 1
    best = None
    while lo <= hi:
        mid = (lo + hi) // 2
        k, n0 = THRESHOLDS[mid]
        uncertain = False
        for n in range(3):
            status, witness = probe((k, n0, n))
            if status == "sat":
                # An audited witness can certify a higher lower bound than asked.
                score = witness["score"]
                index = THRESHOLDS.index((score["k"], score["n0"]))
                if not mid <= index <= hi:
                    raise RuntimeError("求解结果与已确定的阈值范围矛盾")
                lo = index + 1
                best = witness
                break
            if status == "timeout":
                return ("feasible_unproven" if best else "unknown"), best
            if status == "unknown":
                uncertain = True
            elif status != "unsat":
                raise RuntimeError(f"无法识别求解状态 {status}")
        else:
            # An unknown at n=0 does not prevent a SAT at n=1 or 2. Only three
            # UNSAT answers rule out this threshold and all greater ones.
            if uncertain:
                return ("feasible_unproven" if best else "unknown"), best
            hi = mid - 1
    return ("optimal" if best else "unsat"), best


def solve_split(model, tr, ini, mat, gnd, solver, timeout, threshold=None):
    """One time budget per split. All SAT responses are audited before use."""
    queries = []
    deadline = time.monotonic() + timeout if timeout else None

    def probe(params):
        start = time.monotonic()
        smt = model.smt(params, values=True)
        remaining = None if deadline is None else deadline - time.monotonic()
        status, values = run_solver(smt, solver, remaining)
        queries.append({"threshold": list(params), "status": status,
                        "seconds": round(time.monotonic() - start, 4)})
        if status != "sat":
            return status, None
        score = audit(values, tr, ini, mat, gnd, params)
        return status, {"score": score, "values": values, "threshold": list(params)}

    if threshold is None:
        status, witness = maximize(probe)
    else:
        status, witness = probe(threshold)
    result = {"tr": tr, "ini": ini, "mat": mat, "gnd": gnd, "solver": Path(solver).name,
              "status": status, "threshold": threshold, "queries": queries}
    if witness:
        result.update(witness)
    return result


def verify_result(result):
    """Check a saved witness and its score, without trusting solver output."""
    if "values" not in result:
        raise ValueError("该文件没有可复核的 SAT 赋值")
    score = audit(result["values"], result["tr"], result["ini"], result["mat"],
                  result["gnd"], result["threshold"])
    if score != result["score"]:
        raise ValueError("保存的分数与独立复算结果不一致")
    return score


def summary(results, fixed=False):
    """Aggregate completed and inconclusive splits without reusing a local proof."""
    best = max((r for r in results if "score" in r),
               key=lambda r: (r["score"]["k"], -r["score"]["n0"]), default=None)
    complete = all(r["status"] in ("optimal", "unsat") for r in results)
    if fixed:
        status = "sat" if best else ("unsat" if complete else "unknown")
    elif best:
        # Matching has at most 16 unary bits across all columns.
        at_cap = (best["score"]["k"], best["score"]["n0"]) == (16, 0)
        status = "optimal" if complete or at_cap else "feasible_unproven"
    else:
        status = "unsat" if complete else "unknown"
    return {"status": status, "best": best, "splits": results}


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def suffix(args):
    name = "_no_gnd" if args.no_gnd else ""
    if args.threshold is not None:
        name += "_k{}_n0-{}_n{}".format(*args.threshold)
    return name


def run(args, ini, mat):
    tr, gnd = args.tr, not args.no_gnd
    model = build_model(tr, ini, mat, enable_gnd=gnd)
    name = f"TR{tr}_ini{ini}_mat{mat}" + suffix(args)
    args.outdir.mkdir(parents=True, exist_ok=True)
    if args.write_only:
        path = args.outdir / (name + "_base.smt2" if args.threshold is None else name + "_query.smt2")
        path.write_text(model.smt(args.threshold), encoding="utf-8")
        print(f"已导出 {path}", flush=True)
        return

    stem = args.outdir / name
    result = solve_split(model, tr, ini, mat, gnd, args.solver, args.time, args.threshold)
    write_json(stem.with_suffix(".json"), result)
    stem.with_suffix(".txt").write_text(format_report(result), encoding="utf-8")
    # A failed search saves the last query without requesting nonexistent values.
    params = result["threshold"] or result["queries"][-1]["threshold"]
    smt = model.smt(params, values="values" in result)
    stem.with_suffix(".smt2").write_text(smt, encoding="utf-8")
    message = f"{name}  {result['status']}  共 {len(result['queries'])} 次查询"
    if "score" in result:
        message += f"  GObj={result['score']['objective']:.6f}  已复核"
    print(f"{message}  {stem}.json", flush=True)
    return {key: value for key, value in result.items() if key not in ("values", "queries")}


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tr", type=int, default=2, help="总轮数，默认 2")
    p.add_argument("--ini", type=int, default=0, help="起始轮，默认 0")
    p.add_argument("--mat", type=int, default=1, help="匹配轮，默认 1")
    p.add_argument("--all", action="store_true", help="枚举所有不同的起始轮和匹配轮")
    p.add_argument("--time", type=float, default=120, help="每个切分的求解总秒数，0 表示不限时")
    p.add_argument("--solver", "--stp", default=default_solver(), help="stp、stp_simple 或 z3 可执行文件路径")
    p.add_argument("--no-gnd", action="store_true", help="禁止 MC 前的猜测")
    p.add_argument("--outdir", type=Path, default=Path(__file__).resolve().parent / "stp_solutions",
                   help="输出目录，默认使用脚本所在目录下的 stp_solutions")
    p.add_argument("--threshold", nargs=3, type=int, metavar=("K", "N0", "N"),
                   help="只查询固定阈值 k−n0·α 和实际 LIN 次数 n")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--write-only", action="store_true", help="仅导出 SMT-LIB2，无需求解器")
    mode.add_argument("--verify", type=Path, metavar="JSON", help="独立复核已保存的单个 SAT 赋值")
    args = p.parse_args(argv)
    if not math.isfinite(args.time) or args.time < 0:
        p.error("--time 必须为非负有限数")
    if not 2 <= args.tr <= 128:
        p.error("--tr 必须在 2..128 之间")
    try:
        if args.verify:
            score = verify_result(json.loads(args.verify.read_text(encoding="utf-8")))
            print(f"赋值与分数复核通过  GObj={score['objective']:.6f}")
            return 0
        if args.threshold is not None:
            conditions(*args.threshold)
        if args.all:
            results = []
            for ini in range(args.tr):
                for mat in range(args.tr):
                    if ini != mat:
                        results.append(run(args, ini, mat))
            if not args.write_only:
                report = summary(results, args.threshold is not None)
                path = args.outdir / f"Result_TR{args.tr}{suffix(args)}.json"
                write_json(path, report)
                print(f"全部切分汇总  {report['status']}  {path}")
        else:
            run(args, args.ini, args.mat)
    except (OSError, ValueError, RuntimeError, KeyError, TypeError) as exc:
        print(f"错误：{exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
