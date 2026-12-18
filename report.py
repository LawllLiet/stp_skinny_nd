"""Plain-text rendering of a solver result and its audited color assignment."""

if __package__:
    from .audit import CHOICES
else:
    from audit import CHOICES


_COLORS = {(0, 0, 0): "C", (1, 0, 0): "B", (0, 0, 1): "R",
           (1, 0, 1): "G", (0, 1, 0): "W"}
_STATUS = {
    "optimal": "已证明该切分下的模型最优值",
    "sat": "找到可行解",
    "feasible_unproven": "找到可行解，最优性未定",
    "unsat": "当前约束下无解",
    "timeout": "求解超时，未完成判定",
    "unknown": "求解器未能判定",
}


def _grids(values, layers):
    """Print 4×4 states side by side. Each header fits eight ASCII columns."""
    def color(name, t, j):
        return _COLORS[tuple(values[f"{name}_{t}_{j}_{q}"] for q in "bwr")]

    def line(fields):
        return "  ".join(f"{field:<8}" for field in fields).rstrip()

    yield line(f"{name}[{t}]" for name, t in layers)
    for start in range(0, 16, 4):
        yield line(" ".join(color(name, t, j) for j in range(start, start + 4))
                   for name, t in layers)


def _mc_line(v, t):
    columns = []
    costs = [0, 0]
    for col in range(4):
        selected = []
        for i, q in enumerate("br"):
            prefix = f"mc_{t}_{col}_{q}"
            selected.append(next(z for z in CHOICES if v[f"{prefix}_z{z}"]))
            costs[i] += v[f"{prefix}_e1"] + v[f"{prefix}_e2"]
        columns.append(f"列{col} {'/'.join(selected)}")
    return "MC 选择（蓝/红）  " + "   ".join(columns) + f"    ENC 消耗 {costs[0]}/{costs[1]}"


def _positions(items):
    return " ".join(items) or "无"


def format_report(result: dict) -> str:
    """Summarize a single split. An interrupted search may still have a witness."""
    tr, ini, mat = result["tr"], result["ini"], result["mat"]
    status = result["status"]
    queries = result["queries"]
    lines = [
        "SKINNY-64-192  五色模型",
        f"总轮数 {tr}    起始轮 {ini}    匹配轮 {mat}    GnD {'开启' if result['gnd'] else '关闭'}",
        f"结果  {_STATUS.get(status.lower(), status)} ({status.upper()})",
        f"查询 {len(queries)} 次    累计用时 {sum(q['seconds'] for q in queries):.3f} 秒",
    ]
    if queries and queries[-1]["status"] in ("timeout", "unknown"):
        lines.append("最后一次查询" + ("超时" if queries[-1]["status"] == "timeout" else "未能判定"))
    if result.get("threshold") is not None:
        k, n0, n = result["threshold"]
        lines.append(f"查询参数  k={k}  n0={n0}  固定 LIN 次数 n={n}")
    if not result.get("values"):
        return "\n".join(lines) + "\n"

    v, score = result["values"], result["score"]
    objective = f"{score['k']} 格"
    if score["n0"]:
        penalty = "α" if score["n0"] == 1 else "2α"
        objective = f"{score['k']} − {penalty} ≈ {score['objective']:.6f} 格    α = log₂(3)/4"
    lines.extend([
        "",
        f"候选目标  {objective}",
        f"剩余自由度  d_B={score['d_B']}  d_R={score['d_R']}    匹配量 d_M={score['d_M']}",
        f"初始状态（蓝/红） {v['I_b']}/{v['I_r']}    ENC 消耗 {v['E_b']}/{v['E_r']}",
        f"初始密钥（蓝/红） {v['K_b']}/{v['K_r']}    KSA 消耗 {v['D_b']}/{v['D_r']}",
        f"LIN {v['N_L']} 次    GnD 次数  B={v['G_B']}  R={v['G_R']}  BR={v['G_BR']}",
        "目标只衡量颜色模型中的候选结构，尚未验证真实取值、方程独立性或攻击复杂度。",
        "",
        "C 灰    B 蓝    R 红    G 绿    W 白    P 为猜测后的 MC 输入",
        "各轮按传播方向从左到右排列。位置按行编号 0–15，@ 后为位置。MC 选择用模板名，0 表示不消耗。",
    ])
    for t in range(tr):
        nxt = (t + 1) % tr
        inverse = (t - ini) % tr > (mat - ini) % tr
        direction = "匹配" if t == mat else ("反向" if inverse else "正向")
        layers = [(name, t) for name in ("XUYZ" if t == mat else "XUYZP")]
        layers.append(("X", nxt))
        if inverse:
            layers.reverse()
        layers.extend((key, t) for key in ("TK1", "TK2", "TK3"))
        lines.extend(["", f"第 {t} 轮  {direction}" + ("（起始轮）" if t == ini else "")])
        lines.extend(_grids(v, layers))
        lin = _positions(str(j) for j in range(16) if v[f"lin_{t}_{j}"])
        enc, ksa = (_positions(f"{q.upper()}@{j}" for j in range(8) for q in "br"
                               if v[f"art_{t}_{j}_{q}_{kind}"]) for kind in ("e", "k"))
        lines.append(f"LIN 位置 {lin}    ART 消耗  ENC {enc}    KSA {ksa}")
        if t == mat:
            degrees = [sum(v[f"match_{col}_{h}"] for h in range(1, 5)) for col in range(4)]
            lines.append(f"匹配端点 Z[{t}] ↔ X[{nxt}]    列 0–3 匹配量 {degrees}    合计 {sum(degrees)}")
        else:
            tags = _positions(f"{tag}@{j}" for j in range(16) for tag in ("B", "R", "BR")
                              if v[f"g_{t}_{j}_{tag}"])
            lines.extend([f"GnD {tags}", _mc_line(v, t)])
    lines.extend(["", "末轮置换后的密钥状态"])
    lines.extend(_grids(v, [(key, tr) for key in ("TK1", "TK2", "TK3")]))
    return "\n".join(lines) + "\n"
