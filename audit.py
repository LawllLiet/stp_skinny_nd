"""Independently check a complete abstract color witness using Python integers.

No solver or SMT emitter imports. A cell is '', 'b', 'r', 'br' or 'w'.
MC uses spans of projected output rows. Matching uses their dual space.
"""

from math import log2


SR = (0, 1, 2, 3, 7, 4, 5, 6, 10, 11, 8, 9, 13, 14, 15, 12)
PT = (9, 15, 8, 13, 10, 14, 12, 11, 0, 1, 2, 3, 4, 5, 6, 7)
CHOICES = ("0", "A", "C", "D", "AC", "CD")
# Input row i corresponds to bit i. The inverse uses physical row order,
# independently of the forward-template rewiring used to emit SMT.
FWD_ROWS = (0b1101, 0b0001, 0b0110, 0b0101)
INV_ROWS = (0b0010, 0b1110, 0b1010, 0b1001)


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _mask(bits):
    return sum(1 << i for i, bit in enumerate(bits) if bit)


def mc_reference(column, q, choice, inverse=False):
    """Return four q bits. Reject illegal selections by independence and span."""
    column = tuple(column)
    _require(len(column) == 4, "expected four MC inputs")
    _require(choice in CHOICES and q in ("b", "r"), "bad MC selector or color")
    rows = INV_ROWS if inverse else FWD_ROWS
    names = "BADC" if inverse else "ABCD"
    white = _mask(c == "w" for c in column)
    active = _mask(q in c for c in column)
    span = {0}
    for name in ("" if choice == "0" else choice):
        row = rows[names.index(name)]
        projected = row & active
        _require(not row & white, "selected MC expression contains white")
        _require(projected not in span, "dependent or empty MC projection")
        span |= {x ^ projected for x in span}
    _require(span.isdisjoint((1, 2, 4, 8)), "MC fixes an original colored input")
    return tuple(not (row & white) and (row & active) not in span for row in rows)


def match_rank(whites):
    """Dimension of output combinations independent of all eight white flags."""
    whites = tuple(whites)
    _require(len(whites) == 8, "expected eight white flags")
    x, y = _mask(whites[:4]), _mask(whites[4:])
    size = 0
    for subset in range(16):
        row = 0
        for j, mask in enumerate(FWD_ROWS):
            if subset & (1 << j):
                row ^= mask
        if not (subset & y or row & x):
            size += 1
    return size.bit_length() - 1  # kernel size is exactly 2**dimension


def _check_column(bit, counts, prefix, source, target, inverse):
    rows = INV_ROWS if inverse else FWD_ROWS
    whites = _mask(c == "w" for c in source)
    _require([bool(r & whites) for r in rows] == [c == "w" for c in target],
             f"{prefix}: white propagation")
    for q in "br":
        key = f"{prefix}_{q}"
        chosen = [z for z in CHOICES if bit(f"{key}_z{z}")]
        _require(len(chosen) == 1, f"{key}: expected exactly one selector")
        z = chosen[0]
        try:
            expected = mc_reference(source, q, z, inverse)
        except ValueError as exc:
            raise ValueError(f"{key}_z{z}: {exc}") from exc
        _require(expected == tuple(q in c for c in target), f"{key}_z{z}: output")
        cost = 0 if z == "0" else len(z)
        _require((bit(key + "_e1"), bit(key + "_e2")) == (cost >= 1, cost == 2),
                 f"{key}: unary cost")
        counts["E_" + q] += cost


def _check_art(bit, counts, prefix, source, keys, target):
    inputs = [source, *keys]
    white = "w" in inputs
    _require((target == "w") == white, f"{prefix}: white propagation")
    for q in "br":
        key = f"{prefix}_{q}"
        enc, ksa = bit(key + "_e"), bit(key + "_k")
        multiplicity = sum(q in cell for cell in inputs)
        if enc or ksa:
            _require(not white and multiplicity >= 2 and
                     (enc, ksa) == (q in source, q not in source), f"{key}: cost")
        present = not white and multiplicity > 0 and not (enc or ksa)
        _require((q in target) == present, f"{key}: output")
        counts["E_" + q] += enc
        counts["D_" + q] += ksa


def _score(counts, threshold):
    c = counts
    n = c["N_L"]
    _require(n <= 2, "LIN limit exceeded")
    for q in "br":
        _require(c["I_" + q] == c["E_" + q], f"{q}: state balance")
    blue, red, match = c["K_b"] - c["D_b"], c["K_r"] - c["D_r"], c["M"]
    key_gain = min(blue - c["G_R"], red - c["G_B"]) - c["G_BR"]
    match_gain = match - c["G_B"] - c["G_R"] - c["G_BR"]
    _require(min(key_gain, match_gain) >= 1, "nonpositive objective")
    # 0 <= n*alpha < 1. Compare exact (integer, -penalty) pairs.
    k, neg_n0 = min((key_gain, -n), (match_gain, 0))
    if threshold is not None:
        tk, tn0, tn = threshold
        _require(tk in range(1, 17) and tn0 in range(3) and n == tn,
                 "bad threshold or wrong fixed LIN count")
        _require((k, neg_n0) >= (tk, -tn0), "objective below threshold")
    return {"d_B": blue, "d_R": red, "d_M": match, "k": k, "n0": -neg_n0,
            "objective": k + neg_n0 * log2(3) / 4}


def audit(values: dict[str, int], tr: int, ini: int, mat: int,
          gnd: bool = True, threshold=None) -> dict:
    """Validate one full assignment, optionally for a fixed (k, n0, n) query."""
    _require(2 <= tr <= 128 and ini in range(tr) and mat in range(tr) and ini != mat,
             "invalid round split")

    def bit(name):
        value = values.get(name)
        _require(isinstance(value, int) and value in (0, 1), f"{name}: missing or bad bit")
        return value

    def state(name, t):
        cells = []
        for j in range(16):
            p = f"{name}_{t}_{j}"
            color = "".join(q for q in "bwr" if bit(f"{p}_{q}"))
            _require(color in ("", "b", "r", "br", "w"), f"{p}: invalid color")
            cells.append(color)
        return cells

    counts = dict.fromkeys("I_b I_r K_b K_r E_b E_r D_b D_r G_B G_R G_BR N_L M".split(), 0)
    keys = [state(f"TK{lane}", 0) for lane in (1, 2, 3)]
    for name, cells in [("I", state("X", ini)), ("K", sum(keys, []))]:
        _require(all(c in ("", "b", "r") for c in cells), f"{name}: initial color")
        for q in "br":
            counts[f"{name}_{q}"] = cells.count(q)

    for t in range(tr):
        inverse = (t - ini) % tr > (mat - ini) % tr
        x, u, y, z = (state(layer, t) for layer in "XUYZ")
        nxt = state("X", (t + 1) % tr)
        for j in range(16):
            p = f"{t}_{j}"
            s, d = (u[j], x[j]) if inverse else (x[j], u[j])
            lin = bit("lin_" + p)
            _require(not lin or s == "br", f"lin_{p}: requires green")
            _require(d == ("w" if s == "br" and not lin else s), f"SC_{p}: output")
            counts["N_L"] += lin
            if j < 8:
                s, d = (y[j], u[j]) if inverse else (u[j], y[j])
                _check_art(bit, counts, "art_" + p, s, [lane[j] for lane in keys], d)
            else:
                _require(u[j] == y[j], f"ART_{p}: copy")
            _require(z[j] == y[SR[j]], f"SR_{p}: permutation")
        for i, lane in enumerate(keys):
            keys[i] = state(f"TK{i + 1}", t + 1)
            _require(keys[i] == [lane[j] for j in PT], f"TK{i + 1}_{t + 1}: permutation")

        if t == mat:
            for col in range(4):
                flags = [c == "w" for c in z[col::4] + nxt[col::4]]
                degree = match_rank(flags)
                for h in range(1, 5):
                    name = f"match_{col}_{h}"
                    _require(bit(name) == (degree >= h), f"{name}: matching rank")
                counts["M"] += degree
            continue

        source, target = (nxt, z) if inverse else (z, nxt)
        post = state("P", t)
        for j, c in enumerate(source):
            name = f"g_{t}_{j}"
            tags = [tag for tag in ("B", "R", "BR") if bit(f"{name}_{tag}")]
            _require(len(tags) <= int(gnd and c == "w"), f"{name}: invalid guess")
            if tags:
                counts["G_" + tags[0]] += 1
                c = tags[0].lower()
            _require(post[j] == c, f"{name}: post-guess color")
        for col in range(4):
            _check_column(bit, counts, f"mc_{t}_{col}", post[col::4], target[col::4], inverse)

    for name, expected in counts.items():
        value = values.get(name)
        _require(isinstance(value, int) and value == expected,
                 f"{name}: expected {expected}, got {value}")
    return _score(counts, threshold)
