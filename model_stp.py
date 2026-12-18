"""Five-color model. Local formulas are Boolean, counters are unsigned BV16.

This emitter deliberately does not import audit.py. The checker uses different
algorithms for both the MC selectors and the matching dimension.
"""

from itertools import combinations, product


SR = (0, 1, 2, 3, 7, 4, 5, 6, 10, 11, 8, 9, 13, 14, 15, 12)
PT = (9, 15, 8, 13, 10, 14, 12, 11, 0, 1, 2, 3, 4, 5, 6, 7)
CHOICES = ("0", "A", "C", "D", "AC", "CD")
COUNTERS = "I_b I_r K_b K_r E_b E_r D_b D_r G_B G_R G_BR N_L M".split()


def AND(*terms):
    if not terms:
        return "true"
    return terms[0] if len(terms) == 1 else f"(and {' '.join(terms)})"


def OR(*terms):
    if not terms:
        return "false"
    return terms[0] if len(terms) == 1 else f"(or {' '.join(terms)})"


def NOT(term):
    return f"(not {term})"


def at_least_two(terms):
    return OR(*(AND(x, y) for x, y in combinations(terms, 2)))


def bv16(n):
    if not 0 <= n < 2**16:
        raise ValueError("constant outside BV16 range")
    return f"(_ bv{n} 16)"


def add16(terms):
    """Balanced binary addition, including the empty and singleton cases."""
    level = list(terms)
    while len(level) > 1:
        level = [f"(bvadd {level[i]} {level[i + 1]})" if i + 1 < len(level)
                 else level[i] for i in range(0, len(level), 2)]
    return level[0] if level else bv16(0)


def count(bits):
    return add16(f"((_ zero_extend 15) {bit})" for bit in bits)


def bounds(h, k):
    """Move the expenses to the RHS so unsigned subtraction cannot wrap."""
    return (
        f"(bvuge K_b {add16(['D_b', 'G_R', 'G_BR', bv16(h)])})",
        f"(bvuge K_r {add16(['D_r', 'G_B', 'G_BR', bv16(h)])})",
        f"(bvuge M {add16(['G_B', 'G_R', 'G_BR', bv16(k)])})",
    )


def conditions(k, n0, n):
    if k not in range(1, 17) or n0 not in range(3) or n not in range(3):
        raise ValueError("expected 1 <= k <= 16 and 0 <= n0, n <= 2")
    return (f"(= N_L {bv16(n)})", *bounds(k + int(n > n0), k))


class Model:
    """A cell maps each component to a Boolean expression over a named bit."""

    def __init__(self):
        self.widths = {}
        self.assertions = []
        self.counters = {name: [] for name in COUNTERS}

    def declare(self, name, width):
        if name in self.widths:
            raise ValueError(f"duplicate variable: {name}")
        self.widths[name] = width

    def bit(self, name, counter=None):
        self.declare(name, 1)
        if counter is not None:
            self.counters[counter].append(name)
        return f"(= {name} #b1)"

    def cell(self, prefix, initial=None):
        cell = {q: self.bit(f"{prefix}_{q}", f"{initial}_{q}" if initial and q != "w" else None)
                for q in "bwr"}
        if initial:
            self.assertions.extend([NOT(cell["w"]), NOT(AND(cell["b"], cell["r"]))])
        return cell

    def state(self, layer, t, initial=None):
        return [self.cell(f"{layer}_{t}_{j}", initial) for j in range(16)]

    def equal(self, a, b):
        self.assertions.append(f"(= {a} {b})")

    def implies(self, a, b):
        self.assertions.append(f"(=> {a} {b})")

    def exclusive(self, choices):
        self.assertions.extend(NOT(AND(x, y)) for x, y in combinations(choices, 2))

    def copy(self, source, target):
        for q in "bwr":
            self.equal(target[q], source[q])

    def finish(self):
        for name, bits in self.counters.items():
            self.declare(name, 16)
            self.equal(name, count(bits))
        for q in "br":
            self.equal(f"I_{q}", f"E_{q}")
        self.assertions.append(f"(bvule N_L {bv16(2)})")
        self.assertions.extend(bounds(1, 1))

    def smt(self, threshold=None, values=False):
        """Emit a standalone query, optionally fixing (k, n0, n) for this call."""
        lines = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
        lines.extend(f"(declare-fun {v} () (_ BitVec {w}))" for v, w in self.widths.items())
        lines.extend(f"(assert {expr})" for expr in self.assertions)
        if threshold is not None:
            lines.extend(f"(assert {expr})" for expr in conditions(*threshold))
        lines.append("(check-sat)")
        if values:
            lines.append(f"(get-value ({' '.join(self.widths)}))")
        lines.append("(exit)")
        return "\n".join(lines) + "\n"


def sc(m, source, target, name):
    green = AND(source["b"], source["r"])
    lin = m.bit(name, "N_L")
    m.implies(lin, green)
    for q in "br":
        m.equal(target[q], AND(source[q], OR(NOT(green), lin)))
    m.equal(target["w"], OR(source["w"], AND(green, NOT(lin))))


def xor_gate(m, inputs, target, prefix, *, keyed=False):
    """Sections 3 and 3.1. In ART inputs[0] is the state in propagation order."""
    if len(inputs) < 2:
        raise ValueError("XOR needs at least two inputs")
    m.equal(target["w"], OR(*(c["w"] for c in inputs)))
    for q in "br":
        attrs = [c[q] for c in inputs]
        active = AND(NOT(target["w"]), OR(*attrs))
        cost = m.bit(f"{prefix}_{q}_e", f"E_{q}")
        if keyed:
            ksa = m.bit(f"{prefix}_{q}_k", f"D_{q}")
            # Opposite guards also imply mutual exclusion.
            m.implies(cost, attrs[0])
            m.implies(ksa, NOT(attrs[0]))
            cost = OR(cost, ksa)
        m.implies(cost, AND(active, at_least_two(attrs)))
        m.equal(target[q], AND(active, NOT(cost)))


def art(m, source, keys, target, prefix):
    xor_gate(m, [source, *keys], target, prefix, keyed=True)


def gnd(m, source, target, prefix, enabled=True):
    tags = [m.bit(f"{prefix}_{tag}", f"G_{tag}") for tag in ("B", "R", "BR")]
    blue, red, both = tags
    m.exclusive(tags)
    m.implies(OR(*tags), source["w"] if enabled else "false")
    m.equal(target["b"], OR(source["b"], blue, both))
    m.equal(target["r"], OR(source["r"], red, both))
    m.equal(target["w"], AND(source["w"], NOT(OR(*tags))))


def mc(m, source, target, prefix, inverse=False):
    """Equations (21)–(37). Both directions use one template, with no XOR costs."""
    order = (1, 0, 3, 2) if inverse else (0, 1, 2, 3)
    a, b, c, d = [source[j] for j in order]
    A, B, C, D = [target[j] for j in order]
    m.equal(A["w"], OR(a["w"], c["w"], d["w"]))
    m.copy(a, B)
    m.equal(C["w"], OR(b["w"], c["w"]))
    m.equal(D["w"], OR(a["w"], c["w"]))
    for q in "br":
        p = f"{prefix}_{q}"
        z = {choice: m.bit(f"{p}_z{choice}") for choice in CHOICES}
        m.assertions.append(OR(*z.values()))
        m.exclusive(z.values())
        aq, bq, cq, dq = (cell[q] for cell in (a, b, c, d))
        m.implies(z["A"], AND(NOT(A["w"]), at_least_two([aq, cq, dq])))
        m.implies(z["C"], AND(bq, cq))
        m.implies(z["D"], AND(aq, cq))
        m.implies(z["AC"], AND(NOT(a["w"]), NOT(d["w"]), bq, cq, OR(aq, dq)))
        m.implies(z["CD"], AND(aq, bq, cq))

        fa = OR(z["A"], z["AC"])
        fc = OR(z["C"], z["AC"], z["CD"])
        fd = OR(z["D"], z["CD"])
        # Without dq, the projections of A and D coincide. Charge only once.
        m.equal(A[q], AND(NOT(A["w"]), OR(aq, cq, dq), NOT(OR(fa, AND(fd, NOT(dq))))))
        m.equal(C[q], AND(NOT(C["w"]), OR(bq, cq), NOT(fc)))
        m.equal(D[q], AND(NOT(D["w"]), OR(aq, cq), NOT(OR(fd, AND(fa, NOT(dq))))))
        m.equal(m.bit(f"{p}_e1", f"E_{q}"), NOT(z["0"]))
        m.equal(m.bit(f"{p}_e2", f"E_{q}"), OR(z["AC"], z["CD"]))


def match_degree(whites):
    """4 - rank over GF(2) of white columns in [M | I], row 0 in bit 0."""
    columns = (0b1011, 0b0100, 0b1101, 0b0001, 1, 2, 4, 8)
    if len(whites) != len(columns):
        raise ValueError("expected eight white flags")
    pivots = {}
    for white, v in zip(whites, columns):
        if not white:
            continue
        while v:
            pivot = v.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = v
                break
            v ^= pivots[pivot]
    return 4 - len(pivots)


MATCH_TABLE = [(v, match_degree(v)) for v in product((0, 1), repeat=8)]


def matching(m, source, target, col):
    flags = [c["w"] for c in (*source, *target)]
    rows = [[] for _ in range(4)]
    for mask, degree in MATCH_TABLE:
        if degree:
            term = AND(*(w if v else NOT(w) for w, v in zip(flags, mask)))
            for j in range(degree):
                rows[j].append(term)
    for h, terms in enumerate(rows, 1):
        m.equal(m.bit(f"match_{col}_{h}", "M"), OR(*terms))


def build_model(tr, ini, mat, enable_gnd=True):
    if not (2 <= tr <= 128 and 0 <= ini < tr and 0 <= mat < tr and ini != mat):
        raise ValueError("轮数须为 2..128，起始轮与匹配轮必须在范围内且不同")
    m = Model()
    x = [m.state("X", t, "I" if t == ini else None) for t in range(tr)]
    keys = [m.state(f"TK{i}", 0, "K") for i in (1, 2, 3)]
    for t in range(tr):
        inverse = (t - ini) % tr > (mat - ini) % tr
        u, y, z = (m.state(name, t) for name in "UYZ")
        nxt = x[(t + 1) % tr]
        for j in range(16):
            s, d = (u[j], x[t][j]) if inverse else (x[t][j], u[j])
            sc(m, s, d, f"lin_{t}_{j}")
            if j < 8:
                s, d = (y[j], u[j]) if inverse else (u[j], y[j])
                art(m, s, [lane[j] for lane in keys], d, f"art_{t}_{j}")
            else:
                m.copy(u[j], y[j])
            m.copy(y[SR[j]], z[j])

        # TK has a separate final layer T, even where X wraps back to 0.
        for i, lane in enumerate(keys):
            keys[i] = m.state(f"TK{i + 1}", t + 1)
            for j, pos in enumerate(PT):
                m.copy(lane[pos], keys[i][j])

        if t == mat:
            for col in range(4):
                matching(m, z[col::4], nxt[col::4], col)
            continue
        source, target = (nxt, z) if inverse else (z, nxt)
        post = m.state("P", t)
        for j in range(16):
            gnd(m, source[j], post[j], f"g_{t}_{j}", enabled=enable_gnd)
        for col in range(4):
            mc(m, post[col::4], target[col::4], f"mc_{t}_{col}", inverse)
    m.finish()
    return m
