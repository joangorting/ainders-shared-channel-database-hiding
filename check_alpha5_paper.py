#!/usr/bin/env python3
"""Standalone standard-library verifier for the Alpha5 manuscript.

Recomputes the entries of Tables 1, 3, 4, and 5 and the formula values in
Table 2 in main.tex; verifies the Pasch contraction (120, support 2560),
the fixed-channel counterexample (6/625), the orientation/sign convention of
eq:alt-det directly against its definition, the (e+1)-design Lagrange
interpolation identity in Theorem 5(5), the generic recovery degrees in
Proposition prop:dichotomy, the Section 7 counterexamples and RC1 regression
witnesses (budget splitting, boundary TV at (3,2,2), fixed-N kappa vs joint
limit, and positive boundary-stratum c_2 at (4,3,2)), the two finite-h
Walsh variance comparisons, the Lean 4.34.1 source inventory (15
modules, 274 theorems, 397 audited declarations, cited Table 6 identifiers,
0 forbidden constructs), and BibTeX completeness/hygiene (17 cited entries).

With --build, runs two isolated Tectonic 0.17.0 builds
(SOURCE_DATE_EPOCH=1797379200, TZ=UTC) with zero LaTeX/BibTeX diagnostics:
by default compares byte-for-byte against main.pdf (release platform); with
--cross-platform compares the two local builds byte-for-byte with each other
and compares ordered raw tokens per page (pdftotext -raw) and layout
(pdftotext -layout) against main.pdf.

This script does not verify the paper-only proofs or exploratory enumerations.
"""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from math import comb, factorial, prod
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN_DIR = (ROOT / "lean_bundle" / "Alpha5") if (ROOT / "lean_bundle" / "Alpha5").is_dir() else (ROOT.parent / "lean" / "Alpha5")
LEAN_UMBRELLA = (ROOT / "lean_bundle" / "Alpha5.lean") if (ROOT / "lean_bundle" / "Alpha5.lean").is_file() else (ROOT.parent / "lean" / "Alpha5.lean")
TEX_PATH = ROOT / "main.tex"
BIB_PATH = ROOT / "references.bib"
TEX = TEX_PATH.read_text(encoding="utf-8")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def eq(actual, expected, msg: str) -> None:
    if actual != expected:
        raise AssertionError(f"{msg}: actual={actual!r} != expected={expected!r}")


def extract_table(label: str) -> str:
    m = re.search(
        r"\\begin\{table\}.*?\\label\{" + re.escape(label) + r"\}(.*?)\\end\{table\}",
        TEX,
        re.S,
    )
    require(m is not None, f"Missing table with label {label}")
    return m.group(1)


def parse_tabular_rows(table_body: str) -> list[list[str]]:
    m = re.search(r"\\midrule(.*?)\\bottomrule", table_body, re.S)
    require(m is not None, "Missing \\midrule..\\\\bottomrule")
    rows = []
    for raw in m.group(1).strip().splitlines():
        line = raw.strip()
        if not line or line.startswith("%"):
            continue
        if line.endswith(r"\\"):
            line = line[:-2].strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def clean_int(cell: str) -> int:
    s = cell.replace("$", "").replace(",", "").strip()
    return int(s)


def d_star(m: int, r: int) -> int:
    d = 1
    while comb(d + r - 1, r - 1) <= m:
        d += 1
    return d


def sigma_min_deg(m: int, r: int) -> int:
    """Sum of the m smallest degrees of nonconstant monomials in r-1 variables."""
    rem = m
    total = 0
    deg = 1
    while rem > 0:
        cnt = comb(deg + r - 2, r - 2)
        take = min(rem, cnt)
        total += take * deg
        rem -= take
        deg += 1
    return total


def phi_m(m: int) -> Fraction:
    M = m + 1
    num = 1
    den = 1
    for k in range(1, M + 1):
        num *= k ** k
    for k in range(1, M - 1):
        num *= k ** k
    for k in range(1, M):
        den *= (2 * k - 1) ** (2 * k - 1)
    return Fraction(num, den * (2 ** (M * (M - 1))))


def kappa_me(m: int, e: int) -> Fraction:
    prod_bin = 1
    for l in range(1, m + 1):
        prod_bin *= comb(m, l)
    val = Fraction(factorial(m) * prod_bin * (4 ** (m * (m + 1) // 2)) * ((4 * m) ** e), m * m)
    return val


def check_delay_table() -> None:
    rows = parse_tabular_rows(extract_table("tab:delay"))
    eq(len(rows), 4, "tab:delay row count")
    for idx, r in enumerate((2, 3, 4, 5)):
        row = rows[idx]
        eq(clean_int(row[0]), r, f"tab:delay r={r}")
        eq(len(row), 10, f"tab:delay cols for r={r}")
        for j, m in enumerate(range(2, 11), start=1):
            eq(clean_int(row[j]), d_star(m, r), f"D_*(m={m}, r={r})")
    for m in range(2, 15):
        for r in range(2, 12):
            D = d_star(m, r)
            eq(D == 1, r > m, f"D=1 phase m={m},r={r}")
            eq(D == 2, r <= m < r * (r + 1) // 2, f"D=2 phase m={m},r={r}")
            eq(D >= 3, r * (r + 1) // 2 <= m, f"D>=3 phase m={m},r={r}")
    print("CHECK  Table 1 (r-ary delay D_* & three-phase boundaries): PASS")


def check_rigidity_table() -> None:
    rows = parse_tabular_rows(extract_table("tab:rigidity"))
    expected_groups = [
        ([(3, 2, 2), (4, 2, 2), (5, 2, 2)], 6),
        ([(3, 3, 2)], 12),
        ([(4, 3, 3), (5, 3, 3)], 24),
        ([(4, 3, 2), (5, 3, 2)], 12),
        ([(3, 4, 2)], 24),
        ([(4, 4, 3)], 48),
    ]
    eq(len(rows), len(expected_groups), "tab:rigidity row count")
    for row, (triples, supp_exp) in zip(rows, expected_groups):
        parsed_triples = [
            (int(a), int(b), int(c))
            for a, b, c in re.findall(r"\((\d+),(\d+),(\d+)\)", row[0])
        ]
        eq(parsed_triples, triples, f"tab:rigidity triples {row[0]}")
        eq(clean_int(row[1]), supp_exp, f"tab:rigidity support for {triples}")
        printed_counts = [int(x) for x in re.findall(r"\d+", row[2])]
        computed_counts = []
        for q, n, nu in triples:
            eq(factorial(nu + 1) * (2 ** (n - nu)), supp_exp, f"min support ({q},{n},{nu})")
            computed_counts.append(comb(n, nu) * comb(q, nu + 1) * (comb(q, 2) ** (n - nu)))
        eq(printed_counts, computed_counts, f"tab:rigidity counts for {triples}")
    print("CHECK  Table 2 (minimal support rigidity formula values): PASS")


def check_pasch_and_fixed() -> None:
    P1 = [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]
    P2 = [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)]
    pairs1 = sorted(tuple(sorted((a, b))) for t in P1 for i, a in enumerate(t) for b in t[i + 1:])
    pairs2 = sorted(tuple(sorted((a, b))) for t in P2 for i, a in enumerate(t) for b in t[i + 1:])
    eq(pairs1, pairs2, "Pasch trade pair coverage")

    def alt3(t):
        a, b, c = t
        return {
            (b, c): 1, (c, b): -1,
            (c, a): 1, (a, c): -1,
            (a, b): 1, (b, a): -1,
        }

    def prod_blocks(trade):
        cur = {(): 1}
        for t in trade:
            bl = alt3(t)
            nxt = {}
            for k1, v1 in cur.items():
                for k2, v2 in bl.items():
                    nxt[k1 + k2] = nxt.get(k1 + k2, 0) + v1 * v2
            cur = nxt
        return cur

    w1 = prod_blocks(P1)
    w2 = prod_blocks(P2)
    wp = {}
    for k in set(w1) | set(w2):
        val = w1.get(k, 0) - w2.get(k, 0)
        if val != 0:
            wp[k] = val
    eq(len(wp), 2560, "Pasch support size")
    eq(max(abs(v) for v in wp.values()), 1, "Pasch max entry")
    eq(factorial(4) * (2 ** 5), 768, "Unconditional support bound at (6,8,3)")

    X = [0, 1, 0, 1, 2, 3]
    Y = [0, 0, 1, 1, 5, 1]

    def area(t):
        a, b, c = t
        return (X[b] - X[a]) * (Y[c] - Y[a]) - (X[c] - X[a]) * (Y[b] - Y[a])

    a1 = [area(t) for t in P1]
    a2 = [area(t) for t in P2]
    eq(a1, [1, 3, -2, -12], "PASCH1 determinants")
    eq(a2, [1, -2, -3, -8], "PASCH2 determinants")
    p1_val = a1[0] * a1[1] * a1[2] * a1[3]
    p2_val = a2[0] * a2[1] * a2[2] * a2[3]
    eq(p1_val, 72, "PASCH1 product")
    eq(p2_val, -48, "PASCH2 product")
    eq(p1_val - p2_val, 120, "Pasch contraction value")
    require("72 - (-48) = 120" in TEX, "Pasch contraction printed in main.tex")
    require("2560" in TEX and "768" in TEX, "Pasch support & bound printed in main.tex")

    p = [Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5)]
    u = [-1, 3, -3, 1]
    v = [1, -1, 0, 0]
    w = {(i, j): u[i] * v[j] - v[i] * u[j] for i in range(4) for j in range(4)}

    def U_entry(b1: int, b2: int) -> Fraction:
        return sum(
            w[(i, j)] * ((p[i] - p[0]) ** b1) * ((p[j] - p[0]) ** b2)
            for i in range(4)
            for j in range(4)
        )

    for b1 in (1, 2):
        for b2 in (1, 2):
            eq(U_entry(b1, b2), 0, f"Fixed U_2({b1},{b2})")
    eq(U_entry(1, 3), Fraction(6, 625), "Fixed U_3(1,3)")
    require("6/625" in TEX, "Fixed counterexample 6/625 printed in main.tex")
    print("CHECK  Pasch trade (support 2560, value 120) & fixed channel (6/625): PASS")


def check_lattice_table() -> None:
    rows = parse_tabular_rows(extract_table("tab:lattice"))
    expected = [(4, 3), (5, 3), (5, 4), (6, 4), (7, 5), (8, 4)]
    eq(len(rows), len(expected), "tab:lattice row count")
    for row, (q, n) in zip(rows, expected):
        eq(clean_int(row[0]), q, f"tab:lattice q={q}")
        eq(clean_int(row[1]), n, f"tab:lattice n={n}")
        rank_L = (q - 1) ** n - sum(comb(q - 1, s) for s in range(1, min(n, q - 1) + 1))
        ext_rank = comb(q - 1, n)
        torsion = factorial(n) // 2
        eq(clean_int(row[2]), rank_L, f"rank L at ({q},{n})")
        eq(clean_int(row[3]), ext_rank, f"C(q-1,n) at ({q},{n})")
        require(f"/{torsion}\\Z" in row[4], f"torsion Z/{torsion}Z at ({q},{n}) in {row[4]}")
    print("CHECK  Table 3 (deterministic lattice rank & torsion quotient): PASS")


def check_fekete_table() -> None:
    rows = parse_tabular_rows(extract_table("tab:fekete"))
    eq(len(rows), 5, "tab:fekete row count")
    for idx, m in enumerate(range(1, 6)):
        row = rows[idx]
        eq(clean_int(row[0]), m, f"tab:fekete m={m}")
        phi = phi_m(m)
        phi_str = str(phi.numerator) if phi.denominator == 1 else f"{phi.numerator}/{phi.denominator}"
        eq(row[1].replace("$", "").strip(), phi_str, f"Phi_{m}")
        kappas = re.findall(r"\\kappa\((\d+),(\d+)\)=(\d+)", row[2])
        require(len(kappas) >= 1, f"Missing kappa on row m={m}")
        for km, ke, kval in kappas:
            eq(int(km), m, f"kappa m mismatch on row {m}")
            eq(Fraction(int(kval), 1), kappa_me(int(km), int(ke)), f"kappa({km},{ke})")
    print("CHECK  Table 4 (Legendre-Fekete Phi_m & kappa(m,e)): PASS")


def check_rary_rates_table() -> None:
    rows = parse_tabular_rows(extract_table("tab:rary-rates"))
    eq(len(rows), 5, "tab:rary-rates row count")
    for idx, m in enumerate(range(2, 7)):
        row = rows[idx]
        eq(clean_int(row[0]), m, f"tab:rary-rates m={m}")
        eq(len(row), 7, f"tab:rary-rates col count for m={m}")
        for j, r in enumerate(range(2, 8), start=1):
            cell = row[j]
            if r > m + 1:
                eq(cell, "---", f"tab:rary-rates dash at m={m},r={r}")
            else:
                sig = sigma_min_deg(m, r)
                D = d_star(m, r)
                exp_str = f"$\\varepsilon^{{{2 * sig}}}N^{{-{D}}}$"
                eq(cell, exp_str, f"tab:rary-rates at m={m},r={r}")
    print("CHECK  Table 5 (r-ary small-eps divergence rates): PASS")


def _perm_sign(p) -> int:
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if inv % 2 else 1


def _det_fraction(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    A = [list(map(Fraction, row)) for row in mat]
    det = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        inv = Fraction(1) / A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] * inv
            if f != 0:
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    return det


def _inv_vander_fraction(p: list[Fraction]) -> list[list[Fraction]]:
    n = len(p)
    A = [
        [p[i] ** j for j in range(n)] + [Fraction(1 if i == k else 0) for k in range(n)]
        for i in range(n)
    ]
    for i in range(n):
        piv = next(r for r in range(i, n) if A[r][i] != 0)
        A[i], A[piv] = A[piv], A[i]
        inv = Fraction(1) / A[i][i]
        A[i] = [v * inv for v in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i]
                A[r] = [A[r][c] - f * A[i][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def _monos(r: int, c: int) -> list[tuple[int, ...]]:
    L: list[tuple[int, ...]] = []
    d = 0
    while len(L) < c:
        L += [a for a in product(range(d + 1), repeat=r - 1) if sum(a) == d]
        d += 1
    return L[:c]


def _ev(a: tuple[int, ...], p: list[Fraction]) -> Fraction:
    return prod((t ** e for e, t in zip(a, p)), start=Fraction(1))


def _wext(m: int, e: int) -> dict[tuple[int, ...], int]:
    """Paper convention (Section 2): omitted letter placed FIRST in permutation."""
    return {
        p[1:] + t: _perm_sign(p) * ((-1) ** sum(t))
        for p in permutations(range(m + 1))
        for t in product((0, 1), repeat=e)
    }


def _pts(q: int, r: int) -> list[list[Fraction]]:
    return [
        [Fraction((7 * i * i + 3 * i * u + 5 * u + 1) % 23 - 11, 3 + u) for u in range(1, r)]
        for i in range(q)
    ]


def check_orientation_and_interpolation() -> None:
    """Verify eq:alt-det directly against its definition (no sign-ratio division)
    and verify the (e+1)-design Lagrange interpolation identity in Theorem 5(5)."""
    for m in range(2, 6):
        f = [[Fraction((i + 2) ** (h + 1) % 17) for i in range(m + 1)] for h in range(m)]
        lhs = sum(s * prod(f[h][x[h]] for h in range(m)) for x, s in _wext(m, 0).items())
        eq(
            lhs,
            _det_fraction([[Fraction(1)] + [f[h][i] for h in range(m)] for i in range(m + 1)]),
            f"eq:alt-det sign at m={m}",
        )
    checked_words = 0
    for q, n, r in [(3, 3, 2), (3, 4, 2), (4, 4, 2), (4, 4, 3), (3, 3, 3)]:
        m = q - 1
        e = n - m
        Ph = _monos(r, m + 1)[1:]
        W = _wext(m, e)
        des = []
        t = Fraction(0)
        while len(des) < e + 1:
            t += Fraction(1, 7)
            b = _pts(q, r)
            b[0][0] += t
            b[1][0] -= t
            D = _det_fraction([[Fraction(1)] + [_ev(a, b[i]) for a in Ph] for i in range(q)])
            if D:
                des.append((t, b, D))
        for x in product(range(q), repeat=n):
            tot = Fraction(0)
            for t0, b, D in des:
                lag = prod((Fraction(1) / (t0 - t1) for t1, _, _ in des if t1 != t0), start=Fraction(1))
                z = sum(
                    _det_fraction([[_ev(a, b[x[h]]) - _ev(a, b[c]) for h in range(m)] for a in Ph])
                    for c in range(q)
                ) / D
                tot += lag * z * prod((b[x[h]][0] for h in range(m, n)), start=Fraction(1))
            eq(tot, Fraction(W.get(x, 0)), f"Interpolation recovery ({q},{n},{r}) at {x}")
            checked_words += 1
    print(f"CHECK  Orientation eq:alt-det & (e+1)-design interpolation ({checked_words} words): PASS")


def check_generic_cost() -> None:
    """Verify exact generic single-channel recovery degrees in Proposition prop:dichotomy."""
    expect = {
        (3, 3, 2): 5,
        (4, 4, 2): 9,
        (3, 3, 3): 3,
        (4, 4, 3): 6,
        (5, 3, 3): 5,
        (6, 3, 3): 6,
        (5, 3, 4): None,
    }
    for (q, n, r), want in expect.items():
        m = min(n, q - 1)
        e = n - m
        D = d_star(m, r)
        if comb(D + r - 1, r - 1) < q:
            eq(want, None, f"Generic cost unavailable ({q},{n},{r})")
            continue
        Ph = _monos(r, q)
        d = [sum(a) for a in Ph]
        eq(sum(d[q - m : q]) + e * D, want, f"Generic cost formula ({q},{n},{r})")
        b = _pts(q, r)
        E = [[_ev(a, b[i]) for a in Ph] for i in range(q)]
        dE = _det_fraction(E)
        require(dE != 0, f"Nonsingular evaluation matrix ({q},{n},{r})")
        inv = [
            [
                _det_fraction(
                    [[(Fraction(i == k) if c == j else E[i][c]) for c in range(q)] for i in range(q)]
                ) / dE
                for k in range(q)
            ]
            for j in range(q)
        ]
        T = {k: Fraction(v) for k, v in _wext(m, e).items()}
        for h in range(n):
            N_map: dict[tuple[int, ...], Fraction] = {}
            for k, v in T.items():
                for j in range(q):
                    if inv[j][k[h]]:
                        kk = k[:h] + (j,) + k[h + 1 :]
                        N_map[kk] = N_map.get(kk, Fraction(0)) + v * inv[j][k[h]]
            T = {k: v for k, v in N_map.items() if v}
        eq(max(sum(d[j] for j in k) for k in T), want, f"Generic cost tensor degree ({q},{n},{r})")
    print(f"CHECK  Generic single-channel recovery degrees ({len(expect)} parameter triples): PASS")


def _hist(recs: list[list[Fraction]]) -> dict[tuple[int, ...], Fraction]:
    cur: dict[tuple[int, ...], Fraction] = {(0,) * 4: Fraction(1)}
    for v in recs:
        nx: dict[tuple[int, ...], Fraction] = {}
        for h, p in cur.items():
            for y in range(4):
                if v[y]:
                    g = h[:y] + (h[y] + 1,) + h[y + 1 :]
                    nx[g] = nx.get(g, Fraction(0)) + p * v[y]
        cur = nx
    return cur


def _pq(p: list[Fraction], k: int = 1) -> tuple[dict[tuple[int, ...], Fraction], dict[tuple[int, ...], Fraction]]:
    def v(x: tuple[int, ...]) -> list[Fraction]:
        return [
            (p[x[0]] if y & 2 else 1 - p[x[0]]) * (p[x[1]] if y & 1 else 1 - p[x[1]])
            for y in range(4)
        ]

    W = _wext(2, 0)
    return _hist([v(x) for x in W if W[x] > 0] * k), _hist([v(x) for x in W if W[x] < 0] * k)


def _tv(P: dict[tuple[int, ...], Fraction], Q: dict[tuple[int, ...], Fraction]) -> Fraction:
    return sum(abs(P.get(h, Fraction(0)) - Q.get(h, Fraction(0))) for h in set(P) | set(Q)) / 2


def check_stat_examples() -> None:
    """Verify Section 7 counterexamples and RC1 regressions:
    (1) one-channel TV = 2|V| <= 1/2 vs two-round budget splitting > 71/100;
    (2) exact (3,2,2) boundary TV = 1 - C(2k,k)/4^k;
    (3) fixed-N kappa = 256 at N=3 vs joint-limit 256/3;
    (4) positive boundary-stratum c_2(p) > 0 at (4,3,2) for p=(0,t,1-t,1)."""
    for p in (
        [Fraction(0), Fraction(1, 2), Fraction(1)],
        [Fraction(1, 100), Fraction(1, 2), Fraction(99, 100)],
        [Fraction(1, 5), Fraction(1, 3), Fraction(5, 7)],
    ):
        V = (p[1] - p[0]) * (p[2] - p[0]) * (p[2] - p[1])
        eq(_tv(*_pq(p)), 2 * abs(V), f"One-channel TV=2|V| at {p}")
    P, Q = _pq([Fraction(1, 100), Fraction(1, 2), Fraction(99, 100)])
    H = set(P) | set(Q)
    two = sum(abs(P.get(a, Fraction(0)) * P.get(b, Fraction(0)) - Q.get(a, Fraction(0)) * Q.get(b, Fraction(0))) for a in H for b in H) / 2
    require(two > Fraction(71, 100), f"Two-round split TV {two} <= 71/100")

    for k in (1, 2, 3):
        eq(1 - _tv(*_pq([Fraction(0), Fraction(1, 2), Fraction(1)], k)), Fraction(comb(2 * k, k), 4 ** k), f"(3,2,2) boundary TV k={k}")

    t = Fraction(1, 10**4)
    P, Q = _pq([Fraction(1, 2), Fraction(1, 2) + t, Fraction(1, 2) - t])
    M = _hist([[Fraction(1, 4)] * 4] * 3)
    c = sum((P.get(h, Fraction(0)) - Q.get(h, Fraction(0))) ** 2 / M[h] for h in M) / (t ** 6)
    require(abs(c - 256) < Fraction(1, 100) and abs(c - Fraction(256, 3)) > 100, f"Fixed-N kappa probe c={c}")

    for t_val in (Fraction(1, 6), Fraction(1, 4)):
        p_edge = (Fraction(0), t_val, 1 - t_val, Fraction(1))
        data = []
        for a in permutations(range(4)):
            s = _perm_sign(a)
            v = [
                prod(p_edge[x] if b else 1 - p_edge[x] for x, b in zip(a[1:], y))
                for y in product(range(2), repeat=3)
            ]
            data.append((s, v))
        C_plus = [
            [sum(v[i] * ((i == j) - v[j]) for s, v in data if s == 1) for j in range(8)]
            for i in range(8)
        ]
        C_minus = [
            [sum(v[i] * ((i == j) - v[j]) for s, v in data if s == -1) for j in range(8)]
            for i in range(8)
        ]
        eq(C_plus, C_minus, f"Edge covariance match at t={t_val}")
        G = [[x + Fraction(1, 8) for x in row] + [Fraction(i == j) for j in range(8)] for i, row in enumerate(C_plus)]
        for i in range(8):
            d = G[i][i]
            require(d > 0, f"Edge Laplacian pivot at t={t_val}")
            G[i] = [x / d for x in G[i]]
            for j in range(8):
                if i != j:
                    G[j] = [x - G[j][i] * y for x, y in zip(G[j], G[i])]
        V_pinv = [[x - Fraction(1, 8) for x in r[8:]] for r in G]
        c2_edge = sum(
            s1 * s2 * (sum(u[i] * V_pinv[i][j] * v[j] for i, j in product(range(8), repeat=2)) ** 3)
            for s1, u in data
            for s2, v in data
        ) / 12
        require(c2_edge > 0, f"Expected c_2 > 0 on boundary stratum at t={t_val}, got {c2_edge}")

    print("CHECK  Section 7 counterexamples & RC1 regressions (splitting, boundary TV, kappa, edge c_2): PASS")


def check_walsh_factor_three() -> None:
    """Two finite-h variance diagnostics using centered Walsh monomials at (4,3,2)."""
    W = {perm[1:]: Fraction(_perm_sign(perm), 24) for perm in permutations(range(4))}
    eq(W, {k: Fraction(v, 24) for k, v in _wext(3, 0).items()}, "Walsh target orientation")
    bits = list(product((0, 1), repeat=3))
    S0 = [
        [Fraction(1, 8) * (1 if i == j else 0) - Fraction(1, 64) for j in range(8)]
        for i in range(8)
    ]

    def exact_var(b: list[Fraction], h: Fraction, centered: bool) -> Fraction:
        p = [Fraction(1, 2) + h * x for x in b]
        Vinv = _inv_vander_fraction([x - Fraction(1, 2) for x in p] if centered else p)
        A3 = [[[Fraction(0) for _ in range(8)] for _ in range(8)] for _ in range(8)]
        for l in product(range(4), repeat=3):
            c = sum(
                val * Vinv[l[0]][x[0]] * Vinv[l[1]][x[1]] * Vinv[l[2]][x[2]]
                for x, val in W.items()
            )
            if c == 0:
                continue
            c /= 2
            vecs = []
            for t in (1, 2, 3):
                H = [ax for ax in range(3) if l[ax] >= t]
                v = []
                for bit in bits:
                    val = Fraction(1)
                    for ax in H:
                        val *= (Fraction(bit[ax]) - Fraction(1, 2)) if centered else Fraction(bit[ax])
                    v.append(val)
                vecs.append(v)
            f, g, hh = vecs
            for i in range(8):
                for j in range(8):
                    for k in range(8):
                        A3[i][j][k] += c * f[i] * g[j] * hh[k]
        A3s = [
            [
                [
                    (
                        A3[i][j][k]
                        + A3[i][k][j]
                        + A3[j][i][k]
                        + A3[j][k][i]
                        + A3[k][i][j]
                        + A3[k][j][i]
                    )
                    / 6
                    for k in range(8)
                ]
                for j in range(8)
            ]
            for i in range(8)
        ]
        B1 = [
            [[sum(A3s[i][j][k] * S0[k][c] for k in range(8)) for c in range(8)] for j in range(8)]
            for i in range(8)
        ]
        B2 = [
            [[sum(B1[i][j][c] * S0[j][b_] for j in range(8)) for c in range(8)] for b_ in range(8)]
            for i in range(8)
        ]
        B3 = [
            [[sum(B2[i][b_][c] * S0[i][a] for i in range(8)) for c in range(8)] for b_ in range(8)]
            for a in range(8)
        ]
        return 6 * sum(
            A3s[a][b_][c] * B3[a][b_][c] for a in range(8) for b_ in range(8) for c in range(8)
        )

    b = [Fraction(-1), Fraction(-1, 2), Fraction(1, 2), Fraction(1)]
    r10 = exact_var(b, Fraction(1, 10), False) / exact_var(b, Fraction(1, 10), True)
    r100 = exact_var(b, Fraction(1, 100), False) / exact_var(b, Fraction(1, 100), True)
    eq(r10, Fraction(2402, 801), "Walsh variance ratio at h=1/10")
    eq(r100, Fraction(24000002, 8000001), "Walsh variance ratio at h=1/100")
    require(abs(r100 - 3) < Fraction(1, 10**6), "Walsh finite-h diagnostic at h=1/100")
    print(f"CHECK  Walsh centered k-statistic finite-h variance comparison (h=1/100 ratio {r100}): PASS")


def check_lean_inventory() -> None:
    require(LEAN_DIR.is_dir(), f"Lean directory not found: {LEAN_DIR}")
    require(LEAN_UMBRELLA.is_file(), f"Lean umbrella file not found: {LEAN_UMBRELLA}")

    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    eq(len(lean_files), 15, "Expected 15 Lean modules in Alpha5/")

    thm_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.\']+)",
        re.M,
    )
    decl_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_.\']+)",
        re.M,
    )
    forbidden_pat = re.compile(r"\b(?:sorry|axiom|admit|unsafe|native_decide)\b")

    module_thms: dict[str, int] = {}
    module_decls: dict[str, set[str]] = {}
    total_thms = 0
    for f in lean_files:
        txt = f.read_text(encoding="utf-8")
        no_comments = re.sub(r"--[^\n]*", "", txt)
        no_comments = re.sub(r"/-.*?-/", "", no_comments, flags=re.S)
        bad = forbidden_pat.findall(no_comments)
        require(not bad, f"Forbidden Lean construct in {f.name}: {bad}")
        thms = thm_pat.findall(txt)
        decls = set(decl_pat.findall(txt))
        mod = f.stem
        module_thms[mod] = len(thms)
        module_decls[mod] = decls
        total_thms += len(thms)

    umbrella_txt = LEAN_UMBRELLA.read_text(encoding="utf-8")
    require(not forbidden_pat.findall(umbrella_txt), "Forbidden construct in Alpha5.lean")
    for mod in module_thms:
        require(f"import Alpha5.{mod}" in umbrella_txt, f"Missing import Alpha5.{mod} in Alpha5.lean")

    eq(total_thms, 274, "Total Lean theorem count")

    audit_txt = (LEAN_DIR / "AuditAlpha5.lean").read_text(encoding="utf-8")
    audited = re.findall(r"^#print axioms\s+(.+)$", audit_txt, re.M)
    eq(len(audited), 397, "Total audited declarations in AuditAlpha5.lean")

    rows = parse_tabular_rows(extract_table("tab:lean"))
    eq(len(rows), 15, "tab:lean must list all 15 modules")
    seen_mods = set()
    checked_ids = 0
    for row in rows:
        m_mod = re.search(r"\\code\{([^}]+)\}", row[0])
        require(m_mod is not None, f"Missing module \\code{{}} in {row[0]}")
        mod = m_mod.group(1)
        require(mod in module_thms, f"Unknown Lean module in tab:lean: {mod}")
        seen_mods.add(mod)
        eq(clean_int(row[1]), module_thms[mod], f"Theorem count mismatch for {mod}")
        for ident in re.findall(r"\\code\{([^}]+)\}", row[2]):
            if ident.startswith("#"):
                continue
            short = ident.split(".")[-1]
            require(
                short in module_decls[mod],
                f"Lean identifier {ident!r} (short={short!r}) not found in {mod}.lean",
            )
            checked_ids += 1
    eq(seen_mods, set(module_thms.keys()), "tab:lean must cover every module 1:1")
    require("274" in TEX and "397" in TEX and "15" in TEX, "Summary counts in main.tex")
    print(
        f"CHECK  Lean 4.34.1 inventory (15 modules, {total_thms} theorems, "
        f"{len(audited)} audited decls, {checked_ids} table identifiers verified, 0 forbidden): PASS"
    )


def check_bibtex() -> None:
    bib_txt = BIB_PATH.read_text(encoding="utf-8")
    defined = set(re.findall(r"@\w+\{([^,\s]+),", bib_txt))
    cited = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", TEX):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                cited.add(k)
    missing = cited - defined
    uncited = defined - cited
    require(not missing, f"Missing BibTeX keys: {sorted(missing)}")
    require(not uncited, f"Uncited BibTeX keys: {sorted(uncited)}")
    print(f"CHECK  BibTeX hygiene ({len(defined)} entries, 0 missing, 0 uncited): PASS")


def build_check(cross_platform: bool = False) -> None:
    tectonic = shutil.which("tectonic") or str(Path.home() / ".local/bin/tectonic")
    executable = Path(tectonic).resolve(strict=True)
    ref_path = ROOT / "main.pdf"
    require(ref_path.is_file(), f"Missing compiled PDF: {ref_path}")
    reference = ref_path.read_bytes()
    ref_digest = sha256(reference).hexdigest()

    env = dict(os.environ, SOURCE_DATE_EPOCH="1797379200", TZ="UTC")
    diagnostic = re.compile(
        r"^!|(?:^|[\s:])(?:warnings?|errors?|overfull|underfull|undefined)\b", re.I
    )

    first_pdf = None
    pages = None
    for run in (1, 2):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            shutil.copyfile(TEX_PATH, work / "main.tex")
            shutil.copyfile(BIB_PATH, work / "references.bib")
            res = subprocess.run(
                [str(executable), "--keep-logs", "main.tex"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"Tectonic run {run} failed:\n{res.stdout}\n{res.stderr}")
            log = (work / "main.log").read_text(encoding="utf-8", errors="replace")
            blg = (work / "main.blg").read_text(encoding="utf-8", errors="replace")
            combined = "\n".join((log, blg, res.stdout, res.stderr))
            bad = [line for line in combined.splitlines() if diagnostic.search(line)]
            require(not bad, f"Tectonic diagnostics on run {run}:\n" + "\n".join(bad))
            m_pages = re.search(r"Output written on .*?\((\d+) pages", log)
            require(m_pages is not None, "Could not parse page count from main.log")
            pages = int(m_pages.group(1))
            pdf = (work / "main.pdf").read_bytes()
            if first_pdf is None:
                first_pdf = pdf
            else:
                require(pdf == first_pdf, "The two isolated Tectonic builds differ!")

    local_digest = sha256(first_pdf).hexdigest()
    if not cross_platform or (platform.system(), platform.machine()) == ("Darwin", "arm64"):
        require(first_pdf == reference, f"Isolated build ({local_digest}) differs from {ref_path} ({ref_digest})")
        print(
            f"BUILD  Tectonic 0.17.0: {pages} pages, 0 diagnostics, "
            f"double-build byte-identical to main.pdf, SHA-256 {ref_digest}"
        )
    else:
        pdftotext = shutil.which("pdftotext")
        require(pdftotext is not None, "cross-platform check requires pdftotext in PATH")
        with tempfile.TemporaryDirectory() as tmp:
            local_pdf = Path(tmp) / "local.pdf"
            local_pdf.write_bytes(first_pdf)
            def raw_pages(path: Path) -> list[list[bytes]]:
                data = subprocess.check_output([pdftotext, "-raw", str(path), "-"])
                return [re.findall(rb"[^ \t\n\r]+", page) for page in data.split(b"\f")]
            require(raw_pages(ref_path) == raw_pages(local_pdf), "Ordered pdftotext -raw tokens differ per page!")
            ref_txt = subprocess.check_output([pdftotext, "-layout", str(ref_path), "-"])
            loc_txt = subprocess.check_output([pdftotext, "-layout", str(local_pdf), "-"])
            require(
                loc_txt == ref_txt,
                f"pdftotext -layout differs (ordered raw tokens per page match); inspect {ref_digest} vs {local_digest} visually before acceptance.",
            )
        byte_note = "byte-identical" if first_pdf == reference else f"local SHA-256 {local_digest} vs ref {ref_digest}"
        print(
            f"BUILD  Tectonic 0.17.0 (cross-platform): {pages} pages, 0 diagnostics, "
            f"local double-build deterministic, ordered raw tokens & pdftotext -layout identical ({byte_note})"
        )


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--build",
        action="store_true",
        help="Run deterministic double-build Tectonic verification against main.pdf",
    )
    parser.add_argument(
        "--cross-platform",
        action="store_true",
        help="With --build on non-release platforms: verify local double-build byte-identity, identical ordered pdftotext -raw tokens per page, and exact pdftotext -layout match with main.pdf",
    )
    args = parser.parse_args()

    check_delay_table()
    check_rigidity_table()
    check_pasch_and_fixed()
    check_lattice_table()
    check_fekete_table()
    check_rary_rates_table()
    check_orientation_and_interpolation()
    check_generic_cost()
    check_stat_examples()
    check_walsh_factor_three()
    check_lean_inventory()
    check_bibtex()
    if args.build:
        build_check(cross_platform=args.cross_platform)
    print("check_alpha5_paper.py PASS")


if __name__ == "__main__":
    main()
