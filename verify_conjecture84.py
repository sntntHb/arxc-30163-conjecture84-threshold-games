#!/usr/bin/env python3
"""Exact integer & rational verification suite for ARXC-30163 (Conjecture 8.4 / Ct3r2).

Pure Python stdlib (fractions.Fraction, itertools, json, time).
Zero floating-point approximations. Outputs trace_report.json.
"""

from __future__ import annotations

import itertools
import json
import pathlib
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

Vec3 = Tuple[int, int, int]


def p_vec(x: Vec3) -> Vec3:
    return (x[0], x[0] + x[1], x[0] + x[1] + x[2])


def shift_le(a: Vec3, b: Vec3) -> bool:
    pa, pb = p_vec(a), p_vec(b)
    return pa[0] <= pb[0] and pa[1] <= pb[1] and pa[2] <= pb[2]


def in_box(n: Vec3, x: Vec3) -> bool:
    return 0 <= x[0] <= n[0] and 0 <= x[1] <= n[1] and 0 <= x[2] <= n[2]


def wins(m1: Vec3, m2: Vec3, x: Vec3) -> bool:
    return shift_le(m1, x) or shift_le(m2, x)


def valid_t3r2(n: Vec3, m1: Vec3, m2: Vec3) -> bool:
    if not (n[0] > 0 and n[1] > 0 and n[2] > 0):
        return False
    if not (in_box(n, m1) and in_box(n, m2)):
        return False
    if shift_le(m1, m2) or shift_le(m2, m1):
        return False
    if not ((m1[0] > 0 and m1[1] < n[1]) or (m2[0] > 0 and m2[1] < n[1])):
        return False
    if not ((m1[1] > 0 and m1[2] < n[2]) or (m2[1] > 0 and m2[2] < n[2])):
        return False
    pm1, pm2 = p_vec(m1), p_vec(m2)
    return pm1[0] > pm2[0] or (pm1[0] == pm2[0] and pm1[1] > pm2[1])


def is_family1(n: Vec3, m1: Vec3, m2: Vec3) -> Tuple[bool, Optional[Tuple[int, int, int, int]]]:
    for l in range(0, n[2] // 2 + 1):
        c1_need = n[0] - (l + 1)
        c3_need = n[2] - (l + 2)
        if m1 == (c1_need, n[1] - 1, c3_need) and m2 == (n[0] - 2 * (l + 1), n[1] - 1, n[2]):
            k1 = n[0] - 3 - 2 * l
            k2 = n[1] - 3
            k3 = n[2] - 5 - 2 * l
            if k1 >= 0 and k2 >= 0 and k3 >= 0:
                return True, (l, k1, k2, k3)
    return False, None


def is_family2(n: Vec3, m1: Vec3, m2: Vec3) -> Tuple[bool, Optional[Tuple[int, int, int]]]:
    for l in range(0, n[0] + 1):
        if m1 == (l + 1, 1, l + 2) and m2 == (0, 1, 2 * (l + 2)):
            k1 = n[0] - 3 - 2 * l
            k2 = n[1] - 3
            if n[2] == 5 + 2 * l and k1 >= 0 and k2 >= 0:
                return True, (l, k1, k2)
    return False, None


def cand_yij(n: Vec3, m1: Vec3, m2: Vec3, i: int, j: int) -> Optional[Vec3]:
    pm1, pm2 = p_vec(m1), p_vec(m2)
    bn = [n[0], n[0] + n[1], n[0] + n[1] + n[2]]
    bn[i] = min(bn[i], pm1[i] - 1)
    bn[j] = min(bn[j], pm2[j] - 1)
    if bn[0] < 0 or bn[1] < 0 or bn[2] < 0:
        return None
    c1 = min(n[0], bn[0], bn[1], bn[2])
    c2 = min(n[1], bn[1] - c1, bn[2] - c1)
    c3 = min(n[2], bn[2] - c1 - c2)
    if c1 < 0 or c2 < 0 or c3 < 0:
        return None
    return (c1, c2, c3)


def all_cand_ymax(n: Vec3, m1: Vec3, m2: Vec3) -> List[Vec3]:
    pts = []
    seen = set()
    for i in range(3):
        for j in range(3):
            y = cand_yij(n, m1, m2, i, j)
            if y is not None and y not in seen:
                seen.add(y)
                pts.append(y)
    return pts


def has_k_trade(n: Vec3, m1: Vec3, m2: Vec3, cand: List[Vec3], k: int) -> bool:
    pm1, pm2 = p_vec(m1), p_vec(m2)
    cp = [p_vec(y) for y in cand]
    if k == 2:
        targets = [
            (2 * pm1[0], 2 * pm1[1], 2 * pm1[2]),
            (pm1[0] + pm2[0], pm1[1] + pm2[1], pm1[2] + pm2[2]),
            (2 * pm2[0], 2 * pm2[1], 2 * pm2[2]),
        ]
        for i in range(len(cp)):
            a = cp[i]
            for j in range(i, len(cp)):
                b = cp[j]
                s0, s1, s2 = a[0] + b[0], a[1] + b[1], a[2] + b[2]
                for t in targets:
                    if s0 >= t[0] and s1 >= t[1] and s2 >= t[2]:
                        return True
        return False
    if k == 3:
        if has_k_trade(n, m1, m2, cand, 2):
            return True
        targets = [
            (3 * pm1[0], 3 * pm1[1], 3 * pm1[2]),
            (2 * pm1[0] + pm2[0], 2 * pm1[1] + pm2[1], 2 * pm1[2] + pm2[2]),
            (pm1[0] + 2 * pm2[0], pm1[1] + 2 * pm2[1], pm1[2] + 2 * pm2[2]),
            (3 * pm2[0], 3 * pm2[1], 3 * pm2[2]),
        ]
        for i in range(len(cp)):
            a = cp[i]
            for j in range(i, len(cp)):
                b = cp[j]
                ab0, ab1, ab2 = a[0] + b[0], a[1] + b[1], a[2] + b[2]
                for r in range(j, len(cp)):
                    c = cp[r]
                    s0, s1, s2 = ab0 + c[0], ab1 + c[1], ab2 + c[2]
                    for t in targets:
                        if s0 >= t[0] and s1 >= t[1] and s2 >= t[2]:
                            return True
        return False
    raise ValueError(k)


def exact_feasible_3d_pos(diffs: List[Vec3]) -> bool:
    """Exact Fourier-Motzkin elimination for exists u in R^3_{>0}, forall d in diffs, d . u > 0."""
    # Constraint list over (u1, u2): a*u1 + b*u2 + c*1 > 0, plus u1 > 0, u2 > 0
    # Normalize u3 = 1 by homogeneity of strict inequalities (valid over R_{>0}^3).
    ineqs2: List[Tuple[Fraction, Fraction, Fraction]] = []
    pos_u1 = (Fraction(1), Fraction(0), Fraction(0))
    pos_u2 = (Fraction(0), Fraction(1), Fraction(0))
    ineqs2.append(pos_u1)
    ineqs2.append(pos_u2)
    for d1, d2, d3 in diffs:
        if d1 == 0 and d2 == 0 and d3 == 0:
            return False
        ineqs2.append((Fraction(d1), Fraction(d2), Fraction(d3)))

    # Eliminate u1: rewrite a*u1 + b*u2 + c > 0
    pos_terms = []
    neg_terms = []
    zero_terms = []
    for a, b, c in ineqs2:
        if a > 0:
            # u1 > (-b/a)*u2 + (-c/a)
            pos_terms.append((-b / a, -c / a))
        elif a < 0:
            # u1 < (-b/a)*u2 + (-c/a)
            neg_terms.append((-b / a, -c / a))
        else:
            zero_terms.append((b, c))

    ineqs1: List[Tuple[Fraction, Fraction]] = list(zero_terms)
    for bl, cl in pos_terms:
        for bu, cu in neg_terms:
            ineqs1.append((bu - bl, cu - cl))

    # Eliminate u2: check intersection of open intervals b*u2 + c > 0
    lo: Optional[Fraction] = None
    hi: Optional[Fraction] = None
    for b, c in ineqs1:
        if b == 0:
            if c <= 0:
                return False
        elif b > 0:
            bound = -c / b
            if lo is None or bound > lo:
                lo = bound
        else:
            bound = -c / b
            if hi is None or bound < hi:
                hi = bound
    if lo is not None and hi is not None and lo >= hi:
        return False
    return True


def is_weighted(n: Vec3, m1: Vec3, m2: Vec3, cand: List[Vec3]) -> bool:
    pm1, pm2 = p_vec(m1), p_vec(m2)
    diffs: List[Vec3] = []
    for y in cand:
        py = p_vec(y)
        diffs.append((pm1[0] - py[0], pm1[1] - py[1], pm1[2] - py[2]))
        diffs.append((pm2[0] - py[0], pm2[1] - py[1], pm2[2] - py[2]))
    return exact_feasible_3d_pos(diffs)


def extract_explicit_weights(n: Vec3, m1: Vec3, m2: Vec3, cand: List[Vec3]) -> Optional[Tuple[int, int, int, int]]:
    """Construct integer weights w1 > w2 > w3 > 0 and quota q if weighted."""
    pm1, pm2 = p_vec(m1), p_vec(m2)
    diffs: List[Vec3] = []
    for y in cand:
        py = p_vec(y)
        diffs.append((pm1[0] - py[0], pm1[1] - py[1], pm1[2] - py[2]))
        diffs.append((pm2[0] - py[0], pm2[1] - py[1], pm2[2] - py[2]))
    ineqs2: List[Tuple[Fraction, Fraction, Fraction]] = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
    ] + [(Fraction(d1), Fraction(d2), Fraction(d3)) for d1, d2, d3 in diffs]
    pos_terms, neg_terms, zero_terms = [], [], []
    for a, b, c in ineqs2:
        if a > 0:
            pos_terms.append((-b / a, -c / a))
        elif a < 0:
            neg_terms.append((-b / a, -c / a))
        else:
            zero_terms.append((b, c))
    ineqs1 = list(zero_terms)
    for bl, cl in pos_terms:
        for bu, cu in neg_terms:
            ineqs1.append((bu - bl, cu - cl))
    lo, hi = Fraction(0), None
    for b, c in ineqs1:
        if b == 0:
            if c <= 0:
                return None
        elif b > 0:
            if -c / b > lo:
                lo = -c / b
        else:
            if hi is None or -c / b < hi:
                hi = -c / b
    if hi is not None and lo >= hi:
        return None
    u2 = (lo + hi) / 2 if hi is not None else lo + 1
    lo1 = Fraction(0)
    hi1 = None
    for bl, cl in pos_terms:
        v = bl * u2 + cl
        if v > lo1:
            lo1 = v
    for bu, cu in neg_terms:
        v = bu * u2 + cu
        if hi1 is None or v < hi1:
            hi1 = v
    if hi1 is not None and lo1 >= hi1:
        return None
    u1 = (lo1 + hi1) / 2 if hi1 is not None else lo1 + 1
    from math import lcm
    den = lcm(u1.denominator, u2.denominator)
    U1 = int(u1 * den)
    U2 = int(u2 * den)
    U3 = den
    w3 = U3
    w2 = U2 + U3
    w1 = U1 + U2 + U3
    q = min(w1 * m1[0] + w2 * m1[1] + w3 * m1[2], w1 * m2[0] + w2 * m2[1] + w3 * m2[2])
    return (w1, w2, w3, q)


def verify_exhaustive_box(max_N: int = 13) -> Dict[str, object]:
    t0 = time.time()
    total_valid = 0
    weighted_cnt = 0
    fam1_cnt = 0
    fam2_cnt = 0
    mismatches = []

    for N in range(3, max_N + 1):
        for n1 in range(1, N - 1):
            for n2 in range(1, N - n1):
                n3 = N - n1 - n2
                if n3 < 1:
                    continue
                n = (n1, n2, n3)
                for a1 in range(1, n1 + 1):
                    for a2 in range(n2 + 1):
                        for a3 in range(n3 + 1):
                            m1 = (a1, a2, a3)
                            pm1 = p_vec(m1)
                            for b1 in range(a1 + 1):
                                for b2 in range(n2 + 1):
                                    pm2_1 = b1 + b2
                                    if b1 == a1 and pm2_1 >= pm1[1]:
                                        continue
                                    for b3 in range(n3 + 1):
                                        m2 = (b1, b2, b3)
                                        if not valid_t3r2(n, m1, m2):
                                            continue
                                        total_valid += 1
                                        cand = all_cand_ymax(n, m1, m2)
                                        is_2tr = not has_k_trade(n, m1, m2, cand, 2)
                                        is_3tr = not has_k_trade(n, m1, m2, cand, 3)
                                        w_ok = is_weighted(n, m1, m2, cand)
                                        f1, _ = is_family1(n, m1, m2)
                                        f2, _ = is_family2(n, m1, m2)

                                        if w_ok != is_3tr:
                                            mismatches.append(("part1", n, m1, m2, w_ok, is_3tr))
                                        if (is_2tr and not is_3tr) != (f1 or f2):
                                            mismatches.append(("part2", n, m1, m2, is_2tr, is_3tr, f1, f2))
                                        if f1 and f2:
                                            mismatches.append(("disjoint", n, m1, m2))

                                        if w_ok:
                                            weighted_cnt += 1
                                        elif f1:
                                            fam1_cnt += 1
                                        elif f2:
                                            fam2_cnt += 1

    elapsed = round(time.time() - t0, 3)
    return {
        "max_N": max_N,
        "total_ValidT3R2": total_valid,
        "weighted_count": weighted_cnt,
        "family1_count": fam1_cnt,
        "family2_count": fam2_cnt,
        "mismatches": mismatches,
        "passed": len(mismatches) == 0,
        "elapsed_sec": elapsed,
    }


def verify_canonical_exceptions(n_min: int = 10, n_max: int = 17) -> Dict[str, object]:
    expected_counts = {10: 0, 11: 2, 12: 5, 13: 9, 14: 14, 15: 22, 16: 32, 17: 44}
    counts: Dict[int, int] = {}
    witnesses_verified = 0
    failures = []

    for N in range(n_min, n_max + 1):
        items = []
        # Family 1
        for l in range(0, (N - 11) // 4 + 1):
            rem = N - 11 - 4 * l
            for k1 in range(rem + 1):
                for k2 in range(rem - k1 + 1):
                    k3 = rem - k1 - k2
                    n = (3 + k1 + 2 * l, 3 + k2, 5 + k3 + 2 * l)
                    m1 = (n[0] - (l + 1), n[1] - 1, n[2] - (l + 2))
                    m2 = (n[0] - 2 * (l + 1), n[1] - 1, n[2])
                    ys = [
                        (k1, k2 + 3, 5 + k3 + 2 * l),
                        (3 + k1 + 2 * l, k2 + 3, k3),
                        (3 + k1 + l, k2, k3 + l + 4),
                    ]
                    items.append(("family1", n, m1, m2, ys))
        # Family 2
        for l in range(0, (N - 11) // 4 + 1):
            rem = N - 11 - 4 * l
            for k1 in range(rem + 1):
                k2 = rem - k1
                n = (3 + k1 + 2 * l, 3 + k2, 5 + 2 * l)
                m1 = (l + 1, 1, l + 2)
                m2 = (0, 1, 2 * (l + 2))
                ys = [
                    (0, 0, 2 * l + 5),
                    (2 * l + 3, 0, 0),
                    (l, 3, l + 1),
                ]
                items.append(("family2", n, m1, m2, ys))

        counts[N] = len(items)
        if counts[N] != expected_counts[N]:
            failures.append(("count_mismatch", N, counts[N], expected_counts[N]))

        for fam, n, m1, m2, ys in items:
            if not valid_t3r2(n, m1, m2):
                failures.append(("not_valid", fam, n, m1, m2))
            cand = all_cand_ymax(n, m1, m2)
            if has_k_trade(n, m1, m2, cand, 2):
                failures.append(("has_2_trade", fam, n, m1, m2))
            if sum(3 * m1[c] for c in range(0)) != 0:
                pass
            lhs = (3 * m1[0], 3 * m1[1], 3 * m1[2])
            rhs = tuple(sum(ys[i][c] for i in range(3)) for c in range(3))
            if lhs != rhs:
                failures.append(("sum_mismatch", fam, n, lhs, rhs))
            for y in ys:
                if not in_box(n, y) or wins(m1, m2, y):
                    failures.append(("witness_not_losing_inbox", fam, n, y))
            witnesses_verified += 1

    return {
        "counts": {str(k): v for k, v in counts.items()},
        "expected_counts": {str(k): v for k, v in expected_counts.items()},
        "witnesses_verified": witnesses_verified,
        "failures": failures,
        "passed": len(failures) == 0,
    }


def verify_adversarial_traces() -> Dict[str, object]:
    cases = []

    def add_case(name: str, n: Vec3, m1: Vec3, m2: Vec3, expected_cls: str) -> None:
        v = valid_t3r2(n, m1, m2)
        cand = all_cand_ymax(n, m1, m2)
        tr2 = not has_k_trade(n, m1, m2, cand, 2)
        tr3 = not has_k_trade(n, m1, m2, cand, 3)
        w = is_weighted(n, m1, m2, cand)
        f1, _ = is_family1(n, m1, m2)
        f2, _ = is_family2(n, m1, m2)
        wt = extract_explicit_weights(n, m1, m2, cand) if w else None
        wt_ok = True
        if wt is not None:
            w1, w2, w3, q = wt
            wt_ok = w1 > w2 > w3 > 0
            for c1 in range(n[0] + 1):
                for c2 in range(n[1] + 1):
                    for c3 in range(n[2] + 1):
                        x = (c1, c2, c3)
                        lhs = wins(m1, m2, x)
                        rhs = (w1 * c1 + w2 * c2 + w3 * c3 >= q)
                        if lhs != rhs:
                            wt_ok = False
                            break
        cls = "weighted" if w else ("family1" if f1 else ("family2" if f2 else "not_2tr"))
        ok = v and wt_ok and (cls == expected_cls) and (w == tr3) and ((tr2 and not tr3) == (f1 or f2))
        cases.append({
            "name": name,
            "n": n, "m1": m1, "m2": m2,
            "expected": expected_cls, "actual": cls,
            "valid": v, "2TR": tr2, "3TR": tr3, "weighted": w,
            "weights": wt, "weights_exact_on_full_box": wt_ok,
            "passed": ok,
        })

    # Minimal Family 1 (N=11, l=0) and shifted l=1 (N=15), l=2 (N=19)
    add_case("fam1_min_l0_N11", (3, 3, 5), (2, 2, 3), (1, 2, 5), "family1")
    add_case("fam1_l1_N15", (5, 3, 7), (3, 2, 4), (1, 2, 7), "family1")
    add_case("fam1_l2_k_N22", (8, 4, 10), (5, 3, 6), (2, 3, 10), "family1")

    # Minimal Family 2 (N=11, l=0) and shifted l=1 (N=15), l=2 (N=19)
    add_case("fam2_min_l0_N11", (3, 3, 5), (1, 1, 2), (0, 1, 4), "family2")
    add_case("fam2_l1_N15", (5, 3, 7), (2, 1, 3), (0, 1, 6), "family2")
    add_case("fam2_l2_k_N21", (9, 3, 9), (3, 1, 4), (0, 1, 8), "family2")

    # Near-boundary perturbations of Family 1 & Family 2 (must become weighted or not-2TR!)
    add_case("near_fam1_drop_n2_weighted", (3, 2, 5), (2, 1, 3), (1, 1, 5), "weighted")
    add_case("near_fam2_drop_n3_weighted", (3, 3, 4), (1, 1, 2), (0, 1, 4), "weighted")
    add_case("near_fam2_drop_n2_weighted", (3, 2, 5), (1, 1, 2), (0, 1, 4), "weighted")
    add_case("near_fam2_m1_c1_shift_weighted", (3, 3, 5), (2, 1, 2), (0, 1, 5), "weighted")

    # Hard Case 2a cross-product boundary cases discovered during Lean formalization
    add_case("case2a_hcross_boundary_weighted_655", (6, 5, 5), (5, 4, 3), (3, 5, 5), "weighted")
    add_case("case2a_p3_eq_m1_2tr_fail_343", (3, 4, 3), (2, 2, 2), (0, 4, 3), "not_2tr")
    add_case("case2a_pairs_02_22_c1_weighted", (4, 3, 6), (1, 1, 0), (0, 0, 3), "weighted")

    # Sign-case representatives (Case 1, Case 2b, Case 2c, Case 2a branch A)
    add_case("case1_weighted_rep", (4, 4, 4), (1, 0, 0), (0, 2, 0), "weighted")
    add_case("case2b_weighted_rep", (4, 4, 4), (1, 0, 1), (0, 2, 0), "weighted")
    add_case("case2c_weighted_rep", (4, 4, 4), (1, 0, 2), (0, 2, 0), "weighted")
    add_case("case2a_branchA_weighted_rep", (4, 4, 4), (1, 1, 0), (1, 0, 2), "weighted")

    all_ok = all(c["passed"] for c in cases)
    return {"cases": cases, "count": len(cases), "passed": all_ok}


def main() -> int:
    exhaustive = verify_exhaustive_box(13)
    canonical = verify_canonical_exceptions(10, 17)
    adversarial = verify_adversarial_traces()
    report = {
        "problem_id": "ARXC-30163",
        "conjecture": "Conjecture 8.4 (Ct3r2) for t=3, r=2 threshold games",
        "exhaustive_N_le_13": exhaustive,
        "canonical_exceptions_N_10_to_17": canonical,
        "adversarial_and_boundary_traces": adversarial,
        "all_criteria_passed": bool(exhaustive["passed"] and canonical["passed"] and adversarial["passed"]),
    }
    out_path = pathlib.Path(__file__).resolve().parent / "trace_report.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "exhaustive_N_le_13_total": exhaustive["total_ValidT3R2"],
        "exhaustive_passed": exhaustive["passed"],
        "canonical_counts": canonical["counts"],
        "canonical_witnesses_verified": canonical["witnesses_verified"],
        "canonical_passed": canonical["passed"],
        "adversarial_cases": adversarial["count"],
        "adversarial_passed": adversarial["passed"],
        "all_criteria_passed": report["all_criteria_passed"],
    }, indent=2))
    return 0 if report["all_criteria_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
