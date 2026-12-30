#!/usr/bin/env python3
"""
Positive and negative control suite for the frozen verifier verify_cone_graceful.py.
Every positive control must PASS; every negative control must RAISE VerificationError.
"""

import sys
from verify_cone_graceful import (
    VerificationError,
    verify_direct,
    verify_single_template,
    verify_paired_template,
)


def expect_pass(name: str, fn) -> None:
    res = fn()
    assert res.get("ok") is True, f"{name} did not return ok=True"
    print(f"[PASS POSITIVE] {name}: {res}")


def expect_reject(name: str, fn, expected_substr: str) -> None:
    try:
        fn()
    except VerificationError as exc:
        msg = str(exc)
        assert expected_substr in msg, f"{name}: got '{msg}', expected substring '{expected_substr}'"
        print(f"[PASS NEGATIVE] {name}: rejected as expected ({msg})")
        return
    raise AssertionError(f"{name}: unexpectedly PASSED!")


def main() -> None:
    # --- POSITIVE CONTROLS ---
    # 1. C_3 + Kbar_1 = K_4 (m = 6): rim [0, 1, 4], apex [6]
    expect_pass("C3 + Kbar1 (K4)", lambda: verify_direct(3, 1, [0, 1, 4], [6]))

    # 2. C_4 + Kbar_2 from Zhou et al. (2019) Figure 1 (m = 12): rim [0, 12, 6, 9], apices [1, 2]
    expect_pass("C4 + Kbar2 (Zhou Fig 1)", lambda: verify_direct(4, 2, [0, 12, 6, 9], [1, 2]))

    # 3. C_5 + Kbar_q from Brundage / Zhou Prop 2: tokens [0, -1, -4, 3, -2], a=2, b=3
    expect_pass(
        "C5 + Kbar_q single-step (Brundage)",
        lambda: verify_single_template(5, 2, 3, [0, -1, -4, 3, -2]),
    )

    # 4. C_9 + Kbar_q from Zhou Prop 3: a=1, b=4, rim [0, m, 5, m-7, 3, m-8, m-3, 4, m-2]
    expect_pass(
        "C9 + Kbar_q single-step (Zhou Prop 3)",
        lambda: verify_single_template(9, 1, 4, [0, -1, 5, -8, 3, -9, -4, 4, -3]),
    )

    # 5. C_18 + Kbar_{2t+1} paired-step seed from Lyle (2026)
    expect_pass(
        "C18 + Kbar_{2t+1} paired-step (Lyle 2026)",
        lambda: verify_paired_template(
            18,
            0,
            23,
            32,
            [-1, -13, -2, -7, 8, -3, 1, -21, -23, -20, 7, -9, -5, 13, -6, 6, -8, 9],
        ),
    )

    # --- NEGATIVE CONTROLS ---
    # 1. Duplicate vertex label
    expect_reject(
        "Duplicate vertex label (C3+Kbar1)",
        lambda: verify_direct(3, 1, [0, 1, 1], [6]),
        "duplicate vertex labels",
    )

    # 2. Out-of-range label (> m)
    expect_reject(
        "Out-of-range label > m (C3+Kbar1)",
        lambda: verify_direct(3, 1, [0, 1, 4], [7]),
        "out-of-range label",
    )

    # 3. Negative label (< 0)
    expect_reject(
        "Negative vertex label",
        lambda: verify_direct(3, 1, [-1, 1, 4], [6]),
        "out-of-range label",
    )

    # 4. Duplicate edge weight / missing edge weight (C4+Kbar2 with swapped labels)
    expect_reject(
        "Duplicate/missing edge weight (C4+Kbar2 corrupted)",
        lambda: verify_direct(4, 2, [0, 12, 9, 6], [1, 2]),
        "edge weights not bijective",
    )

    # 5. Closing rim edge sensitivity (swap rim vertices 0 and 1 in C5+Kbar1 so closing edge changes)
    # In C5+Kbar1: rim [0, 10, 7, 3, 9], apex [2] is valid; swapping 7 and 3 breaks rim weights!
    expect_reject(
        "Corrupted rim edge order (C5+Kbar1)",
        lambda: verify_direct(5, 1, [0, 10, 3, 7, 9], [2]),
        "edge weights not bijective",
    )

    # 6. Broken paired-step lifting (change moving -23 to constant 14 in p=18: preserves base wheel, fails lift)
    expect_reject(
        "Broken paired-step lift (p=18 moving->const corruption)",
        lambda: verify_paired_template(
            18,
            0,
            23,
            32,
            [-1, -13, -2, -7, 8, -3, 1, -21, 14, -20, 7, -9, -5, 13, -6, 6, -8, 9],
        ),
        "paired spoke multiset mismatch",
    )

    # 7. Broken single-step lifting (valid q=1 wheel but invalid induction step)
    expect_reject(
        "Broken single-step lift (wrong b=2 in C5)",
        lambda: verify_single_template(5, 2, 2, [0, -1, -4, 3, -2]),
        "edge weights not bijective",
    )

    print("ALL 5 POSITIVE AND 7 NEGATIVE CONTROLS PASSED!")


if __name__ == "__main__":
    main()
