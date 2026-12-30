#!/usr/bin/env python3
"""
Positive and negative control suite for the verifier verify_cone_graceful.py.
Every positive control must PASS; every negative control must RAISE VerificationError
(or exit nonzero via CLI). All checks stay active under python3 -O.
"""

from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
VERIFIER_PY = HERE / "verify_cone_graceful.py"
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from verify_cone_graceful import (  # noqa: E402
    VerificationError,
    verify_direct,
    verify_single_template,
    verify_paired_template,
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _python_cmd(*args: str) -> list[str]:
    cmd = [sys.executable]
    if sys.flags.dont_write_bytecode:
        cmd.append("-B")
    if sys.flags.optimize == 1:
        cmd.append("-O")
    elif sys.flags.optimize >= 2:
        cmd.append("-OO")
    cmd.extend(args)
    return cmd


def expect_pass(name: str, fn) -> None:
    res = fn()
    _require(res.get("ok") is True, f"{name} did not return ok=True")
    print(f"[PASS POSITIVE] {name}: {res}")


def expect_reject(name: str, fn, expected_substr: str) -> None:
    try:
        fn()
    except VerificationError as exc:
        msg = str(exc)
        _require(
            expected_substr in msg,
            f"{name}: got '{msg}', expected substring '{expected_substr}'",
        )
        print(f"[PASS NEGATIVE] {name}: rejected as expected ({msg})")
        return
    raise ValueError(f"{name}: unexpectedly PASSED!")


def expect_cli_pass(name: str, args: list[str]) -> None:
    proc = subprocess.run(
        _python_cmd(str(VERIFIER_PY), *args),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(
        proc.returncode == 0,
        f"{name}: CLI expected exit 0, got {proc.returncode}: stderr={proc.stderr!r}",
    )
    print(f"[PASS CLI POSITIVE] {name}: {proc.stdout.strip()}")


def expect_cli_reject(name: str, args: list[str], expected_substr: str) -> None:
    proc = subprocess.run(
        _python_cmd(str(VERIFIER_PY), *args),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(
        proc.returncode != 0,
        f"{name}: CLI unexpectedly passed with exit 0: stdout={proc.stdout!r}",
    )
    _require(
        expected_substr in proc.stderr,
        f"{name}: CLI stderr {proc.stderr!r} missing expected substring {expected_substr!r}",
    )
    print(f"[PASS CLI NEGATIVE] {name}: rejected rc={proc.returncode} ({proc.stderr.strip()})")


def run_cli_controls() -> tuple[int, int]:
    pos_count = 0
    neg_count = 0
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)

        # CLI positive controls
        expect_cli_pass("CLI --selftest", ["--selftest"])
        pos_count += 1

        valid_json = tmp / "valid_direct.json"
        valid_json.write_text(
            '{"p": 3, "q": 1, "m": 6, "rim": [0, 1, 4], "apices": [6]}\n',
            encoding="utf-8",
        )
        expect_cli_pass("CLI direct valid JSON", ["direct", str(valid_json)])
        pos_count += 1

        valid_single = tmp / "valid_single.txt"
        valid_single.write_text("5 2 3 0 -1 -4 3 -2\n", encoding="utf-8")
        expect_cli_pass("CLI single valid text", ["single", str(valid_single)])
        pos_count += 1

        valid_paired = tmp / "valid_paired.txt"
        valid_paired.write_text(
            "18 0 23 32 -1 -13 -2 -7 8 -3 1 -21 -23 -20 7 -9 -5 13 -6 6 -8 9\n",
            encoding="utf-8",
        )
        expect_cli_pass("CLI paired valid text", ["paired", str(valid_paired)])
        pos_count += 1

        # CLI negative controls: non-finite JSON, overflow float, duplicate keys, bool, float, bad counts
        bad_json_cases = [
            ("CLI JSON NaN", '{"p": 3, "q": 1, "rim": [0, 1, NaN], "apices": [6]}', "non-finite JSON constant"),
            ("CLI JSON Infinity", '{"p": 3, "q": 1, "rim": [0, 1, Infinity], "apices": [6]}', "non-finite JSON constant"),
            ("CLI JSON -Infinity", '{"p": 3, "q": 1, "rim": [0, 1, -Infinity], "apices": [6]}', "non-finite JSON constant"),
            ("CLI JSON 1e999", '{"p": 3, "q": 1, "rim": [0, 1, 1e999], "apices": [6]}', "non-finite JSON float"),
            ("CLI JSON duplicate key", '{"p": 3, "p": 3, "q": 1, "rim": [0, 1, 4], "apices": [6]}', "duplicate JSON key"),
            ("CLI JSON bool q", '{"p": 3, "q": true, "rim": [0, 1, 4], "apices": [6]}', "non-int q"),
            ("CLI JSON bool label", '{"p": 3, "q": 1, "rim": [false, 1, 4], "apices": [6]}', "non-int rim_labels[0]"),
            ("CLI JSON float label", '{"p": 3, "q": 1, "rim": [0.0, 1, 4], "apices": [6]}', "non-int rim_labels[0]"),
            ("CLI JSON corrupted m", '{"p": 3, "q": 1, "m": 7, "rim": [0, 1, 4], "apices": [6]}', "claimed m=7"),
            ("CLI JSON corrupted witness", '{"p": 4, "q": 2, "rim": [0, 12, 9, 6], "apices": [1, 2]}', "edge weights not bijective"),
        ]
        for idx, (label, payload, expected_substr) in enumerate(bad_json_cases):
            bad_path = tmp / f"bad_{idx}.json"
            bad_path.write_text(payload, encoding="utf-8")
            expect_cli_reject(label, ["direct", str(bad_path)], expected_substr)
            neg_count += 1

        bad_single = tmp / "bad_single.txt"
        bad_single.write_text("5 2 2 0 -1 -4 3 -2\n", encoding="utf-8")
        expect_cli_reject("CLI single corrupted lift", ["single", str(bad_single)], "edge weights not bijective")
        neg_count += 1

        bad_paired = tmp / "bad_paired.txt"
        bad_paired.write_text(
            "18 0 23 32 -1 -13 -2 -7 8 -3 1 -21 14 -20 7 -9 -5 13 -6 6 -8 9\n",
            encoding="utf-8",
        )
        expect_cli_reject("CLI paired corrupted lift", ["paired", str(bad_paired)], "paired spoke multiset mismatch")
        neg_count += 1

    return pos_count, neg_count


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

    # 8. Boolean rejection in direct and template APIs
    expect_reject(
        "Boolean q rejected (C3+Kbar1)",
        lambda: verify_direct(3, True, [0, 1, 4], [6]),
        "non-int q",
    )
    expect_reject(
        "Boolean apex a rejected in single template",
        lambda: verify_single_template(5, True, 3, [0, -1, -4, 3, -2]),
        "non-int a",
    )
    expect_reject(
        "Boolean apex a rejected in paired template",
        lambda: verify_paired_template(
            18,
            False,
            23,
            32,
            [-1, -13, -2, -7, 8, -3, 1, -21, -23, -20, 7, -9, -5, 13, -6, 6, -8, 9],
        ),
        "non-int a",
    )

    cli_pos, cli_neg = run_cli_controls()
    total_pos = 5 + cli_pos
    total_neg = 10 + cli_neg
    print(f"ALL {total_pos} POSITIVE AND {total_neg} NEGATIVE CONTROLS PASSED!")


if __name__ == "__main__":
    main()
