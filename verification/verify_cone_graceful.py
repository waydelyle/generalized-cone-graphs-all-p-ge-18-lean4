#!/usr/bin/env python3
"""
Independent exact verifier for graceful labelings of generalized cone graphs
G(p, q) = C_p + Kbar_q (join of p-cycle and q isolated vertices).

Zero external dependencies (Python 3 standard library only).
Supports:
  1. Direct verification of an explicit vertex labeling (rim_labels, apex_labels).
  2. Symbolic lifting verification of a single-step template (all q >= 1).
  3. Symbolic lifting verification of a paired-step template (all odd q >= 1).
  4. CLI mode for verifying JSON or text certificate files and running --selftest.
"""

from collections import Counter
import json
import math
import sys


class VerificationError(ValueError):
    """Raised when a labeling or template fails an exact graceful check."""


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def _require_int(val: object, name: str) -> int:
    _require(isinstance(val, int) and not isinstance(val, bool), f"non-int {name}: {val!r}")
    return val


def _require_int_sequence(seq: object, name: str) -> list[int]:
    _require(isinstance(seq, (list, tuple)), f"non-sequence {name}: {type(seq).__name__}")
    out: list[int] = []
    for idx, val in enumerate(seq):
        out.append(_require_int(val, f"{name}[{idx}]"))
    return out


def _reject_json_constant(token: str) -> None:
    raise VerificationError(f"forbidden non-finite JSON constant: {token!r}")


def _parse_json_float(token: str) -> float:
    val = float(token)
    _require(math.isfinite(val), f"non-finite JSON float: {token!r}")
    return val


def _reject_duplicate_json_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for key, value in pairs:
        _require(key not in out, f"duplicate JSON key: {key!r}")
        out[key] = value
    return out


def load_json_strict(text: str) -> object:
    """Parse JSON strictly, rejecting NaN, Infinity, overflow floats, and duplicate keys."""
    try:
        return json.loads(
            text,
            parse_constant=_reject_json_constant,
            parse_float=_parse_json_float,
            object_pairs_hook=_reject_duplicate_json_keys,
        )
    except VerificationError:
        raise
    except (json.JSONDecodeError, ValueError, TypeError) as exc:
        raise VerificationError(f"invalid JSON: {exc}") from exc


def _parse_int_line(line: str, line_no: int) -> list[int]:
    parts = line.split()
    out: list[int] = []
    for idx, tok in enumerate(parts):
        try:
            val = int(tok, 10)
        except ValueError as exc:
            raise VerificationError(
                f"non-integer token at line {line_no}, field {idx}: {tok!r}"
            ) from exc
        out.append(val)
    return out


def verify_direct(p: int, q: int, rim_labels: list[int], apex_labels: list[int]) -> dict:
    """
    Directly check whether (rim_labels, apex_labels) is a valid graceful
    labeling of G(p, q) = C_p + Kbar_q.

    Vertices:
      - Rim vertices u_0, ..., u_{p-1} with cyclic edges {u_i, u_{(i+1) % p}}.
      - Apex vertices v_0, ..., v_{q-1} with no edges between them.
      - Spoke edges {u_i, v_j} for all 0 <= i < p and 0 <= j < q.
    Total edges: m = p * (q + 1).
    """
    p_int = _require_int(p, "p")
    q_int = _require_int(q, "q")
    _require(p_int >= 3, f"invalid rim size p={p_int} (must be int >= 3)")
    _require(q_int >= 1, f"invalid apex count q={q_int} (must be int >= 1)")

    rim_list = _require_int_sequence(rim_labels, "rim_labels")
    apex_list = _require_int_sequence(apex_labels, "apex_labels")
    _require(len(rim_list) == p_int, f"rim_labels length {len(rim_list)} != p={p_int}")
    _require(len(apex_list) == q_int, f"apex_labels length {len(apex_list)} != q={q_int}")

    m = p_int * (q_int + 1)
    all_labels = rim_list + apex_list

    for val in all_labels:
        _require(0 <= val <= m, f"out-of-range label {val} not in [0, {m}]")

    if len(set(all_labels)) != p_int + q_int:
        dups = [x for x, c in Counter(all_labels).items() if c > 1]
        raise VerificationError(f"duplicate vertex labels: {sorted(dups)}")

    # Build explicit unordered edge set on vertex indices 0..p+q-1
    edges: set[tuple[int, int]] = set()
    for i in range(p_int):
        u, v = i, (i + 1) % p_int
        e = (u, v) if u < v else (v, u)
        edges.add(e)
    for i in range(p_int):
        for j in range(q_int):
            edges.add((i, p_int + j))

    _require(len(edges) == m, f"edge count {len(edges)} != expected m={m}")

    diffs = [abs(all_labels[u] - all_labels[v]) for (u, v) in edges]
    diff_counts = Counter(diffs)

    bad_range = [d for d in diff_counts if not (1 <= d <= m)]
    _require(not bad_range, f"edge weights outside [1, {m}]: {sorted(bad_range)}")

    dups = sorted(d for d, c in diff_counts.items() if c > 1)
    missing = sorted(set(range(1, m + 1)) - set(diff_counts.keys()))
    if dups or missing:
        raise VerificationError(
            f"edge weights not bijective on [1, {m}]: missing={missing[:10]} (count={len(missing)}), "
            f"repeated={dups[:10]} (count={len(dups)})"
        )

    return {
        "ok": True,
        "p": p_int,
        "q": q_int,
        "m": m,
        "min_label": min(all_labels),
        "max_label": max(all_labels),
    }


def verify_single_template(
    p: int,
    a: int,
    b: int,
    tokens: list[int],
    direct_qs: tuple[int, ...] = (1, 2, 3, 4, 5, 19),
) -> dict:
    """
    Verify a single-step lifting certificate proving G(p, q) is graceful for ALL q >= 1.

    Convention (Lyle 2026 single-step lifting):
      - For any q >= 1, m = p * (q + 1).
      - Rim vertex i has label:
          tokens[i]         if tokens[i] >= 0 (low / constant band)
          m + 1 + tokens[i] if tokens[i] < 0  (high / moving band)
      - Apices: a, and k * p + b for 1 <= k <= q - 1.
      - Conditions verified:
          1. 0 <= a < p, 0 <= b < p.
          2. Low rim labels in [0, p - 1], high tokens in [-p, -1] (so at q=1 high labels in [p+1, 2p]).
             All low rim labels and apex a are strictly below all interior apices k*p + b (k >= 1),
             and all interior apices are strictly below all high rim labels.
          3. Base wheel q=1 is graceful (checked directly).
          4. Exact step identity from q -> q + 1:
             Let base = [x if x >= 0 else 2p + 1 + x].
             Let delta be the signed multiset:
               - for each mixed wheel edge (rim-rim or rim-apex0), subtract |x-y| and add |x-y| + p
               - for each rim vertex, add |(x + p if high else x) - (p + b)|
             Then delta must equal the exact multiset {2p+1, 2p+2, ..., 3p}.
          5. Direct checks at q in direct_qs.
    """
    p_int = _require_int(p, "p")
    a_int = _require_int(a, "a")
    b_int = _require_int(b, "b")
    tok_list = _require_int_sequence(tokens, "tokens")
    q_list = _require_int_sequence(direct_qs, "direct_qs")

    _require(p_int >= 3, f"invalid p={p_int}")
    _require(len(tok_list) == p_int, f"token length {len(tok_list)} != p={p_int}")
    _require(0 <= a_int < p_int and 0 <= b_int < p_int, f"apex params out of [0, p-1]: a={a_int}, b={b_int}")
    _require(all(-p_int <= tok < p_int for tok in tok_list), "token outside [-p, p-1]")
    _require(len(set(tok_list + [a_int])) == p_int + 1, "duplicate base tokens/apex")
    _require(len(q_list) > 0 and 1 in q_list, "direct_qs must include base case q=1")
    _require(all(q >= 1 for q in q_list), "direct_qs entries must be >= 1")

    # Direct checks for several q values including q=1 base case
    for q in q_list:
        m = p_int * (q + 1)
        rim = [tok if tok >= 0 else m + 1 + tok for tok in tok_list]
        apices = [a_int] + [k * p_int + b_int for k in range(1, q)]
        verify_direct(p_int, q, rim, apices)

    # Exact symbolic induction step q -> q+1
    # Check signs on mixed wheel edges at q=1: high > low always holds since low < p and high >= p+1.
    base = [tok if tok >= 0 else 2 * p_int + 1 + tok for tok in tok_list]
    is_high = [tok < 0 for tok in tok_list]

    delta = Counter()
    for i in range(p_int):
        x = base[i]
        hx = is_high[i]
        # Rim edge (i-1, i)
        y_rim = base[(i - 1) % p_int]
        hy_rim = is_high[(i - 1) % p_int]
        if hx != hy_rim:
            _require((x > y_rim) == hx, "sign inversion on mixed rim edge")
            d = abs(x - y_rim)
            delta[d] -= 1
            delta[d + p_int] += 1
        # Spoke to fixed apex a (which is in low band < p)
        if hx:
            _require(x > a_int, "sign inversion on high-apex0 spoke")
            d = x - a_int
            delta[d] -= 1
            delta[d + p_int] += 1
        # New spoke progression seed at q=2 (apex p + b)
        x_q2 = x + p_int if hx else x
        _require((x_q2 > p_int + b_int) == hx, "sign inversion on interior apex spoke")
        delta[abs(x_q2 - (p_int + b_int))] += 1

    # Remove zero counts before comparing
    cleaned = {d: c for d, c in delta.items() if c != 0}
    expected = {d: 1 for d in range(2 * p_int + 1, 3 * p_int + 1)}
    _require(cleaned == expected, f"single-step induction mismatch: got {cleaned}")

    return {"ok": True, "mode": "single_all_q", "p": p_int, "a": a_int, "b": b_int}


def verify_paired_template(
    p: int,
    a: int,
    b: int,
    c: int,
    tokens: list[int],
    direct_ts: tuple[int, ...] = (0, 1, 2, 3, 10),
) -> dict:
    """
    Verify a paired-step lifting certificate proving G(p, 2t+1) is graceful for ALL t >= 0
    (all odd q >= 1).

    Convention (Lyle 2026 paired-step lifting):
      - w = 2 * p, q = 2 * t + 1, m = w * (t + 1).
      - Rim vertex i has label:
          tokens[i]         if tokens[i] >= 0 (low / constant band)
          m + 1 + tokens[i] if tokens[i] < 0  (high / moving band; at t=0, base = w + 1 + tok)
      - Apices: a (= 0), and pairs (b + w * j, c + w * j) for 0 <= j < t.
      - Conditions verified:
          1. p >= 6, p % 4 == 2, a == 0, 0 < b < c < w.
          2. Low rim labels satisfy 0 < x < b (strictly between a=0 and first interior apex b).
          3. High base labels y = w + 1 + tok satisfy y <= w and w + y > c (so at t >= 1,
             y + w*t > c + w*(t-1) is strictly above all interior apices).
          4. On every mixed wheel edge at t=0, high > low.
          5. Wheel differences at t=0 partition [1, w] into F (fixed) and R (moving).
          6. Spoke differences to (b, c) at t=1 equal R union (F + w) as a multiset.
          7. Direct checks for t in direct_ts.
    """
    p_int = _require_int(p, "p")
    a_int = _require_int(a, "a")
    b_int = _require_int(b, "b")
    c_int = _require_int(c, "c")
    tok_list = _require_int_sequence(tokens, "tokens")
    t_list = _require_int_sequence(direct_ts, "direct_ts")

    _require(p_int >= 6 and p_int % 4 == 2, f"invalid paired p={p_int}")
    _require(len(tok_list) == p_int, f"token length {len(tok_list)} != p={p_int}")
    w = 2 * p_int
    _require(a_int == 0 and 0 < b_int < c_int < w, f"invalid paired apex params: a={a_int}, b={b_int}, c={c_int}, w={w}")
    _require(len(t_list) > 0 and 0 in t_list, "direct_ts must include base case t=0")
    _require(all(t >= 0 for t in t_list), "direct_ts entries must be >= 0")

    base = [tok if tok >= 0 else w + 1 + tok for tok in tok_list]
    is_high = [tok < 0 for tok in tok_list]
    _require(len(set(base)) == p_int and min(base) > 0 and max(base) == w, "invalid base rim labels")

    for x, h in zip(base, is_high):
        if not h:
            _require(0 < x < b_int, f"low label {x} not in (0, {b_int})")
        else:
            _require(1 <= x <= w and w + x > c_int, f"high base label {x} violates w + x > c={c_int}")

    fixed: list[int] = []
    moving: list[int] = []
    seeds: list[int] = []
    for i in range(p_int):
        x, hx = base[i], is_high[i]
        for y, hy in [(base[(i - 1) % p_int], is_high[(i - 1) % p_int]), (0, False)]:
            if hx == hy:
                fixed.append(abs(x - y))
            else:
                _require((x > y) == hx, "sign inversion on mixed paired wheel edge")
                moving.append(abs(x - y))
        x_t1 = x + w if hx else x
        for u in (b_int, c_int):
            _require((x_t1 > u) == hx, f"sign inversion on paired spoke x_t1={x_t1}, u={u}, hx={hx}")
            seeds.append(abs(x_t1 - u))

    _require(sorted(fixed + moving) == list(range(1, w + 1)), "wheel differences != [1, w]")
    _require(sorted(seeds) == sorted(moving + [f + w for f in fixed]), "paired spoke multiset mismatch")

    for t in t_list:
        q = 2 * t + 1
        rim = [x + w * t * int(h) for x, h in zip(base, is_high)]
        apices = [0]
        for j in range(t):
            apices.extend([b_int + w * j, c_int + w * j])
        verify_direct(p_int, q, rim, apices)

    return {
        "ok": True,
        "mode": "paired_all_odd_q",
        "p": p_int,
        "a": a_int,
        "b": b_int,
        "c": c_int,
        "fixed_count": len(fixed),
        "moving_count": len(moving),
    }


def verify_direct_json_records(data: object) -> list[dict]:
    """Validate parsed JSON record(s) and verify every direct witness."""
    if isinstance(data, dict):
        records = [data]
    elif isinstance(data, list):
        _require(len(data) > 0, "no records checked")
        records = data
    else:
        raise VerificationError(f"expected JSON object or list, got {type(data).__name__}")

    results: list[dict] = []
    for idx, rec in enumerate(records, 1):
        _require(isinstance(rec, dict), f"record #{idx} must be a JSON object")
        for key in ("p", "q", "rim", "apices"):
            _require(key in rec, f"record #{idx} missing required key {key!r}")
        res = verify_direct(rec["p"], rec["q"], rec["rim"], rec["apices"])
        if "m" in rec:
            claimed_m = _require_int(rec["m"], f"record #{idx} m")
            _require(
                claimed_m == res["m"],
                f"record #{idx} claimed m={claimed_m} != computed m={res['m']}",
            )
        results.append(res)
    return results


def _run_selftest() -> None:
    """Self-test positive and negative controls (safe under python3 -O)."""
    res = verify_direct(3, 1, [0, 1, 4], [6])
    _require(res.get("ok") is True and res.get("m") == 6, "selftest direct positive failed")

    res_s = verify_single_template(5, 2, 3, [0, -1, -4, 3, -2])
    _require(res_s.get("ok") is True, "selftest single positive failed")

    res_p = verify_paired_template(
        18,
        0,
        23,
        32,
        [-1, -13, -2, -7, 8, -3, 1, -21, -23, -20, 7, -9, -5, 13, -6, 6, -8, 9],
    )
    _require(res_p.get("ok") is True, "selftest paired positive failed")

    bad_json_cases = [
        ("NaN", '{"p": 3, "q": 1, "rim": [0, 1, NaN], "apices": [6]}'),
        ("Infinity", '{"p": 3, "q": 1, "rim": [0, 1, Infinity], "apices": [6]}'),
        ("-Infinity", '{"p": 3, "q": 1, "rim": [0, 1, -Infinity], "apices": [6]}'),
        ("1e999", '{"p": 3, "q": 1, "rim": [0, 1, 1e999], "apices": [6]}'),
        ("duplicate_key", '{"p": 3, "p": 3, "q": 1, "rim": [0, 1, 4], "apices": [6]}'),
        ("bool_q", '{"p": 3, "q": true, "rim": [0, 1, 4], "apices": [6]}'),
        ("bool_label", '{"p": 3, "q": 1, "rim": [false, 1, 4], "apices": [6]}'),
        ("float_label", '{"p": 3, "q": 1, "rim": [0.0, 1, 4], "apices": [6]}'),
        ("bad_m", '{"p": 3, "q": 1, "m": 7, "rim": [0, 1, 4], "apices": [6]}'),
        ("bad_witness", '{"p": 4, "q": 2, "rim": [0, 12, 9, 6], "apices": [1, 2]}'),
    ]
    for label, payload in bad_json_cases:
        try:
            verify_direct_json_records(load_json_strict(payload))
        except VerificationError:
            continue
        raise VerificationError(f"selftest failed to reject malformed JSON case: {label}")

    bad_api_cases = [
        ("bool_single_a", lambda: verify_single_template(5, True, 3, [0, -1, -4, 3, -2])),
        ("bool_paired_a", lambda: verify_paired_template(
            18, False, 23, 32,
            [-1, -13, -2, -7, 8, -3, 1, -21, -23, -20, 7, -9, -5, 13, -6, 6, -8, 9],
        )),
        ("empty_direct_qs", lambda: verify_single_template(5, 2, 3, [0, -1, -4, 3, -2], direct_qs=())),
        ("empty_direct_ts", lambda: verify_paired_template(
            18, 0, 23, 32,
            [-1, -13, -2, -7, 8, -3, 1, -21, -23, -20, 7, -9, -5, 13, -6, 6, -8, 9],
            direct_ts=(),
        )),
    ]
    for label, fn in bad_api_cases:
        try:
            fn()
        except VerificationError:
            continue
        raise VerificationError(f"selftest failed to reject malformed API case: {label}")


def _cli() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--selftest":
        _run_selftest()
        print("PASS selftest: positive controls and strict JSON/API negative controls verified")
        return 0

    if len(sys.argv) < 3:
        print(
            "Usage:\n"
            "  verify_cone_graceful.py --selftest\n"
            "  verify_cone_graceful.py direct <json_file>\n"
            "  verify_cone_graceful.py single <txt_file>\n"
            "  verify_cone_graceful.py paired <txt_file>",
            file=sys.stderr,
        )
        return 2

    mode, path = sys.argv[1], sys.argv[2]
    if mode == "direct":
        with open(path, "r", encoding="utf-8") as fh:
            data = load_json_strict(fh.read())
        results = verify_direct_json_records(data)
        for idx, res in enumerate(results, 1):
            print(f"PASS direct #{idx}: p={res['p']} q={res['q']} m={res['m']}")
        return 0
    if mode == "single":
        count = 0
        with open(path, "r", encoding="utf-8") as fh:
            for idx, line in enumerate(fh, 1):
                line = line.strip()
                if not line or line.startswith("#"):
                    continue
                vals = _parse_int_line(line, idx)
                _require(len(vals) >= 6, f"single line {idx} too short: {len(vals)} fields")
                res = verify_single_template(vals[0], vals[1], vals[2], vals[3:])
                count += 1
                print(f"PASS single line {idx}: p={res['p']} a={res['a']} b={res['b']}")
        _require(count > 0, "no records checked")
        return 0
    if mode == "paired":
        count = 0
        with open(path, "r", encoding="utf-8") as fh:
            for idx, line in enumerate(fh, 1):
                line = line.strip()
                if not line or line.startswith("#"):
                    continue
                vals = _parse_int_line(line, idx)
                _require(len(vals) >= 10, f"paired line {idx} too short: {len(vals)} fields")
                res = verify_paired_template(vals[0], vals[1], vals[2], vals[3], vals[4:])
                count += 1
                print(f"PASS paired line {idx}: p={res['p']} b={res['b']} c={res['c']}")
        _require(count > 0, "no records checked")
        return 0

    print(f"Unknown mode: {mode}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    try:
        sys.exit(_cli())
    except VerificationError as exc:
        print(f"REJECT: {exc}", file=sys.stderr)
        sys.exit(1)
