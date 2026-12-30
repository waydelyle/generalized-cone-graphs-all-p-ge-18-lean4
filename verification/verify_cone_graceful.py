#!/usr/bin/env python3
"""
Independent exact verifier for graceful labelings of generalized cone graphs
G(p, q) = C_p + Kbar_q (join of p-cycle and q isolated vertices).

Zero external dependencies (Python 3 standard library only).
Supports:
  1. Direct verification of an explicit vertex labeling (rim_labels, apex_labels).
  2. Symbolic lifting verification of a single-step template (all q >= 1).
  3. Symbolic lifting verification of a paired-step template (all odd q >= 1).
  4. CLI mode for verifying JSON or text certificate files and running controls.
"""

from collections import Counter
import json
import sys


class VerificationError(ValueError):
    """Raised when a labeling or template fails an exact graceful check."""


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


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
    _require(isinstance(p, int) and p >= 3, f"invalid rim size p={p} (must be int >= 3)")
    _require(isinstance(q, int) and q >= 1, f"invalid apex count q={q} (must be int >= 1)")
    _require(len(rim_labels) == p, f"rim_labels length {len(rim_labels)} != p={p}")
    _require(len(apex_labels) == q, f"apex_labels length {len(apex_labels)} != q={q}")

    m = p * (q + 1)
    all_labels = list(rim_labels) + list(apex_labels)

    for idx, val in enumerate(all_labels):
        _require(isinstance(val, int) and not isinstance(val, bool), f"non-int label at {idx}: {val!r}")
        _require(0 <= val <= m, f"out-of-range label {val} not in [0, {m}]")

    if len(set(all_labels)) != p + q:
        dups = [x for x, c in Counter(all_labels).items() if c > 1]
        raise VerificationError(f"duplicate vertex labels: {sorted(dups)}")

    # Build explicit unordered edge set on vertex indices 0..p+q-1
    edges: set[tuple[int, int]] = set()
    for i in range(p):
        u, v = i, (i + 1) % p
        e = (u, v) if u < v else (v, u)
        edges.add(e)
    for i in range(p):
        for j in range(q):
            edges.add((i, p + j))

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
        "p": p,
        "q": q,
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
             Note: strictly below p + b for low labels? In fact low < p <= p + b,
             and high = m + 1 + tok >= m + 1 - p = p*q + 1 > (q-1)*p + b because b < p.
             So all low rim labels and apex a are strictly below all interior apices k*p + b (k >= 1),
             and all interior apices are strictly below all high rim labels!
          3. Base wheel q=1 is graceful (checked directly).
          4. Exact step identity from q -> q + 1:
             Let base = [x if x >= 0 else 2p + 1 + x].
             Let delta be the signed multiset:
               - for each mixed wheel edge (rim-rim or rim-apex0), subtract |x-y| and add |x-y| + p
               - for each rim vertex, add |(x + p if high else x) - (p + b)|
             Then delta must equal the exact multiset {2p+1, 2p+2, ..., 3p}.
          5. Direct checks at q in direct_qs.
    """
    _require(isinstance(p, int) and p >= 3, f"invalid p={p}")
    _require(len(tokens) == p, f"token length {len(tokens)} != p={p}")
    _require(0 <= a < p and 0 <= b < p, f"apex params out of [0, p-1]: a={a}, b={b}")
    _require(all(-p <= tok < p for tok in tokens), "token outside [-p, p-1]")
    _require(len(set(tokens + [a])) == p + 1, "duplicate base tokens/apex")

    # Direct checks for several q values including q=1 base case
    for q in direct_qs:
        m = p * (q + 1)
        rim = [tok if tok >= 0 else m + 1 + tok for tok in tokens]
        apices = [a] + [k * p + b for k in range(1, q)]
        verify_direct(p, q, rim, apices)

    # Exact symbolic induction step q -> q+1
    # Check signs on mixed wheel edges at q=1: high > low always holds since low < p and high >= p+1.
    base = [tok if tok >= 0 else 2 * p + 1 + tok for tok in tokens]
    is_high = [tok < 0 for tok in tokens]

    delta = Counter()
    for i in range(p):
        x = base[i]
        hx = is_high[i]
        # Rim edge (i-1, i)
        y_rim = base[(i - 1) % p]
        hy_rim = is_high[(i - 1) % p]
        if hx != hy_rim:
            _require((x > y_rim) == hx, "sign inversion on mixed rim edge")
            d = abs(x - y_rim)
            delta[d] -= 1
            delta[d + p] += 1
        # Spoke to fixed apex a (which is in low band < p)
        if hx:
            _require(x > a, "sign inversion on high-apex0 spoke")
            d = x - a
            delta[d] -= 1
            delta[d + p] += 1
        # New spoke progression seed at q=2 (apex p + b)
        x_q2 = x + p if hx else x
        _require((x_q2 > p + b) == hx, "sign inversion on interior apex spoke")
        delta[abs(x_q2 - (p + b))] += 1

    # Remove zero counts before comparing
    cleaned = {d: c for d, c in delta.items() if c != 0}
    expected = {d: 1 for d in range(2 * p + 1, 3 * p + 1)}
    _require(cleaned == expected, f"single-step induction mismatch: got {cleaned}")

    return {"ok": True, "mode": "single_all_q", "p": p, "a": a, "b": b}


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
    _require(isinstance(p, int) and p >= 6 and p % 4 == 2, f"invalid paired p={p}")
    _require(len(tokens) == p, f"token length {len(tokens)} != p={p}")
    w = 2 * p
    _require(a == 0 and 0 < b < c < w, f"invalid paired apex params: a={a}, b={b}, c={c}, w={w}")

    base = [tok if tok >= 0 else w + 1 + tok for tok in tokens]
    is_high = [tok < 0 for tok in tokens]
    _require(len(set(base)) == p and min(base) > 0 and max(base) == w, "invalid base rim labels")

    for x, h in zip(base, is_high):
        if not h:
            _require(0 < x < b, f"low label {x} not in (0, {b})")
        else:
            _require(1 <= x <= w and w + x > c, f"high base label {x} violates w + x > c={c}")

    fixed: list[int] = []
    moving: list[int] = []
    seeds: list[int] = []
    for i in range(p):
        x, hx = base[i], is_high[i]
        for y, hy in [(base[(i - 1) % p], is_high[(i - 1) % p]), (0, False)]:
            if hx == hy:
                fixed.append(abs(x - y))
            else:
                _require((x > y) == hx, "sign inversion on mixed paired wheel edge")
                moving.append(abs(x - y))
        x_t1 = x + w if hx else x
        for u in (b, c):
            _require((x_t1 > u) == hx, f"sign inversion on paired spoke x_t1={x_t1}, u={u}, hx={hx}")
            seeds.append(abs(x_t1 - u))

    _require(sorted(fixed + moving) == list(range(1, w + 1)), "wheel differences != [1, w]")
    _require(sorted(seeds) == sorted(moving + [f + w for f in fixed]), "paired spoke multiset mismatch")

    for t in direct_ts:
        q = 2 * t + 1
        m = w * (t + 1)
        rim = [x + w * t * int(h) for x, h in zip(base, is_high)]
        apices = [0]
        for j in range(t):
            apices.extend([b + w * j, c + w * j])
        verify_direct(p, q, rim, apices)

    return {
        "ok": True,
        "mode": "paired_all_odd_q",
        "p": p,
        "a": a,
        "b": b,
        "c": c,
        "fixed_count": len(fixed),
        "moving_count": len(moving),
    }


def _cli() -> int:
    if len(sys.argv) < 3:
        print(
            "Usage:\n"
            "  verify_cone_graceful.py direct <json_file>\n"
            "  verify_cone_graceful.py single <txt_file>\n"
            "  verify_cone_graceful.py paired <txt_file>",
            file=sys.stderr,
        )
        return 2

    mode, path = sys.argv[1], sys.argv[2]
    if mode == "direct":
        data = json.load(open(path, "r", encoding="utf-8"))
        if isinstance(data, dict):
            data = [data]
        for idx, rec in enumerate(data, 1):
            res = verify_direct(rec["p"], rec["q"], rec["rim"], rec["apices"])
            print(f"PASS direct #{idx}: p={res['p']} q={res['q']} m={res['m']}")
        return 0
    if mode == "single":
        count = 0
        for idx, line in enumerate(open(path, "r", encoding="utf-8"), 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            vals = list(map(int, line.split()))
            res = verify_single_template(vals[0], vals[1], vals[2], vals[3:])
            count += 1
            print(f"PASS single line {idx}: p={res['p']} a={res['a']} b={res['b']}")
        _require(count > 0, "no records checked")
        return 0
    if mode == "paired":
        count = 0
        for idx, line in enumerate(open(path, "r", encoding="utf-8"), 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            vals = list(map(int, line.split()))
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
