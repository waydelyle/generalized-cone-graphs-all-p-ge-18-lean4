#!/usr/bin/env python3
"""
Hardened, self-contained reproduction suite for:
  "Complete Classification of Graceful Generalized Cone Graphs for All Rim Sizes at Least 18"
  (Wayde Lyle, 2026).

Zero external dependencies (Python 3 standard library only). Single-threaded.

Checks performed:
  1. SHA-256 integrity verification of verification/verify_cone_graceful.py
     against its pinned digest.
  2. Exact byte-level and structural cross-check between the canonical data
     embedded in this script and CONE_GRACEFUL_PAPER.md (Table 3, Table 4,
     Appendix A, Appendix B.1, Appendix B.2).
  3. Hardened symbolic interval-cancellation proof on all 13 affine families
     enforcing all 4 soundness invariants:
       - Fix 1: Explicit structural and arithmetic preconditions (D, r mod 4,
                r mod 2, p >= 3 / p >= 6, a, b, c bounds, width == (D, r)).
       - Fix 2: Explicit two-endpoint sign checks on both z(0) and z(n-1).
       - Fix 3: Unified shared Family/Block AST for symbolic proof and concrete
                template/rim_token/generate evaluation.
       - Fix 4: Edge-by-edge mixed-edge sign verification (hmixed_sign) across
                internal alternating edges, inter-block joins, and cyclic close,
                plus explicit verification of (16, 10) band overlap and negative
                adversarial control tests proving bad families are rejected.
  4. Frozen-verifier checks of:
       - All 30 finite lifting certificates (24 single-step + 6 paired-step),
       - All 8 small positive exceptional direct witnesses (p in {6, 10, 14}),
       - Symbolic templates for ALL admissible p in [3..300] and [1000..1032],
         including O(1) rim_token consistency checks,
       - Direct verify_direct spot checks across all 13 families, all 30 finite
         certificates, and large p in [1000..1032].
  5. Unicode dash hygiene scan across paper/ and verification/ (zero U+2014 / U+2013).
"""

from collections import Counter
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import sys
import time

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
VERIFIER_DIR = HERE
VERIFIER_PY = VERIFIER_DIR / "verify_cone_graceful.py"
PAPER_MD = ROOT / "paper" / "CONE_GRACEFUL_PAPER.md"

EXPECTED_VERIFIER_SHA256 = (
    "a3f0c423173654e50879a2b46c778fadf16293adaec6d222c754b6a95032dcd4"
)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _require_int(val: object, name: str) -> int:
    _require(isinstance(val, int) and not isinstance(val, bool), f"non-int {name}: {val!r}")
    return val


# ---------------------------------------------------------------------------
# 1. Unified AST (Fix 3: shared by symbolic checker and concrete evaluator)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Aff:
    """Affine function s*n + c on integers n >= 1."""
    s: int
    c: int

    def __add__(self, o: "Aff") -> "Aff":
        return Aff(self.s + o.s, self.c + o.c)

    def __sub__(self, o: "Aff") -> "Aff":
        return Aff(self.s - o.s, self.c - o.c)

    def __neg__(self) -> "Aff":
        return Aff(-self.s, -self.c)

    def eval(self, n: int) -> int:
        return self.s * n + self.c

    def nonneg_all_n1(self) -> bool:
        """Exact iff s*n + c >= 0 for all integers n >= 1."""
        return self.s >= 0 and (self.s + self.c) >= 0

    def pos_all_n1(self) -> bool:
        """Exact iff s*n + c >= 1 for all integers n >= 1."""
        return self.s >= 0 and (self.s + self.c) >= 1


A0 = Aff(0, 0)
A1 = Aff(0, 1)


@dataclass(frozen=True)
class SingletonBlock:
    s: int
    h: int

    def width(self) -> Aff:
        return Aff(0, 1)

    def length(self, n: int) -> int:
        return 1

    def emit(self, n: int, offset: int) -> int:
        _require_int(n, "n")
        _require_int(offset, "offset")
        _require(n >= 1, f"SingletonBlock n must be >= 1, got {n}")
        _require(offset == 0, f"SingletonBlock offset must be 0, got {offset}")
        return self.s * n + self.h

    def format_token(self) -> str:
        return f"{self.s},{self.h}"


@dataclass(frozen=True)
class AltPathBlock:
    s: int
    h: int
    d: int
    u: int
    v: int
    e: int

    def width(self) -> Aff:
        return Aff(2, 0)

    def length(self, n: int) -> int:
        return 2 * n

    def emit(self, n: int, offset: int) -> int:
        _require_int(n, "n")
        _require_int(offset, "offset")
        _require(n >= 1, f"AltPathBlock n must be >= 1, got {n}")
        _require(0 <= offset < 2 * n, f"AltPathBlock offset {offset} out of [0, {2 * n - 1}]")
        j, side = divmod(offset, 2)
        if side == 0:
            return self.s * n + self.h + self.d * j
        return self.u * n + self.v + self.e * j

    def format_token(self) -> str:
        return f"{self.s},{self.h},{self.d},{self.u},{self.v},{self.e}"


Block = SingletonBlock | AltPathBlock


@dataclass(frozen=True)
class Family:
    D: int
    res: int
    r: int
    a: int
    b0: int
    blocks: tuple[Block, ...]

    @property
    def paired(self) -> bool:
        return self.D == 16

    def size(self, n: int) -> int:
        return self.D * n + self.r

    def p_aff(self) -> Aff:
        return Aff(self.D, self.r)

    def w_aff(self) -> Aff:
        return Aff(2 * self.D, 2 * self.r)

    def a_aff(self) -> Aff:
        return Aff(0, self.a)

    def b_aff(self) -> Aff:
        return Aff(18 if self.paired else 4, self.b0)

    def c_aff(self) -> Aff:
        _require(
            self.paired and self.r % 2 == 0,
            f"c_aff requires paired family with even r, got D={self.D}, r={self.r}",
        )
        return self.b_aff() + Aff(self.D // 2, self.r // 2)

    def total_width(self) -> Aff:
        acc = A0
        for blk in self.blocks:
            acc = acc + blk.width()
        return acc

    @staticmethod
    def encode_verifier_token(signed_val: int, p: int) -> int:
        return signed_val if signed_val >= 0 else -signed_val - 2 * p - 1

    def rim_token(self, n: int, idx: int) -> int:
        p = self.size(n)
        if type(idx) is not int or not (0 <= idx < p):
            raise IndexError(idx)
        pos = 0
        for blk in self.blocks:
            blen = blk.length(n)
            if idx < pos + blen:
                return self.encode_verifier_token(blk.emit(n, idx - pos), p)
            pos += blen
        raise ValueError("Block length sum mismatch")

    def template(self, n: int):
        _require_int(n, "n")
        _require(n >= 1, f"template parameter n must be >= 1, got {n}")
        p = self.size(n)
        toks = [
            self.encode_verifier_token(blk.emit(n, off), p)
            for blk in self.blocks
            for off in range(blk.length(n))
        ]
        _require(len(toks) == p, f"token length {len(toks)} != p={p}")
        b = self.b_aff().eval(n)
        if self.paired:
            return (p, self.a, b, self.c_aff().eval(n), toks)
        return (p, self.a, b, toks)


def _mk_blocks(raw: tuple[tuple[int, ...], ...]) -> tuple[Block, ...]:
    out: list[Block] = []
    for t in raw:
        if len(t) == 2:
            out.append(SingletonBlock(*t))
        elif len(t) == 6:
            out.append(AltPathBlock(*t))
        else:
            raise ValueError(f"Bad block tuple length: {t}")
    return tuple(out)


# ---------------------------------------------------------------------------
# 2. Canonical Embedded Data (13 Families, Paired F, 30 SMALL, 8 Exceptional)
# ---------------------------------------------------------------------------

# Exact line-wrap counts matching Appendix A of CONE_GRACEFUL_PAPER.md
RAW_FAMILIES_SPEC = [
    (12, 0, 24, 0, 9, (
        (0, 1), (-20, -42), (6, 13), (-22, -43, 1, -22, -46, -1), (-21, -43), (-23, -46),
        (-19, -39), (-23, -48, -1, -21, -42, 1), (-24, -48),
        (-22, -44), (-18, -38), (6, 10, -1, -18, -39, -1), (5, 10), (-23, -47), (-17, -35),
        (7, 15), (-17, -34, 1, 7, 16, 1),
        (-20, -39, 1, 4, 10, 1), (-17, -36), (7, 14), (-17, -37, -1, 7, 13, -1), (-14, -30),
        (6, 11), (-22, -45), (2, 5), (-12, -26), (4, 8), (-12, -25),
        (0, 2), (-16, -33),
    ), (9, 8, 11, 2)),
    (12, 1, 37, 1, 14, (
        (0, 0), (-20, -64), (-22, -68), (-18, -57), (2, 9), (-12, -38), (4, 14), (-12, -39),
        (4, 13), (-12, -40), (2, 7), (-16, -53, -1, 8, 24, -1),
        (-17, -53), (7, 23), (-23, -73), (7, 22), (-17, -54), (-23, -72), (-19, -62), (5, 18),
        (-19, -59), (-21, -66), (-23, -71), (5, 16),
        (-19, -63, -1, 5, 15, -1), (-20, -63), (6, 21, 1, -18, -54, 1), (7, 21), (-19, -61),
        (-23, -70, 1, -21, -67, -1), (-22, -70), (-22, -67),
        (-22, -69), (6, 20), (-18, -55), (4, 15), (-14, -46), (6, 18, -1, -18, -59, -1), (7, 24),
        (-19, -60), (5, 17), (-23, -74),
        (-21, -65, 1, -23, -75, -1),
    ), (12, 12, 8, 10, 1)),
    (12, 3, 27, 0, 10, (
        (2, 5), (-12, -29), (4, 10, 1, -20, -45, 1), (5, 10), (-19, -45), (5, 11), (-21, -48),
        (5, 12), (-23, -54, -1, -21, -46, 1), (-24, -54),
        (-22, -50), (-22, -51, -1, -22, -49, 1), (-23, -51), (-21, -49), (-23, -52), (-19, -44),
        (-23, -53), (-17, -39), (7, 16), (-19, -43),
        (7, 17), (-21, -47), (7, 15, -1, -17, -40, -1), (6, 15), (-14, -33),
        (6, 13, -1, -18, -43, -1), (5, 13), (-17, -38, 1, 7, 18, 1), (-16, -38),
        (2, 7), (-12, -28), (2, 6), (-20, -46),
    ), (10, 10, 9, 4)),
    (12, 4, 28, 1, 11, (
        (0, 0), (-24, -56), (-20, -51, -1, -24, -55, 1), (5, 12), (-19, -46), (5, 13),
        (-17, -44, -1, 7, 17, -1), (-22, -54), (6, 17), (-22, -52),
        (-22, -55, -1, -22, -51, 1), (-23, -55), (-17, -42), (-21, -51), (-17, -43),
        (5, 11, -1, -19, -47, -1), (-16, -40),
        (8, 18, -1, -16, -41, -1), (7, 18), (-17, -41), (5, 14, 1, -19, -45, 1), (-22, -53),
        (6, 15), (-14, -36), (6, 16), (-20, -48), (2, 5),
        (-12, -31), (2, 6), (-12, -30), (4, 11), (-12, -29), (0, 3), (-20, -49),
    ), (10, 7, 10, 7)),
    (12, 5, 29, 0, 11, (
        (0, 2), (-16, -41, -1, 8, 18, -1), (-21, -52), (-23, -54, 1, -21, -53, -1),
        (-24, -58, 1, -20, -51, -1), (7, 18),
        (-19, -46, 1, 5, 15, 1), (-14, -36), (2, 7), (-12, -31), (2, 8), (-12, -30), (4, 11),
        (-12, -32), (4, 12, 1, -20, -48, 1), (5, 12), (-23, -58),
        (5, 14), (-17, -41), (-23, -56), (-23, -55), (-19, -47), (-23, -57), (-19, -48), (5, 13),
        (-21, -51), (7, 17, -1, -17, -42, -1), (6, 17),
        (-18, -42), (6, 16), (-22, -53), (-20, -50), (-22, -54), (2, 5), (-18, -45),
    ), (6, 11, 11, 7)),
    (12, 7, 31, 0, 12, (
        (0, 2), (-12, -33), (0, 3), (-12, -32), (4, 12), (-12, -35), (2, 8), (-12, -34),
        (4, 13, 1, -20, -51, 1), (-23, -60), (-19, -51), (5, 13),
        (-23, -62), (-23, -63, -1, -21, -54, 1), (-22, -59), (2, 6), (-22, -58), (6, 15),
        (-14, -39), (6, 17), (-22, -57), (-20, -54), (2, 7),
        (-18, -46), (6, 18, 1, -18, -45, 1), (7, 18), (-23, -59, 1, -21, -57, -1), (8, 19),
        (-16, -44), (8, 18, -1, -16, -45, -1), (-21, -55),
        (-17, -45), (-23, -61), (-21, -56), (5, 14), (-19, -50), (5, 15, 1, -19, -49, 1),
    ), (12, 11, 8, 6)),
    (12, 8, 32, 0, 12, (
        (0, 2), (-12, -33), (4, 12), (-12, -34), (4, 11), (-12, -35), (2, 7),
        (-18, -48, 1, 6, 18, 1), (-17, -48), (7, 18), (-17, -47), (-23, -63), (5, 13),
        (-21, -58), (-21, -57), (-23, -62), (-19, -52), (-21, -56, 1, -23, -64, -1), (-20, -56),
        (8, 20, -1, -16, -46, -1), (7, 20), (-17, -46),
        (7, 19), (-19, -51), (5, 14), (-19, -50, 1, 5, 15, 1), (-20, -53),
        (4, 13, 1, -20, -52, 1), (-23, -61, 1, -21, -59, -1), (-22, -61),
        (-24, -64), (-20, -55), (2, 6), (-22, -60), (6, 17), (-22, -59), (6, 15), (-14, -40),
    ), (13, 9, 8, 8)),
    (12, 9, 21, 1, 8, (
        (0, 0), (-24, -42), (-20, -38, -1, -24, -41, 1), (5, 10), (-19, -33, 1, 5, 11, 1),
        (-14, -26), (4, 7), (-12, -22), (2, 5), (-20, -36),
        (4, 10, 1, -20, -35, 1), (-23, -41), (-19, -34), (7, 14), (-17, -30, 1, 7, 15, 1),
        (-16, -28), (2, 4), (-22, -40, -1, -22, -38, 1),
        (-23, -40), (-21, -38), (7, 12), (-19, -35), (7, 13), (-17, -31),
        (7, 11, -1, -17, -32, -1), (-22, -39), (-16, -29),
    ), (10, 8, 9)),
    (12, 11, 23, 1, 9, (
        (0, 0), (-24, -46, 1, -20, -42, -1), (7, 15), (-23, -45), (-19, -37, 1, 5, 12, 1),
        (-14, -29), (4, 8), (-12, -24), (2, 6), (-12, -25), (4, 10),
        (-18, -37), (-22, -42), (-22, -44), (-22, -41, 1, -22, -45, -1), (-19, -38), (7, 13),
        (-19, -39), (5, 10, -1, -19, -40, -1), (2, 5),
        (-18, -34, 1, 6, 13, 1), (-17, -34), (7, 14), (-23, -46), (5, 11),
        (-17, -33, 1, 7, 16, 1), (-16, -32), (-22, -43), (-20, -40),
    ), (11, 9, 9)),
    (16, 2, 34, 0, 39, (
        (0, 1), (-10, -24, -1, -12, -24, 1), (-25, -52), (7, 16, 1, -25, -51, 1), (8, 16),
        (-30, -66, -1, -22, -46, 1), (-31, -66),
        (3, 7, 1, -27, -56, 1), (8, 17), (-22, -47), (4, 8), (-16, -33), (-14, -31), (4, 9),
        (-20, -44), (-26, -56), (8, 19), (4, 7), (-32, -68), (2, 4),
        (-32, -67), (2, 5), (-32, -66, 1, 2, 6, 1), (-21, -46), (-15, -33, -1, -21, -44, 1),
        (-16, -34), (6, 14), (-30, -65),
        (6, 15, 1, -26, -55, 1), (-27, -57), (-25, -54), (3, 6), (-25, -55), (-21, -45),
        (-11, -24), (-25, -53), (7, 15), (-27, -58), (-15, -32),
        (-27, -59, -1, -15, -31, 1), (-28, -60), (-20, -42),
    ), (7, 13, 8, 11, 3)),
    (16, 6, 38, 0, 43, (
        (2, 3), (-32, -76), (2, 5), (-32, -75), (2, 6, 1, -32, -74, 1), (3, 6),
        (-21, -49, 1, -15, -38, -1), (-24, -59), (8, 17, -1, -24, -60, -1),
        (-11, -28), (-25, -60), (-11, -27), (-21, -50), (-25, -62, -1, 7, 16, -1), (-26, -62),
        (6, 15), (-28, -68), (8, 19), (4, 9), (-20, -48),
        (4, 8, -1, -26, -63, -1), (3, 8), (-27, -63), (7, 17), (-31, -74), (3, 7), (-21, -51),
        (-27, -65), (-27, -64), (-27, -66), (-15, -37),
        (-11, -26, 1, -11, -29, -1), (2, 4), (-12, -30), (-22, -52), (-14, -34), (-22, -54),
        (6, 13), (-24, -58), (6, 16), (-30, -72),
        (-22, -51, 1, -30, -74, -1), (-25, -61), (-15, -36), (-27, -67, -1, -15, -35, 1),
        (-16, -38),
    ), (9, 11, 11, 10, 5)),
    (16, 10, 26, 0, 30, (
        (0, 1), (-30, -49), (-16, -27), (-22, -35), (12, 20), (-30, -50, -1, -22, -34, 1),
        (-15, -24, 1, -27, -45, -1), (-14, -24), (-16, -26),
        (-14, -23), (8, 13), (-28, -46), (-20, -32), (-32, -51), (2, 4, 1, -32, -50, 1), (3, 4),
        (-25, -41), (7, 12), (-27, -43),
        (-25, -42, -1, 7, 11, -1), (-26, -42), (4, 6), (-20, -34, -1, -16, -25, 1), (-11, -18),
        (-15, -25), (-21, -34), (-31, -50), (3, 5),
        (-27, -44), (3, 6, 1, -27, -42, 1), (8, 15), (-32, -52), (8, 12, -1, -24, -41, -1),
        (-11, -19, -1, -11, -17, 1),
    ), (9, 10, 9, 6)),
    (16, 14, 30, 0, 34, (
        (2, 2), (-12, -22), (2, 3), (6, 12), (-24, -46), (6, 13, 1, -26, -49, 1), (-27, -50),
        (-25, -49), (7, 13), (-31, -58), (7, 14), (-27, -51),
        (-15, -28), (-27, -52), (-15, -27, 1, -27, -53, -1), (-14, -27), (4, 6, -1, -26, -50, -1),
        (3, 6), (-21, -41), (-31, -57),
        (-21, -42, -1, -31, -56, 1), (8, 15, -1, -24, -47, -1), (7, 15), (-25, -47), (-15, -29),
        (-21, -40), (-15, -30),
        (-21, -39, 1, -15, -31, -1), (-20, -38), (4, 7), (-32, -60), (2, 4), (-32, -59),
        (2, 5, 1, -32, -58, 1), (3, 5), (-25, -48),
        (-11, -22, -1, -11, -21, 1), (-20, -39),
    ), (12, 8, 7, 9, 2)),
]

FAMILIES: dict[tuple[int, int], Family] = {
    (D, res): Family(D, res, r, a, b0, _mk_blocks(raw))
    for D, res, r, a, b0, raw, _ in RAW_FAMILIES_SPEC
}
FAMILY_LINE_SPLITS: dict[tuple[int, int], tuple[int, ...]] = {
    (D, res): splits for D, res, _, _, _, _, splits in RAW_FAMILIES_SPEC
}

PAIRED_F_EXPECTED: dict[int, list[tuple[Aff, Aff]]] = {
    34: [
        (Aff(0, 1), Aff(10, 19)),
        (Aff(10, 21), Aff(10, 21)),
        (Aff(12, 26), Aff(14, 29)),
    ],
    38: [
        (Aff(0, 1), Aff(10, 23)),
        (Aff(10, 25), Aff(10, 25)),
        (Aff(12, 29), Aff(12, 29)),
        (Aff(12, 31), Aff(14, 33)),
    ],
    26: [
        (Aff(0, 1), Aff(6, 9)),
        (Aff(6, 11), Aff(10, 14)),
        (Aff(10, 16), Aff(10, 16)),
        (Aff(12, 19), Aff(14, 22)),
    ],
    30: [
        (Aff(0, 1), Aff(10, 18)),
        (Aff(12, 23), Aff(14, 26)),
    ],
}

SMALL: dict[int, tuple] = {
    3: (1, 1, (0, -3, -1)),
    4: (0, 2, (-1, 1, -4, 2)),
    5: (1, 2, (0, -3, 3, -4, -1)),
    7: (2, 4, (0, -2, -3, 5, -4, 6, -1)),
    8: (6, 2, (0, -1, 1, -4, -2, 2, 3, -3)),
    9: (1, 4, (0, -3, 4, -4, -9, 3, -8, 5, -1)),
    11: (2, 4, (0, -2, -5, 7, -6, 3, -3, -9, 6, -8, -1)),
    12: (1, 4, (0, -3, 9, -9, 7, -8, 6, -7, -4, -6, 5, -1)),
    13: (1, 4, (0, -4, -2, 5, -7, 6, -8, -5, 10, -10, 7, -9, -1)),
    15: (2, 4, (0, -1, 1, -5, -12, -2, 13, -10, 7, -3, 5, -14, 11, -7, -11)),
    16: (2, 4, (0, -2, 6, -3, -11, 3, -8, -5, 14, -4, -14, 13, -13, 7, -10, -1)),
    17: (1, 4, (0, -1, 7, -8, 3, -11, -3, -15, 4, -16, 12, -9, -4, 14, -12, -2, -6)),
    18: (0, 23, 32, (-1, -13, -2, -7, 8, -3, 1, -21, -23, -20, 7, -9, -5, 13, -6, 6, -8, 9)),
    19: (2, 4, (0, -1, 1, -3, -15, -6, -11, 9, -14, 5, -9, 6, -4, -19, 12, -16, -10, 15, -7)),
    20: (2, 4, (0, -2, 16, -5, -20, 11, -12, 3, -10, 14, -14, 6, -3, -8, -15, 18, -17, -6, 5, -1)),
    21: (1, 4, (0, -3, 3, -7, 18, -16, -21, 9, -10, 5, -15, 12, -6, -12, 11, -13, 16, -20, -8, 4, -1)),
    22: (0, 26, 37, (-1, 16, -2, 2, -10, 3, -6, -23, -22, -15, -20, 11, -24, 6, -8, 18, -3, -16, -25, 12, -7, 4)),
    23: (2, 4, (0, -1, 1, -3, 15, -11, -19, 16, -15, 21, -20, 17, -12, 11, -13, 6, -5, 5, -7, 9, -18, -23, -6)),
    24: (2, 4, (0, -2, -19, 6, -16, 3, -6, -12, -3, -18, -5, -24, -4, -15, 20, -21, 18, -9, -14, 14, -10, 5, -8, -1)),
    25: (1, 4, (0, -3, 3, -16, 11, -20, -6, -19, -14, -8, 20, -24, -9, 5, -17, 22, -11, 12, -12, 17, -25, 9, -7, 4, -1)),
    26: (0, 29, 42, (-1, 4, -9, -32, -26, 3, -21, -28, -42, -27, 10, -12, -17, 2, -2, 1, -7, 18, -16, -33, -11, 9, -6, -18, -10, 13)),
    27: (2, 4, (0, -1, -19, -13, 17, -14, 24, -24, 18, -23, -3, -22, 6, -6, 7, -16, -5, -15, 14, -8, 1, -18, -9, -12, -4, -25, -2)),
    28: (2, 4, (0, -1, 1, -7, -13, 18, -16, 7, -23, -5, 9, -10, -25, 22, -27, -3, -24, 19, -9, -18, -14, 24, -20, -8, 5, -19, 13, -4)),
    29: (1, 4, (0, -3, -21, 12, -11, -18, 14, -13, 4, -4, -29, 21, -19, 9, -20, -6, -23, 24, -25, 6, -12, 23, -15, -9, -24, -8, -10, 5, -1)),
    30: (0, 35, 50, (-1, 5, -5, 12, -7, 19, -11, -21, 7, -13, -35, 9, -32, 15, -8, 21, -24, -18, -31, -34, -38, -14, -25, -27, -2, 1, -15, 18, -4, 8)),
    31: (2, 4, (0, -1, -27, 18, -31, -7, 6, -6, 10, -17, 29, -28, 25, -13, 21, -5, 5, -19, 1, -4, -26, 17, -15, -20, 15, -16, -9, -21, -12, -23, -2)),
    32: (2, 4, (0, -1, 1, -17, -5, -13, 22, -11, -29, 29, -23, 13, -19, 5, -12, -18, -9, -4, -32, -7, 21, -21, 6, -10, -20, -3, -27, 23, -28, -2, -24, -8)),
    34: (0, 37, 54, (-1, 1, -10, -39, -16, -43, -25, -19, 13, -35, -21, 9, -17, 16, -29, -37, -15, 7, -5, 2, 12, -24, 17, -14, 4, -23, 11, -9, -28, -13, -44, 5, -3, 3)),
    37: (1, 4, (0, -3, -29, -4, -18, 18, -33, -6, 5, -8, -28, -13, -26, 30, -34, 34, -31, 22, -19, 9, -16, -25, 6, -17, -14, 29, -9, 7, -5, -7, 17, -20, 19, -21, 31, -32, -1)),
    38: (0, 42, 61, (-1, 4, -7, 1, -2, 2, -10, 11, -9, -15, 13, -22, -25, 7, -19, -47, -37, -53, -27, -60, -40, -48, -14, 19, -31, 15, -39, -30, -16, 18, -23, -45, -24, 12, -17, 25, -13, 5)),
}

SMALL_EXCEPTIONAL: list[tuple[int, int, tuple[int, ...], tuple[int, ...]]] = [
    (6, 1, (12, 1, 10, 6, 8, 5), (0,)),
    (6, 3, (0, 14, 2, 7, 5, 20), (13, 23, 24)),
    (10, 1, (20, 1, 18, 2, 15, 3, 10, 6, 14, 9), (0,)),
    (10, 3, (0, 40, 25, 3, 33, 13, 6, 29, 10, 21), (37, 38, 39)),
    (10, 5, (0, 27, 1, 57, 14, 13, 2, 16, 3, 15), (32, 23, 51, 55, 60)),
    (14, 1, (28, 1, 26, 2, 23, 3, 22, 6, 17, 5, 14, 18, 8, 15), (0,)),
    (14, 3, (0, 56, 6, 1, 28, 5, 2, 30, 34, 3, 33, 11, 22, 55), (40, 47, 54)),
    (14, 5, (0, 84, 33, 17, 82, 34, 47, 54, 64, 68, 69, 32, 49, 83), (14, 11, 8, 5, 2)),
]


# ---------------------------------------------------------------------------
# 3. Unified Evaluator Using Shared Family/Block AST + SMALL
# ---------------------------------------------------------------------------

def select_family(p: int) -> tuple[Family, int]:
    if type(p) is not int or p < 3 or p in (6, 10, 14):
        raise ValueError(f"Unsupported rim size p={p}")
    D = 16 if p % 4 == 2 else 12
    fam = FAMILIES[(D, p % D)]
    _require((p - fam.r) % D == 0, f"residue mismatch: p={p}, r={fam.r}, D={D}")
    return fam, (p - fam.r) // D


def build_template(p: int):
    fam, n = select_family(p)
    if n < 1:
        rec = SMALL[p]
        if fam.paired:
            a, b, c, toks = rec
            return (p, a, b, c, list(toks))
        a, b, toks = rec
        return (p, a, b, list(toks))
    return fam.template(n)


def build_rim_token(p: int, idx: int) -> int:
    fam, n = select_family(p)
    if type(idx) is not int or not (0 <= idx < p):
        raise IndexError(idx)
    if n < 1:
        return SMALL[p][-1][idx]
    return fam.rim_token(n, idx)


def build_labeling(p: int, q: int) -> tuple[list[int], list[int]]:
    if type(q) is not int or q < 1:
        raise ValueError(f"Invalid apex count q={q}")
    tpl = build_template(p)
    m = p * (q + 1)
    if p % 4 == 2:
        if q % 2 == 0:
            raise ValueError("Even q is impossible for p = 2 (mod 4)")
        _, a, b, c, toks = tpl
        apices = [a] + [u + 2 * p * j for j in range(q // 2) for u in (b, c)]
    else:
        _, a, b, toks = tpl
        apices = [a] + [k * p + b for k in range(1, q)]
    rim = [tok if tok >= 0 else m + 1 + tok for tok in toks]
    return rim, apices


# ---------------------------------------------------------------------------
# 4. Hardened Symbolic Checker (All 4 Soundness Invariants)
# ---------------------------------------------------------------------------

class SymbolicCheckError(ValueError):
    """Raised when an affine family fails any hardened symbolic obligation."""


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise SymbolicCheckError(msg)


def _order_pair(u: Aff, v: Aff) -> tuple[Aff, Aff]:
    if (v - u).nonneg_all_n1():
        return (u, v)
    if (u - v).nonneg_all_n1():
        return (v, u)
    raise SymbolicCheckError(f"Crossing affine expressions: {u} vs {v}")


def _interval_events(ivs: list[tuple[Aff, Aff]]) -> dict[Aff, int]:
    """Discrete boundary events (+1 at lo, -1 at hi + 1) for nonempty positive intervals."""
    ev: Counter[Aff] = Counter()
    for lo, hi in ivs:
        _req((hi - lo).nonneg_all_n1(), f"Empty or inverted interval [{lo}, {hi}]")
        _req(lo.pos_all_n1(), f"Non-positive interval lower bound [{lo}, {hi}]")
        ev[lo] += 1
        ev[hi + A1] -= 1
    return {k: v for k, v in ev.items() if v != 0}


def _shift_ivs(ivs: list[tuple[Aff, Aff]], delta: Aff) -> list[tuple[Aff, Aff]]:
    return [(lo + delta, hi + delta) for lo, hi in ivs]


def check_family_hardened(fam: Family) -> dict:
    """
    Verify EVERY SingleTemplate.Valid or PairedTemplate.Valid obligation for all n >= 1
    directly on the shared Family/Block AST, enforcing all 4 soundness invariants.
    """
    # Fix 1: Explicit structural and arithmetic preconditions
    _req(fam.D in (12, 16), f"Invalid stride D={fam.D}")
    _req(fam.r >= 0 and fam.r % fam.D == fam.res, f"Residue mismatch r={fam.r}, res={fam.res}")
    _req(len(fam.blocks) > 0, "Empty block list")

    p = fam.p_aff()
    w = fam.w_aff()
    a = fam.a_aff()
    b = fam.b_aff()

    _req(fam.total_width() == p, f"Block width {fam.total_width()} != p={p}")

    if fam.paired:
        _req(fam.D == 16 and fam.res % 4 == 2 and fam.r % 2 == 0, "Invalid paired residue/parity")
        _req((p - Aff(0, 6)).nonneg_all_n1(), "Paired precondition p >= 6 failed")
        c = fam.c_aff()
        _req(a == A0, f"Paired requires a=0, got a={a}")
        _req(b.pos_all_n1(), "Paired hb0: 0 < b failed")
        _req((c - b).pos_all_n1(), "Paired hbc: b < c failed")
        _req((w - c).pos_all_n1(), "Paired hcw: c < 2p failed")
    else:
        _req(fam.D == 12 and fam.res % 4 != 2, "Invalid single residue")
        _req((p - Aff(0, 3)).nonneg_all_n1(), "Single precondition p >= 3 failed")
        _req(a.nonneg_all_n1() and (p - a).pos_all_n1(), "Single ha: 0 <= a < p failed")
        _req(b.nonneg_all_n1() and (p - b).pos_all_n1(), "Single hb: 0 <= b < p failed")
        c = None

    fixed_ivs: list[tuple[Aff, Aff]] = []
    moving_ivs: list[tuple[Aff, Aff]] = []
    seed_ivs: list[tuple[Aff, Aff]] = []
    block_ends: list[tuple[tuple[Aff, bool], tuple[Aff, bool]]] = []
    low_ranges: list[tuple[Aff, Aff]] = []
    high_ranges: list[tuple[Aff, Aff]] = []
    n_sing = 0
    n_paths = 0

    def decode_side(s: int, h: int, step: int, is_path: bool):
        z0 = Aff(s, h)
        if is_path:
            _req(step in (-1, 1), f"Non-unit path step {step}")
            zn = z0 + Aff(step, -step)  # z0 + step * (n - 1)
        else:
            _req(step == 0, f"Non-zero singleton step {step}")
            zn = z0

        # Fix 2: Explicit two-endpoint sign uniformity check
        if (-z0).pos_all_n1() and (-zn).pos_all_n1():
            high = True
            x0, xn, dec_step = -z0, -zn, -step
        elif z0.nonneg_all_n1() and zn.nonneg_all_n1():
            high = False
            x0, xn, dec_step = z0, zn, step
        else:
            raise SymbolicCheckError(
                f"Sign flip or indeterminate sign across j in [0, n-1]: z0={z0}, zn={zn}"
            )

        lo, hi = _order_pair(x0, xn)
        if high:
            high_ranges.append((lo, hi))
            if fam.paired:
                _req(c is not None, "paired family missing c")
                _req(lo.pos_all_n1(), "hbase_high: 1 <= base failed")
                _req((w - hi).nonneg_all_n1(), "hbase_high: base <= 2p failed")
                _req((w + lo - c).pos_all_n1(), "hbase_high: c < 2p + base failed")
                moving_ivs.append((lo, hi))
                seed_ivs.append((w + lo - b, w + hi - b))
                seed_ivs.append((w + lo - c, w + hi - c))
            else:
                _req((lo - p).pos_all_n1(), "htok high: p + 1 <= base failed")
                _req((w - hi).nonneg_all_n1(), "htok high: base <= 2p failed")
                _req((lo - a).pos_all_n1(), "high base > a failed")
                moving_ivs.append((lo - a, hi - a))
                _req((lo - b).pos_all_n1(), "single high seed > 0 failed")
                seed_ivs.append((lo - b, hi - b))
        else:
            low_ranges.append((lo, hi))
            if fam.paired:
                _req(c is not None, "paired family missing c")
                _req(lo.pos_all_n1(), "hbase_low: 0 < base failed")
                _req((b - hi).pos_all_n1(), "hbase_low: base < b failed")
                fixed_ivs.append((lo, hi))
                seed_ivs.append((b - hi, b - lo))
                seed_ivs.append((c - hi, c - lo))
            else:
                _req(lo.nonneg_all_n1(), "htok low: 0 <= base failed")
                _req((p - hi).pos_all_n1(), "htok low: base < p failed")
                if (lo - a).pos_all_n1():
                    fixed_ivs.append((lo - a, hi - a))
                elif (a - hi).pos_all_n1():
                    fixed_ivs.append((a - hi, a - lo))
                else:
                    raise SymbolicCheckError(f"Low interval [{lo}, {hi}] hits apex a={a}")
                _req((p + b - hi).pos_all_n1(), "single low seed > 0 failed")
                seed_ivs.append((p + b - hi, p + b - lo))
        return (x0, high), (xn, high), dec_step

    # Fix 4: Edge-by-edge mixed-edge sign check on internal, join, and closing edges
    def record_edge(u0, v0, un=None, vn=None, dx=None, dy=None):
        x0, hx = u0
        y0, hy = v0
        if un is None:
            d0 = y0 - x0
            if d0.pos_all_n1():
                lo, hi = d0, d0
                larger_high, smaller_high = hy, hx
            elif (-d0).pos_all_n1():
                lo, hi = -d0, -d0
                larger_high, smaller_high = hx, hy
            else:
                raise SymbolicCheckError(f"Indeterminate join edge sign: {u0} -- {v0}")
        else:
            _req(dx in (-1, 1) and dy == -dx, f"Bad decoded path steps dx={dx}, dy={dy}")
            xn, hx2 = un
            yn, hy2 = vn
            _req(hx == hx2 and hy == hy2, "Endpoint type mismatch in path")
            d0 = y0 - x0
            dn = yn - xn
            _req((dn - d0) == Aff(-2 * dx, 2 * dx), "Path internal difference identity failed")
            if d0.pos_all_n1() and dn.pos_all_n1():
                lo, hi = _order_pair(d0, dn)
                larger_high, smaller_high = hy, hx
            elif (-d0).pos_all_n1() and (-dn).pos_all_n1():
                lo, hi = _order_pair(-d0, -dn)
                larger_high, smaller_high = hx, hy
            else:
                raise SymbolicCheckError(f"Path internal edge flips sign: d0={d0}, dn={dn}")

        if hx == hy:
            fixed_ivs.append((lo, hi))
        else:
            _req(
                larger_high and (not smaller_high),
                f"hmixed_sign violation: low >= high on edge {u0} -- {v0}",
            )
            moving_ivs.append((lo, hi))

    for blk in fam.blocks:
        if isinstance(blk, SingletonBlock):
            st, _, _ = decode_side(blk.s, blk.h, 0, False)
            block_ends.append((st, st))
            n_sing += 1
        else:
            x0, xn, dx = decode_side(blk.s, blk.h, blk.d, True)
            y0, yn, dy = decode_side(blk.u, blk.v, blk.e, True)
            record_edge(x0, y0, xn, yn, dx, dy)
            block_ends.append((x0, yn))
            n_paths += 1

    # All inter-block joining edges, including cyclic closing edge (i = 0: last -> first)
    for i in range(len(block_ends)):
        record_edge(block_ends[i - 1][1], block_ends[i][0])

    _req(n_sing == fam.r and 2 * n_paths == fam.D, "Singleton/path count mismatch")

    # Wheel identity: F + R = [1, 2p] (implies hbase_inj and hbase_ne_a via Lemma 3.1)
    _req(
        _interval_events(fixed_ivs + moving_ivs) == _interval_events([(A1, w)]),
        f"Wheel identity F + R = [1, 2p] failed for ({fam.D}, {fam.res})",
    )

    if fam.paired:
        # Paired seed identity: B = R + (F + 2p)
        _req(
            _interval_events(seed_ivs) == _interval_events(moving_ivs + _shift_ivs(fixed_ivs, w)),
            f"Paired seed identity failed for ({fam.D}, {fam.res})",
        )
        # Also verify the exact reduced F table (Table 4)
        _req(
            _interval_events(fixed_ivs) == _interval_events(PAIRED_F_EXPECTED[fam.r]),
            f"Reduced F table mismatch for paired r={fam.r}",
        )
    else:
        # General single-step identity: B + (M + p) = M + [2p + 1, 3p]
        _req(
            _interval_events(seed_ivs + _shift_ivs(moving_ivs, p))
            == _interval_events(moving_ivs + [(w + A1, w + p)]),
            f"Single step hdelta identity failed for ({fam.D}, {fam.res})",
        )
        # Contiguous single-step identities: F = [1, p - b], B = [p - b + 1, 2p - b]
        _req(
            _interval_events(fixed_ivs) == _interval_events([(A1, p - b)]),
            f"Contiguous F = [1, p-b] failed for ({fam.D}, {fam.res})",
        )
        _req(
            _interval_events(seed_ivs) == _interval_events([(p - b + A1, w - b)]),
            f"Contiguous B = [p-b+1, 2p-b] failed for ({fam.D}, {fam.res})",
        )

    return {
        "key": (fam.D, fam.res),
        "f_pieces": len(fixed_ivs),
        "r_pieces": len(moving_ivs),
        "b_pieces": len(seed_ivs),
        "blocks": len(fam.blocks),
        "paths": n_paths,
        "low_ranges": low_ranges,
        "high_ranges": high_ranges,
    }


def run_negative_controls() -> None:
    """Prove the hardened checker actively rejects malformed family defect classes."""
    # Control 1 (Fix 1): odd r in paired family
    bad_pre = Family(16, 1, 25, 0, 30, FAMILIES[(16, 10)].blocks)
    try:
        check_family_hardened(bad_pre)
        raise ValueError("Failed to reject odd r paired family")
    except SymbolicCheckError:
        pass

    # Control 2 (Fix 2): sign-flipping path side (z0 = -1 at j=0, zn = n-2 >= 0 for n >= 2)
    bad_sign = Family(12, 0, 24, 0, 9, (
        AltPathBlock(0, -1, 1, -22, -46, -1),
    ) + FAMILIES[(12, 0)].blocks[1:])
    try:
        check_family_hardened(bad_sign)
        raise ValueError("Failed to reject sign-flipping path side")
    except SymbolicCheckError:
        pass

    # Control 3 (Fix 4): reversed mixed edge in paired (16, 10) where low > high
    # Place low singleton (12, 20) directly adjacent to high singleton (-11, -18)
    blks = list(FAMILIES[(16, 10)].blocks)
    idx_low = blks.index(SingletonBlock(12, 20))
    idx_hi = blks.index(SingletonBlock(-11, -18))
    blks[idx_low + 1], blks[idx_hi] = blks[idx_hi], blks[idx_low + 1]
    bad_mixed = Family(16, 10, 26, 0, 30, tuple(blks))
    try:
        check_family_hardened(bad_mixed)
        raise ValueError("Failed to reject reversed mixed edge low > high")
    except SymbolicCheckError:
        pass

    # Control 4: non-boolean integer rejection on evaluator entry points
    for bad_call_name, bad_call in (
        ("bool p", lambda: build_labeling(True, 1)),
        ("bool q", lambda: build_labeling(3, True)),
        ("bad affine string", lambda: _parse_aff_str("bad_expr")),
    ):
        try:
            bad_call()
        except ValueError:
            continue
        raise ValueError(f"Failed to reject malformed input: {bad_call_name}")


# ---------------------------------------------------------------------------
# 5. Byte-Level & Structural Cross-Check Against CONE_GRACEFUL_PAPER.md
# ---------------------------------------------------------------------------

def _serialize_appendix_a() -> str:
    sections: list[str] = []
    for D, res, r, _, _, _, splits in RAW_FAMILIES_SPEC:
        fam = FAMILIES[(D, res)]
        lines = [f"D={D}, r={r}"]
        pos = 0
        for cnt in splits:
            chunk = fam.blocks[pos : pos + cnt]
            lines.append(" ".join(b.format_token() for b in chunk))
            pos += cnt
        _require(pos == len(fam.blocks), f"line split mismatch for ({D}, {res}): {pos} != {len(fam.blocks)}")
        sections.append("\n".join(lines))
    return "\n\n".join(sections)


def _serialize_appendix_b1() -> str:
    lines: list[str] = []
    for p in sorted(SMALL):
        rec = SMALL[p]
        if p % 4 == 2:
            a, b, c, toks = rec
            lines.append(" ".join(map(str, (p, a, b, c) + toks)))
        else:
            a, b, toks = rec
            lines.append(" ".join(map(str, (p, a, b) + toks)))
    return "\n".join(lines)


def _serialize_appendix_b2() -> str:
    lines: list[str] = []
    for p, q, rim, apices in SMALL_EXCEPTIONAL:
        r_str = " ".join(map(str, rim))
        a_str = " ".join(map(str, apices))
        lines.append(f"{p} {q} | {r_str} | {a_str}")
    return "\n".join(lines)


def _parse_aff_str(s: str) -> Aff:
    s = s.strip().replace(" ", "")
    if "n" not in s:
        return Aff(0, int(s))
    m = re.fullmatch(r"([+-]?\d*)n([+-]\d+)?", s)
    _require(m is not None, f"Unparseable affine term: {s!r}")
    s_str, c_str = m.groups()
    slope = 1 if s_str in ("", "+") else (-1 if s_str == "-" else int(s_str))
    const = 0 if c_str is None else int(c_str)
    return Aff(slope, const)


def verify_paper_equivalence(sym_stats: dict[tuple[int, int], dict]) -> None:
    text = PAPER_MD.read_text(encoding="utf-8")

    # 5a. Extract all three fenced ~~~text ... ~~~ blocks in Appendix A, B.1, B.2
    blocks = re.findall(r"~~~text\n(.*?)\n~~~", text, flags=re.S)
    _require(len(blocks) == 3, f"Expected 3 Appendix text blocks in paper, found {len(blocks)}")

    paper_a_bytes = blocks[0].encode("utf-8")
    paper_b1_bytes = blocks[1].encode("utf-8")
    paper_b2_bytes = blocks[2].encode("utf-8")

    canon_a_bytes = _serialize_appendix_a().encode("utf-8")
    canon_b1_bytes = _serialize_appendix_b1().encode("utf-8")
    canon_b2_bytes = _serialize_appendix_b2().encode("utf-8")

    _require(paper_a_bytes == canon_a_bytes, "Byte mismatch in Appendix A vs reproduce_all.py")
    _require(paper_b1_bytes == canon_b1_bytes, "Byte mismatch in Appendix B.1 vs reproduce_all.py")
    _require(paper_b2_bytes == canon_b2_bytes, "Byte mismatch in Appendix B.2 vs reproduce_all.py")

    # 5b. Verify Table 3 (13-family summary table) matches symbolic stats exactly
    row_re = re.compile(
        r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|"
        r"\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|$"
    )
    table3_keys = set()
    for line in text.splitlines():
        m = row_re.match(line.strip())
        if m:
            D, res, r, a, b0, first_p, n_blk, n_paths, f_p, r_p, b_p = map(int, m.groups())
            key = (D, res)
            _require(key in FAMILIES, f"Unexpected Table 3 row {key}")
            _require(key not in table3_keys, f"Duplicate Table 3 row {key}")
            table3_keys.add(key)
            fam = FAMILIES[key]
            st = sym_stats[key]
            _require((fam.r, fam.a, fam.b0) == (r, a, b0), f"Table 3 param mismatch {key}")
            _require(first_p == D + r, f"Table 3 first_p mismatch {key}")
            _require(n_blk == st["blocks"] and n_paths == st["paths"], f"Table 3 block mismatch {key}")
            _require(
                (f_p, r_p, b_p) == (st["f_pieces"], st["r_pieces"], st["b_pieces"]),
                f"Table 3 piece counts mismatch {key}",
            )
    _require(table3_keys == set(FAMILIES), "Table 3 missing rows")

    # 5c. Verify Table 4 (paired F reduced expressions) matches PAIRED_F_EXPECTED
    t4_re = re.compile(r"^\|\s*(26|30|34|38)\s*\|\s*\$(.+?)\$\s*\|$")
    found_t4 = {}
    for line in text.splitlines():
        m = t4_re.match(line.strip())
        if m:
            r_val = int(m.group(1))
            _require(r_val not in found_t4, f"Duplicate Table 4 row r={r_val}")
            expr = m.group(2)
            ivs = []
            for part in expr.split(r"\cup"):
                part = part.strip()
                if part.startswith("[") and part.endswith("]"):
                    lo_s, hi_s = part[1:-1].split(",")
                    ivs.append((_parse_aff_str(lo_s), _parse_aff_str(hi_s)))
                elif part.startswith(r"\{") and part.endswith(r"\}"):
                    for item in part[2:-2].split(","):
                        v = _parse_aff_str(item)
                        ivs.append((v, v))
                else:
                    raise ValueError(f"Unparseable Table 4 term: {part!r}")
            found_t4[r_val] = ivs
    _require(found_t4 == PAIRED_F_EXPECTED, f"Table 4 mismatch: {found_t4}")


# ---------------------------------------------------------------------------
# 6. SHA-256 Verifier Integrity & Dash Hygiene
# ---------------------------------------------------------------------------

def verify_frozen_verifier_sha256() -> str:
    digest = hashlib.sha256(VERIFIER_PY.read_bytes()).hexdigest()
    _require(
        digest == EXPECTED_VERIFIER_SHA256,
        f"Verifier SHA-256 mismatch: got {digest}, expected {EXPECTED_VERIFIER_SHA256}",
    )
    return digest


def verify_zero_forbidden_dashes() -> list[str]:
    checked: list[str] = []
    for folder in (ROOT / "paper", HERE):
        for path in sorted(folder.iterdir()):
            if path.is_file() and path.suffix in (".md", ".py"):
                content = path.read_text(encoding="utf-8")
                bad_em = content.count("\u2014")
                bad_en = content.count("\u2013")
                _require(
                    bad_em == 0 and bad_en == 0,
                    f"Forbidden dash in {path.name}: em={bad_em}, en={bad_en}",
                )
                checked.append(str(path.relative_to(ROOT)))
    return checked


# ---------------------------------------------------------------------------
# 7. Main End-to-End Reproduction Driver
# ---------------------------------------------------------------------------

def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--selftest":
        digest = verify_frozen_verifier_sha256()
        run_negative_controls()
        sys.path.insert(0, str(VERIFIER_DIR))
        from verify_cone_graceful import _run_selftest as verifier_selftest  # noqa: E402
        verifier_selftest()
        print(f"PASS reproduce_all selftest (verifier SHA-256 {digest})")
        return 0
    if len(sys.argv) != 1:
        print("Usage: reproduce_all.py [--selftest]", file=sys.stderr)
        return 2

    t0 = time.monotonic()

    # Step 1: SHA-256 integrity of frozen verifier
    digest = verify_frozen_verifier_sha256()
    print(f"[1/6] PASS verifier SHA-256 verified: {digest}")

    sys.path.insert(0, str(VERIFIER_DIR))
    from verify_cone_graceful import (  # noqa: E402
        verify_direct,
        verify_paired_template,
        verify_single_template,
    )

    # Step 2: Hardened symbolic proof on all 13 families + negative controls
    expected_keys = (
        {(12, j) for j in range(12) if j % 4 != 2}
        | {(16, j) for j in range(2, 16, 4)}
    )
    _require(set(FAMILIES) == expected_keys, "FAMILIES key set mismatch")
    sym_stats: dict[tuple[int, int], dict] = {}
    for key in sorted(expected_keys):
        sym_stats[key] = check_family_hardened(FAMILIES[key])

    # Explicitly confirm the (16, 10) high/low band overlap for all n >= 1
    st10 = sym_stats[(16, 10)]
    min_high_10 = min(st10["high_ranges"], key=lambda iv: (iv[0].s, iv[0].c))[0]
    max_low_10 = max(st10["low_ranges"], key=lambda iv: (iv[1].s, iv[1].c))[1]
    _require(
        min_high_10 == Aff(10, 18) and max_low_10 == Aff(12, 20),
        f"Unexpected (16,10) overlap bounds: min_high={min_high_10}, max_low={max_low_10}",
    )
    _require((max_low_10 - min_high_10).pos_all_n1(), "(16,10) overlap positivity failed")

    run_negative_controls()
    total_blocks = sum(st["blocks"] for st in sym_stats.values())
    _require(total_blocks == 466, f"Expected 466 total blocks, got {total_blocks}")
    print(
        f"[2/6] PASS hardened symbolic proof: 13/13 families ({total_blocks} blocks), "
        f"(16,10) overlap confirmed (10n+18 < 12n+20), negative controls rejected"
    )

    # Step 3: Exact byte-level cross-check against CONE_GRACEFUL_PAPER.md
    verify_paper_equivalence(sym_stats)
    print(
        "[3/6] PASS byte-level equivalence verified between CONE_GRACEFUL_PAPER.md "
        "(Tables 3-4, Appendices A, B.1, B.2) and reproduce_all.py"
    )

    # Step 4: Verify all 30 finite lifting certificates + all 8 small exceptional witnesses
    n_small_single = 0
    n_small_paired = 0
    for p in sorted(SMALL):
        rec = SMALL[p]
        if p % 4 == 2:
            a, b, c, toks = rec
            res = verify_paired_template(p, a, b, c, list(toks), direct_ts=(0, 1, 2, 3, 5))
            _require(res.get("ok") is True and res.get("p") == p, f"SMALL paired verify failed at p={p}")
            n_small_paired += 1
        else:
            a, b, toks = rec
            res = verify_single_template(p, a, b, list(toks), direct_qs=(1, 2, 3, 4, 5, 11))
            _require(res.get("ok") is True and res.get("p") == p, f"SMALL single verify failed at p={p}")
            n_small_single += 1
    _require(
        n_small_single == 24 and n_small_paired == 6 and len(SMALL) == 30,
        f"Unexpected finite certificate counts: single={n_small_single}, paired={n_small_paired}",
    )

    _require(len(SMALL_EXCEPTIONAL) == 8, f"Expected 8 small exceptional witnesses, got {len(SMALL_EXCEPTIONAL)}")
    for p, q, rim, apices in SMALL_EXCEPTIONAL:
        res = verify_direct(p, q, list(rim), list(apices))
        _require(res.get("ok") is True and res.get("p") == p and res.get("q") == q, f"SMALL_EXCEPTIONAL failed at ({p}, {q})")
    print(
        f"[4/6] PASS all 30 finite certificates ({n_small_single} single + "
        f"{n_small_paired} paired) and all 8 small exceptional witnesses verified"
    )

    # Step 5: Symbolic templates for ALL admissible p in [3..300] and [1000..1032]
    #         + direct verify_direct spot checks
    admissible_low = [p for p in range(3, 301) if p not in (6, 10, 14)]
    admissible_high = list(range(1000, 1033))
    _require(len(admissible_low) == 295 and len(admissible_high) == 33, "Unexpected admissible p range counts")
    n_tpl_single = 0
    n_tpl_paired = 0
    for p in admissible_low + admissible_high:
        tpl = build_template(p)
        toks = tpl[-1]
        if p <= 300:
            # Verify O(1) rim_token matches template at EVERY rim index
            for i in range(p):
                _require(build_rim_token(p, i) == toks[i], f"rim_token mismatch at p={p}, i={i}")
        else:
            # Sample boundary and interior indices at p >= 1000
            for i in (0, 1, p // 3, p // 2, p - 2, p - 1):
                _require(build_rim_token(p, i) == toks[i], f"rim_token mismatch at p={p}, i={i}")

        if p % 4 == 2:
            _, a, b, c, _ = tpl
            direct_ts = (0, 1, 2) if p <= 300 else (0, 1)
            res = verify_paired_template(p, a, b, c, toks, direct_ts=direct_ts)
            _require(res.get("ok") is True and res.get("p") == p, f"paired template verify failed at p={p}")
            n_tpl_paired += 1
        else:
            _, a, b, _ = tpl
            direct_qs = (1, 2, 3) if p <= 300 else (1, 2)
            res = verify_single_template(p, a, b, toks, direct_qs=direct_qs)
            _require(res.get("ok") is True and res.get("p") == p, f"single template verify failed at p={p}")
            n_tpl_single += 1

    _require(
        n_tpl_single + n_tpl_paired == len(admissible_low) + len(admissible_high),
        f"Template count mismatch: {n_tpl_single} + {n_tpl_paired}",
    )

    # Additional direct spot checks across all 13 families and large p
    n_direct = 0
    for key in sorted(expected_keys):
        fam = FAMILIES[key]
        qs = (1, 3, 5) if fam.paired else (1, 2, 3, 4, 5)
        for n in (1, 2, 5, 20):
            p = fam.size(n)
            for q in qs:
                rim, apices = build_labeling(p, q)
                res = verify_direct(p, q, rim, apices)
                _require(res.get("ok") is True and res.get("m") == p * (q + 1), f"direct spot check failed at ({p}, {q})")
                n_direct += 1

    for p in admissible_high:
        qs = (1, 3) if p % 4 == 2 else (1, 2, 3)
        for q in qs:
            rim, apices = build_labeling(p, q)
            res = verify_direct(p, q, rim, apices)
            _require(res.get("ok") is True and res.get("m") == p * (q + 1), f"high-p direct check failed at ({p}, {q})")
            n_direct += 1

    _require(n_direct == 319, f"Expected 319 direct spot checks, got {n_direct}")

    print(
        f"[5/6] PASS template sweep for all {len(admissible_low)} admissible p in [3..300] "
        f"and {len(admissible_high)} p in [1000..1032] ({n_tpl_single} single + "
        f"{n_tpl_paired} paired) + {n_direct} direct verify_direct spot checks"
    )

    # Step 6: Unicode dash hygiene across paper/ and verification/
    checked_files = verify_zero_forbidden_dashes()
    elapsed = time.monotonic() - t0
    print(
        f"[6/6] PASS zero U+2014/U+2013 dashes in {checked_files}; "
        f"total wall time {elapsed:.2f}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
