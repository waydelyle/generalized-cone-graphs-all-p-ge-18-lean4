# Complete Classification of Graceful Generalized Cone Graphs for All Rim Sizes at Least 18 (Lean 4)

A machine-checked Lean 4.36.0 proof and self-contained manuscript classifying the gracefulness of generalized cone graphs $G(p, q) = C_p + \overline{K}_q$ for every rim size $p \ge 18$ and every apex count $q \ge 1$, as well as for every non-exceptional rim size $p \ge 3$ with $p \not\equiv 2 \pmod{4}$ and every $q \ge 1$.

## Main Results

Let $G(p, q) = C_p + \overline{K}_q$ be the join of a $p$-cycle $C_p$ ($p \ge 3$) and an independent set of $q$ apex vertices ($q \ge 1$), having $|V| = p + q$ vertices and $m = p(q + 1)$ edges.

1. **Complete Biconditional for $p \ge 18$ (`main_classification_all_ge_18`, `main_classification_unordered_ge_18`):** For all integers $p \ge 18$ and $q \ge 1$,
   $$G(p, q) \text{ is graceful} \iff \neg\bigl(p \equiv 2 \pmod{4} \text{ and } q \text{ is even}\bigr).$$
   Proved for both indexed `Edge` and canonical unordered `Sym2Edge` / `ConeAdj` graph representations.
2. **All Non-Exceptional Rim Sizes (`graceful_non_exceptional`):** For all $p \ge 3$ with $p \not\equiv 2 \pmod{4}$ and all $q \ge 1$, $G(p, q)$ is graceful. At $q = 2$, together with Rosa's parity obstruction, this resolves Redl's open question on double cones listed in Gallian's Dynamic Survey (Ed. 29, p. 32): $G(p, 2)$ is graceful if and only if $p \not\equiv 2 \pmod{4}$.
3. **All Exceptional Rim Sizes $p \ge 18$, Odd $q$ (`graceful_exceptional_odd`):** For all $p \ge 18$ with $p \equiv 2 \pmod{4}$ and all odd $q \ge 1$, $G(p, q)$ is graceful. In particular, Conjecture 2 of Zhou et al. (2019) fails at every $p \equiv 2 \pmod{4}$ with $p \ge 18$, extending the 21 finite cases of Lyle (2026, `10.5281/zenodo.25772289`) to an unconditional all-$p \ge 18$ classification theorem.
4. **Parity Obstruction (`parity_obstruction`):** Formalization of Rosa (1967) showing $G(p, q)$ is never graceful when $p \equiv 2 \pmod{4}$ and $q$ is even.
5. **Known Small Exceptional Positive Witnesses (`graceful_small_exceptional_known`):** Machine-checked proofs of gracefulness for all 8 known positive instances at $p \in \{6, 10, 14\}$: $G(6, 1), G(6, 3), G(10, 1), G(10, 3), G(10, 5), G(14, 1), G(14, 3), G(14, 5)$.

### Exact Scope and Remaining Open Cases

This repository does **not** claim a classification of every generalized cone graph at $p \in \{6, 10, 14\}$. For those three small exceptional rim sizes:
- Even $q \ge 2$ is formally proved non-graceful here (Theorem 1).
- The 8 positive cases above are formally proved graceful here (Proposition 5).
- Zhou et al. (2019, Prop. 5; cited, not formalized here) proved computationally that $G(6, q)$ ($5 \le q \le 35$ odd), $G(10, q)$ ($7 \le q \le 25$ odd), and $G(14, q)$ ($q \in \{7, 9\}$) are not graceful.
- **Odd $q$ remains open at $p = 6$ ($q \ge 37$), $p = 10$ ($q \ge 27$), and $p = 14$ ($q \ge 11$).**

### Relationship to Prior Release

This work directly builds on our earlier archival release:
- Wayde Lyle, [`waydelyle/graceful-cone-graphs-zhou-disproof`](https://github.com/waydelyle/graceful-cone-graphs-zhou-disproof) (`v1.0.0`, 2026-12-29, Zenodo DOI [`10.5281/zenodo.25772289`](https://doi.org/10.5281/zenodo.25772289)).

That earlier release introduced the single-step and paired-step infinite lifting lemmas (Lemmas 3.2 and 3.3, building on the one-labeling-implies-all-$q$ paradigm of Bhat-Nayak and Selvam 2003), settled $15 \le p \le 101$ for all $q \ge 1$ (including the first 21 counterexample rim sizes $p = 18, 22, \dots, 98$ to Zhou et al. Conjecture 2), and supplied 26 of the 30 finite lifting certificates in Appendix B.1. The new contributions of this repository are:
- **13 closed-form piecewise-affine alternating-path families** (9 single-step families of stride $D = 12$ and 4 paired-step families of stride $D = 16$, comprising 466 blocks total) covering every admissible $p \ge 39$ (plus $p \in \{33, 35, 36\}$) and proved symbolically for all $n \ge 1$ via discrete interval-boundary cancellation;
- **To our knowledge, the first formal Lean 4 proof of generalized cone graph gracefulness**: a complete, zero-Mathlib Lean 4.36.0 development with 212 kernel-checked theorems, zero `sorry`, zero `native_decide`, and standard axioms only.

## Overview Figures

![Generalized cone graph gracefulness classification map](figures/classification_map.png)

![Coverage architecture of the 13 closed-form affine families and 30 finite certificates](figures/affine_family_coverage.png)

## Repository Layout

```text
.
├── README.md
├── LICENSE                             # MIT License
├── .zenodo.json                        # Archival metadata
├── SHA256SUMS                          # SHA-256 manifest of all tracked files
├── paper/
│   └── CONE_GRACEFUL_PAPER.md          # Complete self-contained manuscript + Appendices A & B
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # Pure stdlib Lake configuration (zero Mathlib)
│   ├── ConeGraceful.lean               # Quiet library root (imports ConeGraceful.MainTheorem)
│   ├── AxiomsCheck.lean                # Standalone #print axioms audit (all 212 theorems)
│   └── ConeGraceful/
│       ├── Defs.lean                   # Graph, Sym2Edge, and graceful labeling definitions
│       ├── Parity.lean                 # Rosa parity obstruction (Theorem 1)
│       ├── Lifting.lean                # Single-step & paired-step lifting + fromWheel
│       ├── Fast.lean                   # Carry-free base-256 packed histogram checker
│       ├── SmallCases.lean             # 30 finite lifting certificates + 8 direct witnesses
│       ├── Bridge.lean                 # Affine interval-boundary cancellation + sortN
│       ├── Blocks.lean                 # Unified Block AST and path expansion
│       ├── Runs.lean                   # Two-endpoint sign checks and edge-by-edge hmixed_sign
│       ├── Checker.lean                # Symbolic family checker and tally bridge
│       ├── AffineFamily.lean           # Soundness of symbolic checker for all n >= 1
│       ├── Families.lean               # 13 affine families (466 blocks) + 13 kernel proofs
│       └── MainTheorem.lean            # Top-level classification theorems
├── verification/
│   ├── verify_cone_graceful.py         # Independent exact graph & template verifier (stdlib only)
│   ├── test_controls.py                # 5 positive + 7 hostile negative controls
│   └── reproduce_all.py                # End-to-end symbolic, paper-equivalence, & concrete suite
└── figures/
    ├── generate_figures.py             # Reproducible figure generator
    ├── classification_map.png          # (p, q) classification map including open p in {6, 10, 14}
    └── affine_family_coverage.png      # 13 affine families + 30 finite certificates coverage map
```

## Reproduction & Verification

### 1. Pure Lean 4.36.0 Verification (Zero Mathlib)

Requires `elan` / Lean `4.36.0` (automatically selected by `lean/lean-toolchain`).

```sh
cd lean
lake --wfail build
lake env lean AxiomsCheck.lean
lake env leanchecker --fresh ConeGraceful
```

Expected results:
- `lake --wfail build`: exits `0` with `0` warnings, `0` errors, and quiet build output.
- `lake env lean AxiomsCheck.lean`: audits all `212 / 212` named theorems, confirming strictly standard Lean axioms only (`[]`, `[Quot.sound]`, `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`).
- `lake env leanchecker --fresh ConeGraceful`: exits `0`, re-checking the compiled environment with Lean's external kernel checker.

### 2. Independent Python Reproduction & Hostile Controls

Requires Python 3 (standard library only; zero third-party packages).

```sh
python3 verification/test_controls.py
python3 verification/reproduce_all.py
```

### 3. File Integrity Manifest

```sh
shasum -a 256 -c SHA256SUMS
```

## Key References

- V. N. Bhat-Nayak and A. Selvam, *Gracefulness of $n$-cone $C_m \vee K_n^c$*, Ars Combinatoria **66** (2003), 283-298.
- M. Brundage, *Graceful Labellings of Cones* (1994 results posted 2014), `https://michaelbrundage.com/project/graceful-graphs/graceful-cones/`.
- R. Frucht, *Graceful numbering of wheels and related graphs*, Ann. N.Y. Acad. Sci. **319** (1979), 219-229.
- J. A. Gallian, *A Dynamic Survey of Graph Labeling*, Edition 29 (Nov. 6, 2026), *Electr. J. Combin.* #DS6.
- C. Hoede and H. Kuiper, *All wheels are graceful*, Utilitas Mathematica **14** (1978), 311.
- W. Lyle, *Exact Gracefulness Classification of Generalized Cone Graphs $C_p + \overline{K}_q$ for $15 \le p \le 101$ and Disproof of Zhou et al. (2019) Conjecture 2*, v1.0.0 (2026-12-29), DOI [`10.5281/zenodo.25772289`](https://doi.org/10.5281/zenodo.25772289).
- J. L. Ramirez-Alfonsin, *Gracefulness of replicated paths and cycles*, Ars Combinatoria **53** (1999), 257-269.
- T. A. Redl, *Graceful graphs and graceful labelings: two mathematical programming formulations and some other new results*, Congressus Numerantium **164** (2003), 17-31.
- A. Rosa, *On certain valuations of the vertices of a graph*, in *Theory of Graphs* (Rome, 1966), Gordon and Breach (1967), 349-355.
- R. M. Zhou, C. M. H. de Figueiredo, R. C. S. Machado, and V. G. Pereira de Sa, *On the embedding of cone graphs in the line with distinct distances between neighbors*, Discrete Applied Mathematics **256** (2019), 157-162. DOI: `10.1016/j.dam.2018.05.007`.

## License

MIT License. See [LICENSE](LICENSE).
