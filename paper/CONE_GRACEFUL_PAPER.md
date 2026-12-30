# Complete Classification of Graceful Generalized Cone Graphs for All Rim Sizes at Least 18

**Author:** Wayde Lyle (Independent, Isle of Man)

**Abstract.** Let $G(p, q) = C_p + \overline{K}_q$ denote the generalized cone graph obtained as the join of a $p$-cycle $C_p$ ($p \ge 3$) and an independent set of $q$ apex vertices ($q \ge 1$). Rosa's parity condition (1967) shows that $G(p, q)$ is never graceful when $p \equiv 2 \pmod{4}$ and $q$ is even. Zhou, de Figueiredo, Machado, and Pereira de Sa (*Discrete Applied Mathematics* 256, 2019) proved computationally that $G(6, q)$ ($5 \le q \le 35$), $G(10, q)$ ($7 \le q \le 25$), $G(14, 7)$, and $G(14, 9)$ are not graceful, and conjectured (Conjecture 2) that for every $p \equiv 2 \pmod{4}$ there exists a finite cutoff $q_p > 1$ beyond which $G(p, q)$ is not graceful for all $q \ge q_p$. Our earlier public release (Lyle, 2026; `waydelyle/graceful-cone-graphs-zhou-disproof`, v1.0.0, DOI `10.5281/zenodo.25772289`) settled $15 \le p \le 101$ for all $q \ge 1$, introduced the single-step and paired-step infinite lifting lemmas used here, and produced the first 21 counterexample rim sizes ($p = 18, 22, \dots, 98$) to Conjecture 2. In the present work, we extend that finite range to an unconditional classification for every $p \ge 18$ and every $q \ge 1$, as well as for every non-exceptional rim size $p \ge 3$ with $p \not\equiv 2 \pmod{4}$ and every $q \ge 1$ (resolving Redl's open question on double cones at $q = 2$):
$$
G(p, q) \text{ is graceful} \iff \neg\bigl(p \equiv 2 \pmod{4} \text{ and } q \text{ is even}\bigr) \qquad (\forall\, p \ge 18,\; q \ge 1).
$$
In particular, Conjecture 2 of Zhou et al. (2019) fails at every $p \equiv 2 \pmod{4}$ with $p \ge 18$, extending the 21 finite cases of Lyle (2026, `10.5281/zenodo.25772289`) to an unconditional all-$p \ge 18$ classification theorem. Our new mathematical contribution is a set of 13 closed-form piecewise-affine alternating-path families (9 single-step families of stride $D = 12$ and 4 paired-step families of stride $D = 16$, comprising 466 blocks in total) covering every admissible $p \ge 39$ (plus $p \in \{33, 35, 36\}$) and verified symbolically for all $n \ge 1$ by discrete interval-boundary cancellation, combined with 30 finite lifting certificates (26 taken verbatim from Lyle 2026 plus 4 small classical rim sizes $p \in \{3, 4, 5, 8\}$). We also certify all 8 known positive small exceptional instances $G(6,1), G(6,3), G(10,1), G(10,3), G(10,5), G(14,1), G(14,3), G(14,5)$, leaving odd $q$ open at $p = 6$ ($q \ge 37$), $p = 10$ ($q \ge 27$), and $p = 14$ ($q \ge 11$). To our knowledge, this work provides the first formal Lean 4 proof of generalized cone graph gracefulness: the entire proof (including the parity obstruction, both lifting lemmas, the equivalence with unordered edges, the symbolic interval-cancellation engine, all 13 affine families, all 30 finite certificates, and all 8 small positive witnesses) is machine-checked in Lean 4.36.0 using only the Lean standard library (zero Mathlib, 212 kernel-checked theorems, zero `sorry`, zero `native_decide`, and standard axioms only).

**Keywords:** Graceful labeling, generalized cone graph, wheel graph, double cone, alternating path, interval cancellation, Lean 4 formalization.

---

## 1. Introduction, Prior Art, and Main Theorems

### 1.1 Exact Definitions

Let $p \ge 3$ and $q \ge 1$ be integers. The **generalized cone graph** $G(p, q) = C_p + \overline{K}_q$ (also written $C_p + I_q$ or $C_p \vee \overline{K}_q$) is the simple undirected graph with:

- **Vertex set** $V(G(p, q)) = \{u_0, u_1, \dots, u_{p-1}\}\sqcup \{v_0, v_1, \dots, v_{q-1}\}$ of cardinality $|V| = p + q$, where $u_0, \dots, u_{p-1}$ are the *rim vertices* and $v_0, \dots, v_{q-1}$ are the *apex vertices*.
- **Edge set**
  $$
  E(G(p, q)) = \bigl\{\{u_i, u_{(i+1) \bmod p}\}\ : 0 \le i < p\bigr\} \;\cup\; \bigl\{\{u_i, v_j\} : 0 \le i < p,\; 0 \le j < q\bigr\}
  $$
  of cardinality $m = |E(G(p, q))| = p(q + 1)$. Because $p \ge 3$, the $p$ rim edges $\{u_i, u_{(i+1) \bmod p}\}$ are pairwise distinct unordered pairs, so the indexed edge set $\mathrm{Edge}(p, q) = \{\mathrm{rim}(i) : i \in \mathbb{Z}_p\} \sqcup \{\mathrm{spoke}(i, j) : i \in \mathbb{Z}_p, j \in \mathbb{Z}_q\}$ is in canonical bijection with the unordered edge set $\mathrm{Sym2Edge}(p, q) \subseteq \mathrm{Sym}^2(V(G(p, q)))$.

**Definition 1.1 (Graceful Labeling).** A *graceful labeling* of $G(p, q)$ is an injective function $f : V(G(p, q)) \to \{0, 1, \dots, m\}$, where $m = p(q + 1)$, such that the induced edge-weight function $w_f(\{x, y\}) = |f(x) - f(y)|$ maps $E(G(p, q))$ bijectively onto $\{1, 2, \dots, m\}$. The graph $G(p, q)$ is *graceful* if it admits at least one graceful labeling.

Throughout this paper, $[a, b] = \{k \in \mathbb{Z} : a \le k \le b\}$ denotes an inclusive integer interval (empty if $a > b$), all multiset unions and sums preserve multiplicities, and $S + k = \{x + k : x \in S\}$ denotes pointwise translation of a multiset $S$ by an integer $k$.

### 1.2 Complete Prior-Art Summary

The gracefulness of wheels $W_p = G(p, 1)$, double cones $G(p, 2)$, and general cones $G(p, q)$ has been studied for nearly six decades. Table 1 summarizes the literature through Gallian's Dynamic Survey Edition 29 (November 2026) and our prior archival release (Lyle, 2026).

| Reference | Year | Results on $G(p, q) = C_p + \overline{K}_q$ | Status / Open Gap Before This Work |
|---|---|---|---|
| Rosa (1967) | 1967 | Eulerian parity condition: any Eulerian graph with $m \equiv 1, 2 \pmod{4}$ is not graceful. Implies $G(p, q)$ is non-graceful for $p \equiv 2 \pmod{4}$ and $q$ even. | Necessary condition only. |
| Hoede and Kuiper (*Utilitas Mathematica* 14, p. 311) | 1978 | Proved that all wheel graphs $W_p = G(p, 1)$ are graceful for every $p \ge 3$ (predating Frucht 1979). | Only $q = 1$. |
| Frucht (*Ann. N.Y. Acad. Sci.* 319, pp. 219-229) | 1979 | Independent proof that all wheel graphs $W_p = G(p, 1)$ are graceful for every $p \ge 3$. | Only $q = 1$. |
| Brundage (1994 results, posted 2014; web page *Graceful Labellings of Cones*) | 1994 / 2014 | Proved $G(5, q)$ and $G(8, q)$ are graceful for all $q \ge 1$ (with constructions for $C_4, C_7$ as well) and exhibited a graceful labeling of $G(6, 3)$. Conjectured (1994) that parity obstructions are the only non-graceful generalized cones. | Conjecture later disproved at small $p$ by Zhou et al. (2019). |
| Ramirez-Alfonsin (*Ars Combinatoria* 53, pp. 257-269; Gallian Ed. 29, p. 32) | 1999 | If $G$ is graceful with $|V| = |E| = e$ and vertex label $1$ or $e$ is omitted, then $G + \overline{K}_t$ is graceful for all $t \ge 1$. | Applies to cycles $C_p$ only for $p \in \{3, 4\}$ (Remark 1.2). |
| Bhat-Nayak and Selvam (*Ars Combinatoria* 66, pp. 283-298) | 2003 | Introduced a special-labeling "one labeling implies all $q$" reduction; proved $G(p, q)$ is graceful for all $q \ge 1$ whenever $p \equiv 0, 3 \pmod{12}$, plus $p \in \{4, 7, 11, 19\}$ for all $q \ge 1$, and double cones $G(5, 2), G(9, 2)$. | Left 7 of 9 non-exceptional residue classes modulo 12 open, and all $p \equiv 2 \pmod{4}, q \ge 3$ open. |
| Redl (*Congressus Numerantium* 164, pp. 17-31) | 2003 | Double cones $G(p, 2)$ are graceful for $p \in \{3, 4, 5, 7, 8, 9, 11, 12\}$ and non-graceful for all $p \equiv 2 \pmod{4}$; asked which double cones are graceful (listed as open in Gallian Ed. 29, p. 32). | Only $q = 2$ and small $p$; general double-cone question remained open. |
| Zhou, de Figueiredo, Machado, and Pereira de Sa (*Discrete Applied Mathematics* 256, pp. 157-162; DOI `10.1016/j.dam.2018.05.007`) | 2019 | *On the embedding of cone graphs in the line with distinct distances between neighbors.* Proved $G(p, q)$ graceful for $p \in \{9, 13, 17\}$ and all $q \ge 1$ (Prop. 3), and $G(10, q), G(14, q)$ graceful for $q \in \{3, 5\}$ (Prop. 4). Computationally proved $G(6, q)$ ($5 \le q \le 35$), $G(10, q)$ ($7 \le q \le 25$), $G(14, 7)$, and $G(14, 9)$ are **not** graceful (Prop. 5), disproving Brundage's 1994 conjecture. Proposed **Conjecture 1** (specific apex progressions for $p \not\equiv 2 \pmod{4}, p \ge 7$) and **Conjecture 2** (for every $p \equiv 2 \pmod{4}$, there exists $q_p > 1$ such that $G(p, q)$ is not graceful for all $q \ge q_p$). | Left all $p \not\equiv 2 \pmod{4}$ outside $\{0, 3 \bmod 12\} \cup \{4, 5, 7, 8, 9, 11, 13, 17, 19\}$ open, and left Conjecture 2 open for every $p \equiv 2 \pmod{4}$. |
| Gallian (*A Dynamic Survey of Graph Labeling*, Ed. 29, Nov. 6, 2026, *Electr. J. Combin.* #DS6) | 2026 | Surveys Hoede-Kuiper, Frucht, Ramirez-Alfonsin, Bhat-Nayak and Selvam, Redl's double-cone question, and the parity obstruction (pp. 15-16, 32, 49). Note an erratum in the p. 49 summary table (Remark 1.3). | No all-$p$ classification for $p \not\equiv 2 \pmod{4}$ and no resolution of Conjecture 2. |
| Lyle (`waydelyle/graceful-cone-graphs-zhou-disproof`, v1.0.0, Dec. 29, 2026; DOI `10.5281/zenodo.25772289`) | 2026 | Introduced the single-step and paired-step infinite lifting lemmas (Lemmas 3.2 and 3.3 here), settled $15 \le p \le 101$ for all $q \ge 1$, and gave the first 21 counterexample rim sizes ($p = 18, 22, \dots, 98$) disproving Zhou et al. Conjecture 2. | Finite rim range ($p \le 101$) only; no closed-form infinite-$p$ families and no formal proof assistant verification. |

**Remark 1.2 (Scope of Ramirez-Alfonsin 1999 on Cycles).** As reported in Gallian (Ed. 29, p. 32), Ramirez-Alfonsin (1999) showed that if a graph $G$ is graceful with $|V(G)| = |E(G)| = e$ and either $1$ or $e$ is not used as a vertex label, then $G + \overline{K}_t$ is graceful for all $t \ge 1$. Although every cycle $C_p$ satisfies $|V(C_p)| = |E(C_p)| = p$, this theorem applies to $C_p$ only for $p \in \{3, 4\}$. Indeed, any graceful labeling of $C_p$ must use both $0$ and $p$ to realize edge weight $p$, so $p$ cannot be omitted. If label $1$ is omitted instead, then edge weight $p - 1$ forces the edge $\{0, p - 1\}$, and edge weight $p - 2$ forces either $\{0, p - 2\}$ (giving vertex $0$ degree $3$, impossible in $C_p$) or $\{2, p\}$. Thus $0, p - 1, p, 2$ appear with edges $\{0, p\}, \{0, p - 1\}, \{2, p\}$. For $p \ge 5$, edge weight $p - 3$ cannot use $0$ (already degree $2$), $p$ (already degree $2$), or $1$ (omitted), so it can only come from $\{2, p - 1\}$, closing a $4$-cycle and contradicting $p \ge 5$.

**Remark 1.3 (Clarification of Gallian Ed. 29, Page 49 Table Row).** The summary table in Gallian's Dynamic Survey (Ed. 29, p. 49) lists $G + \overline{K}_t$ as graceful for every connected graceful graph $G$, citing Koh, Rogers, and Lim. Read literally together with Rosa's theorem that $C_p$ is graceful for $p \equiv 0, 3 \pmod{4}$, that entry would appear to imply Theorem 2 for $p \equiv 0, 3 \pmod{4}$. However, the page 49 table row is false in that generality: $K_4$ is connected and graceful, yet $K_4 + \overline{K}_1 = K_5$ is not graceful (by Golomb's bound, since $m = 10$ cannot be achieved on 5 vertices with distinct weights). On page 32 of the same edition, Gallian accurately states the Koh, Rogers, and Lim theorem only for graceful *trees* and explicitly notes that a broader claim previously credited to Acharya was erroneous.

### 1.3 Statements of Main Theorems and Relationship to Prior Archival Release

Our earlier public release (Lyle, 2026; `waydelyle/graceful-cone-graphs-zhou-disproof`, v1.0.0, DOI `10.5281/zenodo.25772289`) settled $15 \le p \le 101$ for all $q \ge 1$ and gave the first 21 counterexample rim sizes ($p = 18, 22, \dots, 98$) to Conjecture 2 of Zhou et al. (2019). It also introduced the single-step and paired-step lifting method formalized as Lemmas 3.2 and 3.3 below; 26 of our 30 finite certificates in Appendix B.1 are taken verbatim from that release (the other four, at $p \in \{3, 4, 5, 8\}$, cover small rim sizes already settled by Bhat-Nayak and Selvam 2003 and Brundage 1994/2014).

The new contributions of the present paper are:
1. **13 closed-form piecewise-affine alternating-path families** (466 blocks total, Appendix A) covering every admissible rim size $p \ge 39$ (plus $p \in \{33, 35, 36\}$), extending the finite range $p \le 101$ of Lyle (2026) to an unconditional classification for every $p \ge 18$ and every non-exceptional $p \ge 3$;
2. **A complete, zero-Mathlib Lean 4.36.0 formalization** (212 kernel-verified theorems, standard axioms only), which is, to our knowledge, the first formal Lean 4 proof of generalized cone graph gracefulness.

**Theorem 1 (Parity Obstruction; Rosa 1967, formalized here).** *For all integers $p \ge 3$ and $q \ge 1$, if $p \equiv 2 \pmod{4}$ and $q$ is even, then $G(p, q)$ is not graceful.*

**Theorem 2 (All Non-Exceptional Rim Sizes; Resolves Redl's Open Double-Cone Question).** *For all integers $p \ge 3$ with $p \not\equiv 2 \pmod{4}$ and all integers $q \ge 1$, the generalized cone graph $G(p, q)$ is graceful.*

*Previously known vs. new scope in Theorem 2:* Prior third-party work established $q = 1$ for all $p \ge 3$ (Hoede and Kuiper 1978; Frucht 1979), all $q \ge 1$ for $p \equiv 0, 3 \pmod{12}$ and $p \in \{4, 7, 11, 19\}$ (Bhat-Nayak and Selvam 2003), $p \in \{5, 8\}$ (Brundage 1994/2014), and $p \in \{9, 13, 17\}$ (Zhou et al. 2019), while Lyle (2026, `10.5281/zenodo.25772289`) settled all $15 \le p \le 101$. Theorem 2 settles all remaining $p \ge 103$ across the seven open residue classes $p \equiv 1, 4, 5, 7, 8, 9, 11 \pmod{12}$ for all $q \ge 2$, and unifies every $p \ge 3, p \not\equiv 2 \pmod{4}$ in a single machine-checked proof. In particular, setting $q = 2$ together with Theorem 1 completely resolves Redl's open question on double cones listed in Gallian (Ed. 29, p. 32): the double cone $G(p, 2)$ is graceful if and only if $p \not\equiv 2 \pmod{4}$.

**Theorem 3 (All Exceptional Rim Sizes $p \ge 18$).** *For all integers $p \ge 18$ with $p \equiv 2 \pmod{4}$ and all odd integers $q \ge 1$, the generalized cone graph $G(p, q)$ is graceful. Consequently, Conjecture 2 of Zhou et al. (2019) fails at every $p \equiv 2 \pmod{4}$ with $p \ge 18$, extending the 21 finite cases of Lyle (2026, `10.5281/zenodo.25772289`) to an unconditional all-$p \ge 18$ theorem.*

**Theorem 4 (Complete Biconditional Classification for $p \ge 18$).** *For all integers $p \ge 18$ and all integers $q \ge 1$,*
$$
G(p, q) \text{ is graceful} \iff \neg\bigl(p \equiv 2 \pmod{4} \text{ and } q \text{ is even}\bigr).
$$
*Equivalently, the same biconditional holds under the canonical unordered-edge definition $\mathrm{Sym2Edge}(p, q)$.*

**Proposition 5 (Known Small Exceptional Positive Witnesses, formalized here).** *The eight generalized cone graphs $G(6, 1)$, $G(6, 3)$, $G(10, 1)$, $G(10, 3)$, $G(10, 5)$, $G(14, 1)$, $G(14, 3)$, and $G(14, 5)$ are graceful.* (Here $q = 1$ are wheel graphs, $G(6, 3)$ reproduces Brundage's labeling verbatim, and $G(10, 3), G(10, 5), G(14, 3), G(14, 5)$ reproduce Proposition 4 of Zhou et al. 2019 verbatim; see Appendix B.2.)

### 1.4 Exact Status Table for the Three Small Exceptional Rim Sizes $p \in \{6, 10, 14\}$

To maintain strict logical separation between results formally proved in our Lean 4.36.0 development and externally cited computational results from the literature, Table 2 records the exact status of $G(p, q)$ for $p \in \{6, 10, 14\}$. Odd $q$ remains open at $p = 6$ ($q \ge 37$), $p = 10$ ($q \ge 27$), and $p = 14$ ($q \ge 11$).

| Rim size $p$ | Formally proved graceful (Proposition 5, Lean 4.36.0) | Formally proved non-graceful (Theorem 1, Lean 4.36.0) | Cited computational non-graceful (Zhou et al. 2019, Prop. 5; NOT formalized here) | Remaining open cases |
|---:|---|---|---|---|
| $6$ | $q \in \{1, 3\}$ | All even $q \ge 2$ | Odd $q \in \{5, 7, \dots, 35\}$ | Odd $q \ge 37$ |
| $10$ | $q \in \{1, 3, 5\}$ | All even $q \ge 2$ | Odd $q \in \{7, 9, \dots, 25\}$ | Odd $q \ge 27$ |
| $14$ | $q \in \{1, 3, 5\}$ | All even $q \ge 2$ | $q \in \{7, 9\}$ | Odd $q \ge 11$ |

**Remark 1.4 (Sharpness of the Threshold $p = 18$).** Theorem 4 proves that $p = 18$ is sufficient for the parity obstruction to be the sole obstruction to gracefulness across all $q \ge 1$. Combined with Zhou et al.'s cited computational proof that $G(14, 7)$ is not graceful (Proposition 5 of Zhou et al. 2019), $p = 18$ is the sharp threshold for the uniform biconditional of Theorem 4. We emphasize that the negative witness $G(14, 7)$ is cited from Zhou et al. rather than reproved in our Lean development.

**Remark 1.5 (Relation to Zhou et al. Conjecture 1).** Zhou et al.'s Conjecture 1 postulated specific apex progressions for $p \not\equiv 2 \pmod{4}, p \ge 7$ (such as $a_k = (p/4)(k + 1)$ for $p \equiv 0 \pmod{4}$, and $a_0 = 1, a_k = pk + 4$ for $p \equiv 1 \pmod{4}$). Theorem 2 establishes the existence of graceful labelings for every $p \ge 3$ with $p \not\equiv 2 \pmod{4}$ and every $q \ge 1$ using linear progressions $a_0 = a$, $a_k = kp + b$ ($1 \le k \le q - 1$) with $b = 4n + b_0 \approx p/3$, without needing the specific $b = 4$ or $b = p/4$ restrictions of Conjecture 1.

---

## 2. Proof of Rosa's Parity Obstruction (Theorem 1)

**Proof of Theorem 1.** Suppose for contradiction that $p \ge 3$, $q \ge 1$, $p \equiv 2 \pmod{4}$, $q$ is even, and $f : V(G(p, q)) \to \{0, 1, \dots, m\}$ is a graceful labeling of $G(p, q)$, where $m = p(q + 1)$.

Since $|x - y| \equiv x + y \pmod{2}$ for all $x, y \in \mathbb{N}$, summing the edge weights over all $m$ edges of $G(p, q)$ gives
$$
\sum_{e \in E(G(p, q))} w_f(e)
\;\equiv\;
\sum_{i=0}^{p-1} \bigl(f(u_i) + f(u_{(i+1) \bmod p})\bigr)
+ \sum_{i=0}^{p-1} \sum_{j=0}^{q-1} \bigl(f(u_i) + f(v_j)\bigr)
\pmod{2}.
$$
The cyclic shift $i \mapsto (i + 1) \bmod p$ is a bijection on $\{0, \dots, p - 1\}$, so
$$
\sum_{i=0}^{p-1} \bigl(f(u_i) + f(u_{(i+1) \bmod p})\bigr) = 2 \sum_{i=0}^{p-1} f(u_i) \equiv 0 \pmod{2}.
$$
For the spoke edges, separating the double sum yields
$$
\sum_{i=0}^{p-1} \sum_{j=0}^{q-1} \bigl(f(u_i) + f(v_j)\bigr)
= q \sum_{i=0}^{p-1} f(u_i) + p \sum_{j=0}^{q-1} f(v_j)
\equiv 0 \pmod{2},
$$
because $q$ is even and $p \equiv 2 \pmod{4}$ is even. Hence the total edge-weight sum is even:
$$
\sum_{e \in E(G(p, q))} w_f(e) \equiv 0 \pmod{2}.
$$
On the other hand, because $w_f$ maps $E(G(p, q))$ bijectively onto $\{1, 2, \dots, m\}$, the same sum equals
$$
\sum_{d=1}^{m} d = \frac{m(m + 1)}{2}.
$$
Writing $p = 4k + 2$ and $q = 2s$, we have $m = (4k + 2)(2s + 1) = 4(2ks + k + s) + 2 \equiv 2 \pmod{4}$. Writing $m = 4r + 2$, we obtain
$$
\frac{m(m + 1)}{2} = (2r + 1)(4r + 3) \equiv 1 \pmod{2},
$$
contradicting the evenness of $\sum_{e} w_f(e)$. Therefore $G(p, q)$ is not graceful. $\square$

---

## 3. Single-Step and Paired-Step Infinite Lifting Lemmas

To prove gracefulness for infinitely many values of $q$ at a fixed rim size $p$, one reduces the infinite family in $q$ to a single finite base template. The idea of reducing all $q \ge 1$ to a single finite labeling originates with Bhat-Nayak and Selvam (2003), who introduced *special labelings* of $C_p + \overline{K}_1$ that lift to all $q \ge 1$. The specific multiset-telescoping single-step and paired-step lifting frameworks below (Lemmas 3.2 and 3.3) were introduced in Lyle (2026, `10.5281/zenodo.25772289`); here we give a self-contained exposition and formalize both lemmas completely in Lean 4.36.0, together with Lemma 3.1 (`fromWheel`) eliminating separate injectivity checks.

In both lifting schemes, we lift a finite wheel template at $q = 1$ by translating a designated subset of "high" (moving) rim vertices linearly in $q$ while keeping the complementary "low" (constant) rim vertices fixed and inserting new apex vertices in an arithmetic progression.

### 3.1 Wheel Bijectivity Implies Injectivity and Apex Exclusion

Before stating the lifting lemmas, we prove a self-contained combinatorial lemma showing that bijectivity of the wheel edge weights automatically enforces rim-label injectivity and apex exclusion, requiring no separate $O(p^2)$ injectivity check.

**Lemma 3.1 (Wheel Bijectivity Implies Injectivity and Non-Zero Spokes, `fromWheel`).** *Let $p \ge 1$ and let $R, S : \{0, \dots, p - 1\} \to \mathbb{N}$ be two sequences of length $p$ (representing the $p$ rim edge weights and $p$ spoke edge weights of a wheel). Suppose that for every $d \in \{0, 1, \dots, 2p\}$,*
$$
\bigl|\{i : R(i) = d\}\bigr| + \bigl|\{i : S(i) = d\}\bigr| = \mathbf{1}_{1 \le d \le 2p}.
$$
*Then:*
1. *$1 \le S(i) \le 2p$ for every $i \in \{0, \dots, p - 1\}$ (in particular $S(i) \neq 0$);*
2. *$S$ is injective.*

*Consequently, if $S(i) = |\mathrm{base}(i) - a|$ for some sequence $\mathrm{base} : \{0, \dots, p - 1\} \to \mathbb{N}$ and constant $a \in \mathbb{N}$, then $\mathrm{base}$ is injective and $\mathrm{base}(i) \neq a$ for all $i$.*

**Proof.** For any function $g : \{0, \dots, p - 1\} \to \mathbb{N}$, double counting gives the census identity
$$
\sum_{d=1}^{2p} \bigl|\{i : g(i) = d\}\bigr| + \bigl|\{i : g(i) \notin [1, 2p]\}\bigr| = p,
$$
because each $i$ contributes $1$ to the sum if $g(i) \in [1, 2p]$ and $1$ to the miss count otherwise. Applying the census identity to both $R$ and $S$ and adding yields
$$
\sum_{d=1}^{2p} \Bigl(\bigl|\{i : R(i) = d\}\bigr| + \bigl|\{i : S(i) = d\}\bigr|\Bigr)
+ \bigl|\{i : R(i) \notin [1, 2p]\}\bigr|
+ \bigl|\{i : S(i) \notin [1, 2p]\}\bigr| = 2p.
$$
By hypothesis each summand in the $d$-sum equals $1$, so the $d$-sum is $2p$. Therefore both miss counts vanish, proving $1 \le S(i) \le 2p$ for every $i$.

For injectivity, let $i, j \in \{0, \dots, p - 1\}$ satisfy $S(i) = S(j)$, and set $d = S(i) \in [1, 2p]$. Since $i$ is a witness that $|\{k : S(k) = d\}| \ge 1$ and the hypothesis gives $|\{k : R(k) = d\}| + |\{k : S(k) = d\}| = 1$, we obtain $|\{k : S(k) = d\}| = 1$. Thus $i$ and $j$ must be the unique element of this singleton, so $i = j$. Finally, if $S(i) = |\mathrm{base}(i) - a|$, then $\mathrm{base}(i) = \mathrm{base}(j)$ implies $S(i) = S(j)$ and hence $i = j$, while $\mathrm{base}(i) = a$ would force $S(i) = 0$, impossible. $\square$

### 3.2 Single-Step Lifting Lemma (All $q \ge 1$)

**Definition 3.2 (Single-Step Template; Lyle 2026).** Let $p \ge 3$. A *single-step template* $T = (a, b, \mathrm{tok})$ consists of integers $a, b \in [0, p - 1]$ and a cyclic sequence of tokens $\mathrm{tok}_0, \dots, \mathrm{tok}_{p-1} \in [-p, p - 1]$. For each $i \in \mathbb{Z}_p$, classify vertex $i$ as *high* (moving) if $\mathrm{tok}_i < 0$ and *low* (constant) if $\mathrm{tok}_i \ge 0$, and define its $q = 1$ base label by
$$
\mathrm{base}_i = \begin{cases} \mathrm{tok}_i \in [0, p - 1] & \text{if } \mathrm{tok}_i \ge 0 \text{ (low)}, \\ 2p + 1 + \mathrm{tok}_i \in [p + 1, 2p] & \text{if } \mathrm{tok}_i < 0 \text{ (high)}. \end{cases}
$$
Partition the $2p$ edges of the base wheel $G(p, 1)$ (with rim labels $\mathrm{base}_i$ and apex label $a$) into two multisets of edge weights:
- $F$: weights of *fixed* wheel edges, namely rim edges $\{u_i, u_{i+1}\}$ with like endpoint types (low-low or high-high) and spokes $\{u_i, v_0\}$ from low rim vertices to $a$;
- $M$: weights of *moving* wheel edges, namely mixed rim edges (low-high or high-low) and spokes from high rim vertices to $a$.

Define the $p$-element *seed multiset* $B$ (the spoke weights to the first extra apex $p + b$ at $q = 2$) by
$$
\mathrm{seed}_i = \begin{cases} p + b - \mathrm{base}_i & \text{if } i \text{ is low}, \\ \mathrm{base}_i - b & \text{if } i \text{ is high}, \end{cases}
\qquad
B = \{\!\!\{ \mathrm{seed}_i : 0 \le i < p \}\!\!\}.
$$
The template $T$ is *valid* if it satisfies:
1. **(Wheel identity)** $F + M = [1, 2p]$ as multisets (equivalently, $\mathrm{cnt}_F(d) + \mathrm{cnt}_M(d) = \mathbf{1}_{1 \le d \le 2p}$ for all $d \in [0, 2p]$).
2. **(Single-step identity)** $B + (M + p) = M + [2p + 1, 3p]$ as multisets (equivalently, for all $d \in [0, 3p]$, $\mathrm{cnt}_B(d) + \mathrm{cnt}_M(d - p)\mathbf{1}_{d \ge p} = \mathrm{cnt}_M(d) + \mathbf{1}_{2p + 1 \le d \le 3p}$).

Note that by Lemma 3.1, condition (1) automatically implies that $\mathrm{base}_0, \dots, \mathrm{base}_{p-1}$ are pairwise distinct and distinct from $a$.

**Lemma 3.2 (Single-Step Infinite Lifting; Lyle 2026, formalized here).** *If $p \ge 3$ admits a valid single-step template $T = (a, b, \mathrm{tok})$, then $G(p, q)$ is graceful for every integer $q \ge 1$.*

**Proof.** Fix any integer $q \ge 1$, set $t = q - 1 \ge 0$ and $m = p(q + 1) = 2p + pt$. Define the vertex labeling $f_q : V(G(p, q)) \to \{0, \dots, m\}$ by
$$
f_q(u_i) = \begin{cases} \mathrm{base}_i & \text{if } i \text{ is low}, \\ \mathrm{base}_i + pt & \text{if } i \text{ is high}, \end{cases}
\qquad
f_q(v_0) = a,
\qquad
f_q(v_k) = kp + b \quad (1 \le k \le t).
$$

**Range and Injectivity.** Low rim labels and $f_q(v_0) = a$ lie in $[0, p - 1]$. For $1 \le k \le t$, interior apex labels $kp + b$ lie in $[p + b, tp + b] \subseteq [p, tp + p - 1]$ and are strictly increasing in $k$. High rim labels $\mathrm{base}_i + pt$ lie in $[p(t + 1) + 1, p(t + 2)] = [pq + 1, m]$. Thus the three bands satisfy
$$
[0, p - 1] \;<\; [p, pq - 1] \;<\; [pq + 1, m],
$$
so all vertex labels lie in $[0, m]$ and distinct bands cannot collide. Within the low band, $\mathrm{base}_i$ are pairwise distinct and distinct from $a$ by Lemma 3.1; within the high band, translation by $pt$ preserves injectivity of $\mathrm{base}_i$. Thus $f_q$ is injective.

**Exact Edge-Weight Multiset.** We classify every edge of $G(p, q)$:
- *Fixed wheel edges* (same-type rim edges and low spokes to $v_0$): either neither endpoint shifts or both endpoints shift by $+pt$, so their weights equal $F$.
- *Moving wheel edges* (mixed rim edges and high spokes to $v_0$): since every high base label satisfies $\mathrm{base}_i \ge p + 1 > p - 1 \ge \mathrm{base}_{i'}, a$, the high endpoint is strictly larger than the low endpoint at $q = 1$, and shifting the high endpoint by $+pt$ increases each weight by $+pt$. Their multiset is $M + pt$.
- *Extra spokes* $\{u_i, v_k\}$ for $1 \le k \le t$:
  - If $i$ is low, $f_q(v_k) = kp + b > \mathrm{base}_i$, so
    $$
    |f_q(v_k) - f_q(u_i)| = (kp + b) - \mathrm{base}_i = (p + b - \mathrm{base}_i) + (k - 1)p = \mathrm{seed}_i + (k - 1)p.
    $$
    As $k$ runs over $1, \dots, t$, $j = k - 1$ runs over $0, \dots, t - 1$.
  - If $i$ is high, $f_q(u_i) = \mathrm{base}_i + pt > kp + b$, so
    $$
    |f_q(u_i) - f_q(v_k)| = (\mathrm{base}_i + pt) - (kp + b) = (\mathrm{base}_i - b) + (t - k)p = \mathrm{seed}_i + (t - k)p.
    $$
    Reversing the index via $j = t - k$, as $k$ runs over $1, \dots, t$, $j$ again runs over $0, \dots, t - 1$.

Combining both types, the total multiset of edge weights of $f_q$ is
$$
W(t) = F + (M + pt) + \sum_{j=0}^{t-1} (B + jp).
$$
We prove by induction on $t \ge 0$ that $W(t) = [1, 2p + pt]$ as multisets. For $t = 0$, the extra-spoke sum is empty and $W(0) = F + M = [1, 2p]$ by the wheel identity. Assuming $W(t) = [1, 2p + pt]$, note that translating the single-step identity $B + (M + p) = M + [2p + 1, 3p]$ by $+pt$ gives
$$
(B + pt) + (M + p(t + 1)) = (M + pt) + [2p + pt + 1, 2p + p(t + 1)].
$$
Therefore
$$
W(t + 1) + (M + pt)
= W(t) + (B + pt) + (M + p(t + 1))
= [1, 2p + pt] + (M + pt) + [2p + pt + 1, 2p + p(t + 1)].
$$
Canceling the finite multiset $M + pt$ from both sides yields $W(t + 1) = [1, 2p + p(t + 1)] = [1, m]$. Hence $f_q$ is a graceful labeling of $G(p, q)$. $\square$

**Remark 3.3 (Contiguous Specialization vs. General Step Identity).** All 9 infinite affine single-step families in Section 4 satisfy the stronger *contiguous-interval* identities
$$
F = [1, p - b], \qquad M = [p - b + 1, 2p], \qquad B = [p - b + 1, 2p - b],
$$
which immediately imply both $F + M = [1, 2p]$ and $B + (M + p) = [p - b + 1, 2p - b] + [2p - b + 1, 3p] = [p - b + 1, 3p] = M + [2p + 1, 3p]$. However, among our 24 finite single-step certificates in Appendix B.1, only 6 ($p \in \{3, 4, 5, 8, 9, 11\}$) are contiguous, while the remaining 18 ($p = 7$ and $12 \le p \le 37$) have non-contiguous $F$ and $M$ and genuinely require the general step identity of Definition 3.2.

### 3.3 Paired-Step Lifting Lemma (All Odd $q \ge 1$)

When $p \equiv 2 \pmod{4}$, Theorem 1 forbids even $q$, so no single-step lift from $q$ to $q + 1$ can exist. Instead, we lift in pairs of apices from $q = 2t + 1$ to $q + 2 = 2(t + 1) + 1$ with stride $w = 2p$.

**Definition 3.4 (Paired-Step Template; Lyle 2026).** Let $p \ge 6$ with $p \equiv 2 \pmod{4}$, and set $w = 2p$. A *paired-step template* $T = (b, c, \mathrm{tok})$ (with fixed base apex $a = 0$) consists of integers $0 < b < c < w$ and a cyclic sequence of tokens $\mathrm{tok}_0, \dots, \mathrm{tok}_{p-1}$. Classify vertex $i$ as *high* if $\mathrm{tok}_i < 0$ and *low* if $\mathrm{tok}_i \ge 0$, and define its $t = 0$ ($q = 1$) base label by
$$
\mathrm{base}_i = \begin{cases} \mathrm{tok}_i & \text{if } \mathrm{tok}_i \ge 0 \text{ (low)}, \\ w + 1 + \mathrm{tok}_i & \text{if } \mathrm{tok}_i < 0 \text{ (high)}. \end{cases}
$$
Partition the $w = 2p$ edge weights of the base wheel $G(p, 1)$ (with rim labels $\mathrm{base}_i$ and apex label $a = 0$) into:
- $F$: weights of same-type rim edges and low spokes $|\mathrm{base}_i - 0| = \mathrm{base}_i$;
- $R$: weights of mixed rim edges and high spokes $|\mathrm{base}_i - 0| = \mathrm{base}_i$.

Define the $2p$-element *paired seed multiset* $B$ (the spoke weights to the first extra apex pair $(b, c)$ at $t = 1$, i.e. $q = 3$) by
$$
\mathrm{seed}_{u, i} = \begin{cases} u - \mathrm{base}_i & \text{if } i \text{ is low}, \\ w + \mathrm{base}_i - u & \text{if } i \text{ is high}, \end{cases}
\qquad
B = \{\!\!\{ \mathrm{seed}_{b, i} : 0 \le i < p \}\!\!\} + \{\!\!\{ \mathrm{seed}_{c, i} : 0 \le i < p \}\!\!\}.
$$
The template $T$ is *valid* if it satisfies:
1. **(Parameter bounds)** $0 < b < c < w$.
2. **(Base bounds)** Every low vertex satisfies $0 < \mathrm{base}_i < b$, and every high vertex satisfies $1 \le \mathrm{base}_i \le w$ (which together with $c < w$ automatically implies $c < w + \mathrm{base}_i$).
3. **(Edge-by-edge mixed-edge sign, `hmixed_sign`)** On every mixed rim edge $\{u_i, u_{(i+1) \bmod p}\}\,$, the high endpoint strictly exceeds the low endpoint: $\mathrm{base}_{\mathrm{low}} < \mathrm{base}_{\mathrm{high}}$.
4. **(Wheel identity)** $F + R = [1, w]$ as multisets.
5. **(Paired seed identity)** $B = R + (F + w)$ as multisets.

Unlike the single-step case, high base labels in a paired template are permitted to fall below $b$ (and even below the maximum low base label, as actually occurs in family $(16, 10)$ in Section 4.4). Consequently, condition (3) cannot be deduced from global band separation and must be checked edge-by-edge. By Lemma 3.1 (with $a = 0$), condition (4) still implies that $\mathrm{base}_0, \dots, \mathrm{base}_{p-1}$ are pairwise distinct and nonzero.

**Lemma 3.3 (Paired-Step Infinite Lifting; Lyle 2026, formalized here).** *If $p \ge 6$ with $p \equiv 2 \pmod{4}$ admits a valid paired-step template $T = (b, c, \mathrm{tok})$, then $G(p, 2t + 1)$ is graceful for every integer $t \ge 0$ (i.e., $G(p, q)$ is graceful for every odd $q \ge 1$).*

**Proof.** Fix $t \ge 0$, set $q = 2t + 1$, $w = 2p$, and $m = p(q + 1) = w(t + 1)$. Define $f_t : V(G(p, 2t + 1)) \to \{0, \dots, m\}$ by
$$
f_t(u_i) = \begin{cases} \mathrm{base}_i & \text{if } i \text{ is low}, \\ \mathrm{base}_i + wt & \text{if } i \text{ is high}, \end{cases}
\qquad
f_t(v_0) = 0,
\qquad
f_t(v_{2j+1}) = b + wj,\quad f_t(v_{2j+2}) = c + wj \quad (0 \le j < t).
$$

**Range and Injectivity.** All labels lie in $[0, m]$. If $t = 0$, there are no interior apices, $f_0(v_0) = 0$, and $f_0(u_i) = \mathrm{base}_i \ge 1$ are pairwise distinct by Lemma 3.1. If $t \ge 1$:
- $f_t(v_0) = 0$;
- low rim labels satisfy $0 < \mathrm{base}_i < b$;
- interior apices satisfy $b \le b + wj < c + wj < b + w(j + 1) \le c + w(t - 1)$ (distinct because $0 < b < c < w$);
- high rim labels satisfy $f_t(u_i) = \mathrm{base}_i + wt = w(t - 1) + (w + \mathrm{base}_i) > w(t - 1) + c$, because $c < w < w + 1 \le w + \mathrm{base}_i$.

Hence the four sets $\{0\}$, low rim labels, interior apices, and high rim labels lie in strictly separated intervals, and injectivity within the low and high rim bands follows from Lemma 3.1.

**Exact Edge-Weight Multiset.** Consider each edge class:
- *Fixed wheel edges* contribute $F$.
- *Moving wheel edges*: on every mixed rim edge, $\mathrm{base}_{\mathrm{high}} > \mathrm{base}_{\mathrm{low}}$ by `hmixed_sign`, and on every high spoke to $v_0 = 0$, $\mathrm{base}_{\mathrm{high}} \ge 1 > 0$. Adding $+wt$ to high vertices adds $+wt$ to every moving wheel edge weight, giving $R + wt$.
- *Extra spokes* $\{u_i, v_{2j+1}\}$ and $\{u_i, v_{2j+2}\}$ for $0 \le j < t$ and $u \in \{b, c\}$:
  - If $i$ is low, $u + wj \ge b > \mathrm{base}_i$, so $|(u + wj) - \mathrm{base}_i| = (u - \mathrm{base}_i) + wj = \mathrm{seed}_{u, i} + wj$.
  - If $i$ is high, $\mathrm{base}_i + wt > u + wj$, so
    $$
    |(\mathrm{base}_i + wt) - (u + wj)| = (w + \mathrm{base}_i - u) + w(t - 1 - j) = \mathrm{seed}_{u, i} + w(t - 1 - j).
    $$
    Reversing the index via $j' = t - 1 - j \in \{0, \dots, t - 1\}$, both types together contribute $\sum_{j=0}^{t-1} (B + wj)$.

Substituting the paired seed identity $B = R + (F + w)$ directly into the total edge-weight multiset $W(t)$ gives
$$
\begin{aligned}
W(t)
&= F + (R + wt) + \sum_{j=0}^{t-1} \bigl((R + wj) + (F + w(j + 1))\bigr) \\
&= \sum_{j=0}^{t} (F + wj) + \sum_{j=0}^{t} (R + wj)
= \sum_{j=0}^{t} \bigl((F + R) + wj\bigr)
= \sum_{j=0}^{t} \bigl([1, w] + wj\bigr)
= [1, w(t + 1)] = [1, m].
\end{aligned}
$$
This holds for $t = 0$ as well (empty sum). Therefore $f_t$ is a graceful labeling of $G(p, 2t + 1)$. $\square$

---

## 4. Closed-Form Piecewise-Affine Alternating-Path Constructions and Symbolic Proof

### 4.1 The 13 Closed-Form Affine Families

To cover all sufficiently large rim sizes $p$, we construct 13 explicit piecewise-affine families indexed by $(D, p \bmod D)$, where $D = 12$ covers the 9 non-exceptional residue classes modulo $12$ ($p \not\equiv 2 \pmod{4}$) and $D = 16$ covers the 4 exceptional residue classes modulo $16$ ($p \equiv 2 \pmod{4}$). For each family, write
$$
p = Dn + r, \qquad n = \frac{p - r}{D} \ge 1.
$$
The apex parameters are affine in $n$:
- For $D = 12$ (single-step): $a \in \{0, 1\}$ is constant and $b = 4n + b_0$.
- For $D = 16$ (paired-step): $a = 0$, $b = 18n + b_0$, and $c = b + p/2 = 26n + b_0 + r/2$.

Table 3 lists all 13 families, their exact structural counts, and their first covered rim size $p_1 = D + r$ (at $n = 1$). Across all 13 families there are **466 blocks** in total (378 singleton blocks and 88 alternating-path blocks).

| $D$ | $p \bmod D$ | $r$ | $a$ | $b_0$ | First $p$ ($n=1$) | Total blocks | Paths ($D/2$) | $F$ pieces | $R$ pieces | $B$ pieces |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 0 | 24 | 0 | 9 | 36 | 30 | 6 | 23 | 49 | 36 |
| 12 | 1 | 37 | 1 | 14 | 49 | 43 | 6 | 31 | 67 | 49 |
| 12 | 3 | 27 | 0 | 10 | 39 | 33 | 6 | 25 | 53 | 39 |
| 12 | 4 | 28 | 1 | 11 | 40 | 34 | 6 | 25 | 55 | 40 |
| 12 | 5 | 29 | 0 | 11 | 41 | 35 | 6 | 26 | 56 | 41 |
| 12 | 7 | 31 | 0 | 12 | 43 | 37 | 6 | 27 | 59 | 43 |
| 12 | 8 | 32 | 0 | 12 | 44 | 38 | 6 | 28 | 60 | 44 |
| 12 | 9 | 21 | 1 | 8 | 33 | 27 | 6 | 21 | 45 | 33 |
| 12 | 11 | 23 | 1 | 9 | 35 | 29 | 6 | 22 | 48 | 35 |
| 16 | 2 | 34 | 0 | 39 | 50 | 42 | 8 | 36 | 64 | 100 |
| 16 | 6 | 38 | 0 | 43 | 54 | 46 | 8 | 40 | 68 | 108 |
| 16 | 10 | 26 | 0 | 30 | 42 | 34 | 8 | 30 | 54 | 84 |
| 16 | 14 | 30 | 0 | 34 | 46 | 38 | 8 | 34 | 58 | 92 |

For all 9 single-step families, the wheel and seed multisets reduce to exact contiguous intervals:
$$
F = [1, p - b], \qquad M = [p - b + 1, 2p], \qquad B = [p - b + 1, 2p - b].
$$
For the 4 paired-step families, the reduced multiset $F$ is given in Table 4, with $R = [1, 2p] \setminus F$ and $B = R \cup (F + 2p)$.

| $r$ ($D = 16$) | Reduced wheel fixed-weight set $F$ |
|---:|---|
| 34 | $[1, 10n + 19] \cup \{10n + 21\} \cup [12n + 26, 14n + 29]$ |
| 38 | $[1, 10n + 23] \cup \{10n + 25, 12n + 29\} \cup [12n + 31, 14n + 33]$ |
| 26 | $[1, 6n + 9] \cup [6n + 11, 10n + 14] \cup \{10n + 16\} \cup [12n + 19, 14n + 22]$ |
| 30 | $[1, 10n + 18] \cup [12n + 23, 14n + 26]$ |

### 4.2 Exact Cutoff Coverage Across All $p \ge 3$

Every $p \ge 39$ satisfies $n = (p - r)/D \ge 1$ in its unique residue row (in fact $p \in \{33, 35, 36\}$ also have $n = 1$). Table 5 partitions all admissible rim sizes $p \ge 3$ ($p \notin \{6, 10, 14\}$) into the 30 finite lifting certificates (Appendix B.1) and the 13 infinite affine families (Appendix A).

| $p \bmod 4$ | Finite lifting certificates ($n \le 0$, Appendix B.1) | Count | Infinite affine coverage ($n \ge 1$, Appendix A) |
|---:|---|---:|---|
| $0$ | $4, 8, 12, 16, 20, 24, 28, 32$ | 8 | All $p \ge 36$ ($p \equiv 0 \pmod{12}$ from $36$; $4 \bmod 12$ from $40$; $8 \bmod 12$ from $44$) |
| $1$ | $5, 9, 13, 17, 21, 25, 29, 37$ | 8 | $p = 33$ and all $p \ge 41$ ($9 \bmod 12$ from $33$; $5 \bmod 12$ from $41$; $1 \bmod 12$ from $49$) |
| $3$ | $3, 7, 11, 15, 19, 23, 27, 31$ | 8 | All $p \ge 35$ ($11 \bmod 12$ from $35$; $3 \bmod 12$ from $39$; $7 \bmod 12$ from $43$) |
| $2$ ($p \ge 18$) | $18, 22, 26, 30, 34, 38$ | 6 | All $p \ge 42$ ($10 \bmod 16$ from $42$; $14 \bmod 16$ from $46$; $2 \bmod 16$ from $50$; $6 \bmod 16$ from $54$) |

Thus 24 finite single-step certificates plus 9 affine single-step families cover **every** $p \ge 3$ with $p \not\equiv 2 \pmod{4}$ (Theorem 2), and 6 finite paired-step certificates plus 4 affine paired-step families cover **every** $p \ge 18$ with $p \equiv 2 \pmod{4}$ (Theorem 3).

### 4.3 Block Semantics and $O(1)$ Piecewise-Affine Evaluation

Each row in Appendix A specifies a cyclic list of blocks of two kinds, encoded in *signed base notation*:
- **Singleton block** $(s, h)$: emits the single signed integer $z = sn + h$ (length $1$).
- **Alternating-path block** $(s, h, d, u, v, e)$: emits $2n$ signed integers in alternating pairs
  $$
  z_{2j} = sn + h + dj, \qquad z_{2j+1} = un + v + ej \qquad (j = 0, 1, \dots, n - 1).
  $$
A signed integer $z \ge 0$ denotes a **low** (constant) rim vertex with base label $x = z$ and verifier token $\mathrm{tok} = z$. A signed integer $z < 0$ denotes a **high** (moving) rim vertex with $q = 1$ base label $y = -z$, verifier token $\mathrm{tok} = y - 2p - 1$, and final label $y + m - 2p$.

Because every row contains $r$ singletons and $D/2$ alternating paths, the total length is $r + (D/2)(2n) = Dn + r = p$. To evaluate the $i$-th rim vertex directly in $O(1)$ arithmetic operations (at most 46 block comparisons), locate the unique block containing index $i$ by subtracting preceding block lengths ($1$ or $2n$); inside an alternating path at local offset $\ell \in [0, 2n - 1]$, set $j = \lfloor \ell / 2 \rfloor$ and evaluate the even or odd affine expression according to $\ell \bmod 2$. No recursion or prior vertex labels are needed.

**Example 4.1 (First Alternating Path of $D = 12, r = 24$).** In row $(12, 0)$ ($p = 12n + 24, a = 0, b = 4n + 9$), the first alternating block is $(-22, -43, 1, -22, -46, -1)$, preceded by singleton $(6, 13)$ and followed by singleton $(-21, -43)$. Both sides are negative for all $n \ge 1$, so negating gives decoded high base streams
$$
X(j) = (22n + 43) - j \in [21n + 44, 22n + 43], \qquad
Y(j) = (22n + 46) + j \in [22n + 46, 23n + 45]
$$
with opposite unit steps $d_X = -1, d_Y = +1$. The $2n - 1$ internal edges have signed differences $Y(j) - X(j) = 3 + 2j$ and $Y(j) - X(j + 1) = 4 + 2j$, forming the exact contiguous fixed-edge interval $[3, 2n + 1] \subseteq F$. The joining edge from $(6, 13)$ to $X(0) = 22n + 43$ is mixed and contributes the singleton $16n + 30 \in M$; the joining edge from $Y(n - 1) = 23n + 45$ to the next high singleton $21n + 43$ is fixed and contributes $2n + 2 \in F$.

### 4.4 Hardened Symbolic Interval-Cancellation Proof

We prove that every one of the 13 families yields a valid `SingleTemplate` (for $D = 12$) or `PairedTemplate` (for $D = 16$) for **all integers $n \ge 1$** via a finite, exact calculation over affine integer expressions $\mathrm{Lin} = \{(s, c) \in \mathbb{Z}^2\}$ representing $e(n) = sn + c$, without numerical sampling. The symbolic checker enforces four explicit soundness invariants (Invariants 1-4 below).

**Rule 1 (Exact Affine Dominance on $n \ge 1$).** For $x = (s_x, c_x)$ and $y = (s_y, c_y)$ in $\mathrm{Lin}$, define $\mathrm{leAll}(x, y)$ by
$$
s_x \le s_y \;\wedge\; s_x + c_x \le s_y + c_y.
$$
Because $y(n) - x(n) = (s_y - s_x)(n - 1) + \bigl((s_y + c_y) - (s_x + c_x)\bigr)$, we have $\mathrm{leAll}(x, y) \iff \forall n \in \mathbb{Z}_{\ge 1},\; x(n) \le y(n)$. Strict inequality $\mathrm{ltAll}(x, y) \iff \forall n \ge 1,\; x(n) < y(n)$ is $\mathrm{leAll}(x + (0, 1), y)$. Two affine expressions are ordered only if one dominates the other for all $n \ge 1$; crossing pairs are rejected.

**Invariant 1 (Explicit Structural and Arithmetic Preconditions).** Before compiling blocks, the checker explicitly verifies:
- For single-step families: $D = 12$, $r \bmod 4 \neq 2$, $\mathrm{leAll}((0, 3), p)$, $\mathrm{ltAll}((0, a), p)$, $\mathrm{leAll}((0, 0), b)$, $\mathrm{ltAll}(b, p)$, and exact block-width identity $\mathrm{width}(\mathrm{blocks}) = (D, r)$.
- For paired-step families: $D = 16$, $r \bmod 4 = 2$, $r \bmod 2 = 0$, $a = 0$, $\mathrm{leAll}((0, 6), p)$, $\mathrm{ltAll}((0, 0), b)$, $\mathrm{ltAll}(b, c)$, $\mathrm{ltAll}(c, 2p)$, and $\mathrm{width}(\mathrm{blocks}) = (D, r)$.

**Invariant 2 (Explicit Two-Endpoint Sign Uniformity).** For every singleton $(s, h)$ (with $z_0 = z_{n-1} = (s, h)$) and every side $(s, h, d)$ of an alternating path (with $d \in \{-1, +1\}$, $z_0 = (s, h)$, and $z_{n-1} = (s + d, h - d)$), the checker explicitly tests **both** endpoints $z_0$ and $z_{n-1}$:
- High branch requires $\mathrm{ltAll}(z_0, 0) \wedge \mathrm{ltAll}(z_{n-1}, 0)$ (negating both endpoints and the step $d$);
- Low branch requires $\mathrm{leAll}(0, z_0) \wedge \mathrm{leAll}(0, z_{n-1})$.

Any stream that crosses zero between $j = 0$ and $j = n - 1$ is rejected immediately rather than relying on downstream range assertions. In the decoded Lean representation (`Block`), each vertex carries its Boolean high flag explicitly and `signOK` checks both `r.x` and `r.last` before any downstream bound is used.

**Rule 2 (Vertex, Spoke, and Seed Intervals).** Each decoded side runs monotonically with unit step ($|d_{\mathrm{dec}}| = 1$ for paths, $0$ for singletons) through the inclusive interval $[\ell, h] = [\min(x_0, x_{n-1}), \max(x_0, x_{n-1})]$ of length $n$ (or $1$).
- *Single-step ($D = 12$):* High vertices satisfy $p + 1 \le \ell \le h \le 2p$, contribute spoke interval $[\ell - a, h - a]$ to $M$, and seed interval $[\ell - b, h - b]$ to $B$. Low vertices satisfy $0 \le \ell \le h \le p - 1$, must avoid $a$ strictly ($\ell > a$ giving $[\ell - a, h - a] \subseteq F$, or $h < a$ giving $[a - h, a - \ell] \subseteq F$, actively exercised at $a = 1$ by $(0, 0)$ in four families), and contribute seed interval $[p + b - h, p + b - \ell]$ to $B$.
- *Paired-step ($D = 16$):* High vertices satisfy $1 \le \ell \le h \le 2p$, contribute $[\ell, h]$ to $R$, and for each $u \in \{b, c\}$ contribute $[2p + \ell - u, 2p + h - u]$ to $B$. Low vertices satisfy $1 \le \ell \le h \le b - 1$, contribute $[\ell, h]$ to $F$, and for each $u \in \{b, c\}$ contribute $[u - h, u - \ell]$ to $B$.

**Invariant 3 (Unified Shared Block AST).** Both the Lean formalization (`Blocks.lean`, `Checker.lean`, `AffineFamily.lean`) and `verification/reproduce_all.py` evaluate templates and run the symbolic checker on the **same** `Family` / `Block` AST. In Lean, `as_list` and `count_runs` prove directly that the finite rim-vertex and cyclic rim-edge counts of `single u n` and `paired u n` equal the interval tallies of the compiled runs.

**Rule 3 and Invariant 4 (Internal Path Edges, Cyclic Joins, and Edge-by-Edge `hmixed_sign`).** Inside an alternating path with decoded opposite unit steps $d_X \in \{-1, +1\}$ and $d_Y = -d_X$, write $D_0 = Y(0) - X(0)$. The $2n - 1$ internal edges are:
- even edges ($k = 2j$, $0 \le j \le n - 1$): $Y(j) - X(j) = D_0 - 2 d_X j = D_0 - d_X k$;
- odd edges ($k = 2j + 1$, $0 \le j \le n - 2$): $Y(j) - X(j + 1) = D_0 - d_X(2j + 1) = D_0 - d_X k$.

Hence the signed differences form a unit-step run of length $2n - 1$ from $D_0$ to $D_{2n-2} = D_0 - 2 d_X (n - 1)$ (a singleton at $n = 1$). Both $D_0$ and $D_{2n-2}$ must have the same strict sign for all $n \ge 1$; taking absolute values yields a single interval in $F$ (like endpoint types) or $M / R$ (unlike endpoint types). Each inter-block join from the last vertex of block $k$ to the first vertex of block $(k + 1) \bmod L$ (including cyclic wrap-around) contributes one singleton interval after the same strict-sign test.

Crucially, in paired family $(16, 10)$ ($p = 16n + 26$), the low singleton $(12, 20)$ gives base value $12n + 20$ while the high path $(-11, -19, -1, -11, -17, 1)$ reaches down to base value $10n + 18$. Thus
$$
\min(\text{high base}) = 10n + 18 \;<\; 12n + 20 = \max(\text{low base}) \qquad (\forall\, n \ge 1),
$$
so the low and high base bands **strictly overlap** for every $n \ge 1$. Therefore `hmixed_sign` cannot be proved by global band separation; instead, the checker verifies `high > low` **edge-by-edge** on every mixed internal path edge, every mixed inter-block join, and the cyclic closing edge (via `Kind.oriented` in `Runs.lean`).

**Rule 4 (Pointwise Interval-Boundary Cancellation).** Let $\mathcal{X} = \{[\ell_i, h_i]\}$ and $\mathcal{Y} = \{[\ell'_j, h'_j]\}$ be two finite lists of affine intervals such that $\mathrm{leAll}(\ell, h)$ holds for every interval in $\mathcal{X}$ and $\mathcal{Y}$. For any $n \ge 1$ and $d \in \mathbb{Z}$, each interval indicator satisfies the exact pointwise identity
$$
\mathbf{1}_{\ell(n) \le d \le h(n)} = \mathbf{1}_{\ell(n) \le d} - \mathbf{1}_{h(n) + 1 \le d}.
$$
Summing over $\mathcal{X}$ and $\mathcal{Y}$ and moving negative terms to the opposite side yields the **event-balance criterion**: define the multiset of affine boundary events $\mathrm{events}(\mathcal{X}, \mathcal{Y}) = \{\!\!\{ \ell : [\ell, h] \in \mathcal{X} \}\!\!\} + \{\!\!\{ h + (0, 1) : [\ell, h] \in \mathcal{Y} \}\!\!\}$. If $\mathrm{events}(\mathcal{X}, \mathcal{Y})$ and $\mathrm{events}(\mathcal{Y}, \mathcal{X})$ are identical multisets of formal pairs in $\mathrm{Lin}$ (certified by sorting both lists lexicographically on $(s, c)$ and testing list equality), then for **every** $n \ge 1$ and **every** $d \in \mathbb{Z}$,
$$
\sum_{[\ell, h] \in \mathcal{X}} \mathbf{1}_{\ell(n) \le d \le h(n)} = \sum_{[\ell', h'] \in \mathcal{Y}} \mathbf{1}_{\ell'(n) \le d \le h'(n)}.
$$
Equivalently, assigning weight $+1$ at $\ell$ and $-1$ at $h + (0, 1)$ cancels identical formal pairs identically for all $n \ge 1$ (even when distinct affine keys coincide at $n = 1$). Applying this criterion verifies:
- Wheel identity: $\mathrm{balance}(F + R,\; [(1, 2p)])$ for all 13 families;
- Single-step identity ($D = 12$): $\mathrm{balance}(B + (M + p),\; M + [(2p + 1, 3p)])$ for all 9 single families;
- Paired-step identity ($D = 16$): $\mathrm{balance}(B,\; R + (F + 2p))$ for all 4 paired families.

Combining this with Lemma 3.1 (`fromWheel`) establishes `SingleTemplate.Valid` for all 9 single families and `PairedTemplate.Valid` for all 4 paired families for every $n \ge 1$. Together with Lemmas 3.2 and 3.3 and the 30 finite certificates of Appendix B.1, this completes the proofs of Theorems 2, 3, and 4. $\square$

---

## 5. Lean 4.36.0 Machine-Checked Formalization

The entire mathematical argument of Sections 1-4 is formalized and machine-checked in Lean 4.36.0 (`leanprover/lean4:v4.36.0`) in `lean/` using **only the Lean 4 standard library** (zero Mathlib, zero external Lake dependencies). To our knowledge, this is the first formal Lean 4 proof of generalized cone graph gracefulness.

### 5.1 Module Architecture and Theorem Inventory

Table 6 summarizes the 13 library modules (`lean/ConeGraceful.lean` plus 12 modules under `lean/ConeGraceful/`) and the standalone axiom-audit script `lean/AxiomsCheck.lean` (14 `.lean` files total). `ConeGraceful.lean` imports `ConeGraceful.MainTheorem` only, so `lake --wfail build` produces zero warnings, zero errors, and zero diagnostic output, while `lake env lean AxiomsCheck.lean` audits all 212 named theorems standalone.

| Module | Lines | Theorems | Role in Formalization |
|---|---:|---:|---|
| `ConeGraceful/Defs.lean` | 357 | 16 | `Vertex`, `ConeAdj`, `Sym2`, `Sym2Edge`, `Edge`, bijections `Edge.toSym2_bijective` & `Edge.toFin_bijective`, `IsGraceful`, `IsGracefulUnordered`, `graceful_iff_unordered`. |
| `ConeGraceful/Parity.lean` | 417 | 18 | Finite summation algebra, bijection invariance `sumNat_bij`, cyclic shift, proof of `not_graceful_of_mod4_eq2_even` (Theorem 1). |
| `ConeGraceful/Lifting.lean` | 1,465 | 41 | `SingleTemplate`, `PairedTemplate`, `single_step_lifting` (Lemma 3.2), `paired_step_lifting` (Lemma 3.3), `Packed.census`, `Packed.wheel_inj`, `fromWheel` (Lemma 3.1). |
| `ConeGraceful/Fast.lean` | 212 | 13 | Base-256 packed histogram checker (`Packed.Digit`, `hist`, `band`), soundness theorems `checkSingleFast_sound` and `checkPairedFast_sound`. |
| `ConeGraceful/SmallCases.lean` | 172 | 39 | 30 finite lifting validity proofs (`ok3`..`ok38`), `Small.direct_sound`, and 8 small exceptional positive witnesses (`direct6_1`..`direct14_5`). |
| `ConeGraceful/Bridge.lean` | 140 | 7 | `Lin`, `Band`, `leAll_sound`, structurally recursive `mix` & `sortN` with `mix_perm` & `sortN_perm`, `interval_identity`, `balance_sound`, `count_ofFn`, `cycle_ofFn`. |
| `ConeGraceful/Blocks.lean` | 172 | 12 | Unified `Block` AST (`one`, `alt`), `expand`, `compile`, `Test`, `measure_path`, `measure_block`, `measure_chain`. |
| `ConeGraceful/Runs.lean` | 241 | 13 | `Run`, `walk_count`, `image_score`, `Family`, `signOK`, `Run.check`, `run_safe`, `wheel_score`, `seed_score`. |
| `ConeGraceful/Checker.lean` | 159 | 12 | `width`, `expand_length`, `equalBands_sound`, `Family.pre`, `Family.delta`, `checkFamily`, `as_list`, `count_runs`, `count_bad`, `count_wheel`, `count_seeds`. |
| `ConeGraceful/AffineFamily.lean` | 292 | 20 | `single`, `paired`, `single_params`, `paired_params`, `safe_vertex`, `safe_edge`, `decode_high`, `decode_base`, `single_sound`, `paired_sound`. |
| `ConeGraceful/Families.lean` | 523 | 13 | All 13 closed-form `Family` definitions (`f12r0`..`f16r14`, 466 blocks) and 13 kernel proofs `f12r0_ok`..`f16r14_ok` (`by decide +kernel`). |
| `ConeGraceful/MainTheorem.lean` | 172 | 8 | Public dispatch and all main theorems (Table 7). |
| `ConeGraceful.lean` (root library) | 1 | 0 | Root library export (`import ConeGraceful.MainTheorem`). |
| `AxiomsCheck.lean` (standalone audit) | 214 | 0 | Standalone `#print axioms` audit covering all 212 named theorems. |
| **Total (14 `.lean` files)** | **4,537** | **212** | **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`.** |

### 5.2 Exact Mapping from Paper Results to `MainTheorem.lean`

| Paper Result | `ConeGraceful/MainTheorem.lean` Declaration | Signature Summary |
|---|---|---|
| Theorem 1 (Parity Obstruction) | `ConeGraceful.parity_obstruction` | `(p q : Nat) (hp : p >= 3) (hq : q >= 1) (hp2 : p % 4 = 2) (hq2 : q % 2 = 0) : ¬ IsGraceful p q` |
| Theorem 2 (All $p \not\equiv 2 \pmod{4}$) | `ConeGraceful.graceful_non_exceptional` | `(p q : Nat) (hp : p >= 3) (hmod : p % 4 != 2) (hq : q >= 1) : IsGraceful p q` |
| Theorem 3 (All $p \ge 18, p \equiv 2 \pmod{4}, q$ odd) | `ConeGraceful.graceful_exceptional_odd` | `(p q : Nat) (hp : p >= 18) (hmod : p % 4 = 2) (hq : q >= 1) (hodd : q % 2 = 1) : IsGraceful p q` |
| Theorem 4 (Biconditional, indexed edges) | `ConeGraceful.main_classification_all_ge_18` | `(p q : Nat) (hp : p >= 18) (hq : q >= 1) : IsGraceful p q <-> ¬ (p % 4 = 2 /\ q % 2 = 0)` |
| Theorem 4 (Biconditional, unordered `Sym2Edge`) | `ConeGraceful.main_classification_unordered_ge_18` | `(p q : Nat) (hp : p >= 18) (hq : q >= 1) : IsGracefulUnordered p q <-> ¬ (p % 4 = 2 /\ q % 2 = 0)` |
| Proposition 5 (8 Small Positive Witnesses) | `ConeGraceful.graceful_small_exceptional_known` | `IsGraceful 6 1 /\ IsGraceful 6 3 /\ IsGraceful 10 1 /\ IsGraceful 10 3 /\ IsGraceful 10 5 /\ IsGraceful 14 1 /\ IsGraceful 14 3 /\ IsGraceful 14 5` |

### 5.3 Kernel-Verified Fast Checkers (Zero `native_decide`)

Two kernel-engineering techniques enabled fast, purely kernel-checked verification in Lean 4.36.0 without ever invoking `native_decide` or compiler trust:

1. **Base-256 Packed Histogram Checker (`Fast.lean`, `SmallCases.lean`).** Direct field-by-field `decide` on the $O(p^2)$ count loops hit Lean's recursion-depth limit at $p \in \{30, 34, 37, 38\}$ (where paired checking evaluates $28p^2 + 10p = 40{,}812$ predicate slots at $p = 38$). Instead, `Packed.hist` accumulates each weight $d$ as a big-integer digit $+256^d$, and `Packed.Digit d n x k` proves the carry-free invariant $x = l + 256^d(256h + k)$ with $256 l \le n \cdot 256^d$ and $k \le n$. Whenever the slot budget satisfies $n < 256$ (enforced by $4p < 256$, i.e. $p \le 63$), `Digit.read` recovers $k = (x / 256^d) \bmod 256$ uniquely with zero collision assumption. All 30 finite lifting certificates (`ok3`..`ok38`) and all 8 small direct labelings (`direct6_1`..`direct14_5`, using `p * (q + 1) < 256`) are certified by `decide +kernel` through `checkSingleFast_sound`, `checkPairedFast_sound`, and `Small.direct_sound`.

2. **Structurally Recursive `sortN` Event-Balance Checker (`Bridge.lean`, `Families.lean`).** Standard library `List.mergeSort` stalled under `decide +kernel` in Lean 4.36.0 even on tiny affine key lists. `Bridge.lean` replaces it with structurally recursive `mix` (fuel on total length) and `sortN` (recursion depth $10$, sufficient for lists up to length $2^{10} = 1024$; our largest event list has length $216$). Because `mix_perm` and `sortN_perm` prove unconditional permutation preservation for **every** fuel value, `balance_sound` is completely sound regardless of fuel or comparator behavior. All 13 family checks `f12r0_ok`..`f16r14_ok` reduce purely in the kernel with **empty axiom dependency lists** `[]`.

### 5.4 Exact `#print axioms` Audit and Clean Build Verification

Running `lake env lean AxiomsCheck.lean` inside `lean/` audits all 212 named theorems. Table 8 records the exact axiom output for the 22 headline declarations.

| Declaration | Exact `#print axioms` Output |
|---|---|
| `ConeGraceful.Edge.toSym2_bijective` | `[propext, Quot.sound]` |
| `ConeGraceful.Edge.toFin_bijective` | `[propext, Quot.sound]` |
| `ConeGraceful.labeling_iff_unordered` | `[propext, Quot.sound]` |
| `ConeGraceful.graceful_iff_unordered` | `[propext, Quot.sound]` |
| `ConeGraceful.not_graceful_of_mod4_eq2_even` | `[propext, Quot.sound]` |
| `ConeGraceful.SingleTemplate.fromWheel` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.PairedTemplate.fromWheel` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.single_step_lifting` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.paired_step_lifting` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.checkSingleFast_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.checkPairedFast_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.Small.direct_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.Affine.single_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.Affine.paired_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.lift_single_family` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.lift_paired_family` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.parity_obstruction` | `[propext, Quot.sound]` |
| `ConeGraceful.graceful_non_exceptional` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.graceful_exceptional_odd` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.main_classification_all_ge_18` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.main_classification_unordered_ge_18` | `[propext, Classical.choice, Quot.sound]` |
| `ConeGraceful.graceful_small_exceptional_known` | `[propext, Classical.choice, Quot.sound]` |

Across all 212 named theorems audited by `lean/AxiomsCheck.lean`: 19 depend on `[]` (including all 13 family checks `f12r0_ok`..`f16r14_ok`), 1 on `[Quot.sound]`, 15 on `[propext]`, 64 on `[propext, Quot.sound]`, and 113 on `[propext, Classical.choice, Quot.sound]`. Zero theorems depend on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.

**Reproducible Build & Kernel-Check Commands (inside `lean/`):**
- Clean build: `lake --wfail build` (0 errors, 0 warnings, completely quiet; zero external dependencies).
- Standalone axiom audit: `lake env lean AxiomsCheck.lean` (verifies all 212/212 named theorems use only standard Lean axioms).
- Independent kernel replay: `lake env leanchecker --fresh ConeGraceful` (fresh external kernel check of the compiled environment).

---

## 6. Conclusion and Remaining Open Problem

We have established the complete classification of graceful generalized cone graphs $G(p, q) = C_p + \overline{K}_q$ for all $p \ge 18, q \ge 1$ and for all non-exceptional rim sizes $p \ge 3$ with $p \not\equiv 2 \pmod{4}, q \ge 1$ (resolving Redl's open question on double cones at $q = 2$). In particular, Conjecture 2 of Zhou et al. (2019) fails at every $p \equiv 2 \pmod{4}$ with $p \ge 18$, extending the 21 finite cases of Lyle (2026, `10.5281/zenodo.25772289`) to an unconditional all-$p \ge 18$ classification theorem. Every component of the proof is both self-contained on paper (via the 13 explicit affine families and 30 finite certificates in Appendices A and B) and completely kernel-verified in Lean 4.36.0.

The sole remaining open problem for generalized cone graphs $G(p, q)$ is the finite-rim odd-$q$ behavior at $p \in \{6, 10, 14\}$ (Table 2): odd $q$ remains open at $p = 6$ ($q \ge 37$), $p = 10$ ($q \ge 27$), and $p = 14$ ($q \ge 11$).

---

## References

1. V. N. Bhat-Nayak and A. Selvam, *Gracefulness of $n$-cone $C_m \vee K_n^c$*, Ars Combinatoria **66** (2003), 283-298.
2. M. Brundage, *Graceful Labellings of Cones*, web page (1994 results posted 2014), `https://michaelbrundage.com/project/graceful-graphs/graceful-cones/`.
3. R. Frucht, *Graceful numbering of wheels and related graphs*, Annals of the New York Academy of Sciences **319** (1979), 219-229.
4. J. A. Gallian, *A Dynamic Survey of Graph Labeling*, Edition 29 (November 6, 2026), Electronic Journal of Combinatorics, Dynamic Survey #DS6.
5. C. Hoede and H. Kuiper, *All wheels are graceful*, Utilitas Mathematica **14** (1978), 311.
6. W. Lyle, *Exact Gracefulness Classification of Generalized Cone Graphs $C_p + \overline{K}_q$ for $15 \le p \le 101$ and Disproof of Zhou et al. (2019) Conjecture 2*, v1.0.0 (December 29, 2026), GitHub `https://github.com/waydelyle/graceful-cone-graphs-zhou-disproof`, Zenodo DOI: `10.5281/zenodo.25772289`.
7. J. L. Ramirez-Alfonsin, *Gracefulness of replicated paths and cycles*, Ars Combinatoria **53** (1999), 257-269.
8. T. A. Redl, *Graceful graphs and graceful labelings: two mathematical programming formulations and some other new results*, Congressus Numerantium **164** (2003), 17-31.
9. A. Rosa, *On certain valuations of the vertices of a graph*, in *Theory of Graphs (International Symposium, Rome, July 1966)*, Gordon and Breach, New York (1967), 349-355.
10. R. M. Zhou, C. M. H. de Figueiredo, R. C. S. Machado, and V. G. Pereira de Sa, *On the embedding of cone graphs in the line with distinct distances between neighbors*, Discrete Applied Mathematics **256** (2019), 157-162. DOI: `10.1016/j.dam.2018.05.007`.

---

## Appendix A. Complete Cyclic Block Tables for All 13 Closed-Form Affine Families

Each block group is either a singleton `s,h` (emitting $sn + h$) or an alternating path `s,h,d,u,v,e` (emitting $sn + h + dj, un + v + ej$ for $j = 0, \dots, n - 1$). A value $z \ge 0$ is a low label $x = z$; a value $z < 0$ is a high vertex with $q = 1$ base label $y = -z$ and verifier token $y - 2p - 1$. Parameters $(r, a, b_0)$ are listed in Table 3, with $b = 4n + b_0$ for $D = 12$ and $b = 18n + b_0, c = b + p/2$ for $D = 16$. This block is byte-for-byte identical to the canonical data in `verification/reproduce_all.py`.

~~~text
D=12, r=24
0,1 -20,-42 6,13 -22,-43,1,-22,-46,-1 -21,-43 -23,-46 -19,-39 -23,-48,-1,-21,-42,1 -24,-48
-22,-44 -18,-38 6,10,-1,-18,-39,-1 5,10 -23,-47 -17,-35 7,15 -17,-34,1,7,16,1
-20,-39,1,4,10,1 -17,-36 7,14 -17,-37,-1,7,13,-1 -14,-30 6,11 -22,-45 2,5 -12,-26 4,8 -12,-25
0,2 -16,-33

D=12, r=37
0,0 -20,-64 -22,-68 -18,-57 2,9 -12,-38 4,14 -12,-39 4,13 -12,-40 2,7 -16,-53,-1,8,24,-1
-17,-53 7,23 -23,-73 7,22 -17,-54 -23,-72 -19,-62 5,18 -19,-59 -21,-66 -23,-71 5,16
-19,-63,-1,5,15,-1 -20,-63 6,21,1,-18,-54,1 7,21 -19,-61 -23,-70,1,-21,-67,-1 -22,-70 -22,-67
-22,-69 6,20 -18,-55 4,15 -14,-46 6,18,-1,-18,-59,-1 7,24 -19,-60 5,17 -23,-74
-21,-65,1,-23,-75,-1

D=12, r=27
2,5 -12,-29 4,10,1,-20,-45,1 5,10 -19,-45 5,11 -21,-48 5,12 -23,-54,-1,-21,-46,1 -24,-54
-22,-50 -22,-51,-1,-22,-49,1 -23,-51 -21,-49 -23,-52 -19,-44 -23,-53 -17,-39 7,16 -19,-43
7,17 -21,-47 7,15,-1,-17,-40,-1 6,15 -14,-33 6,13,-1,-18,-43,-1 5,13 -17,-38,1,7,18,1 -16,-38
2,7 -12,-28 2,6 -20,-46

D=12, r=28
0,0 -24,-56 -20,-51,-1,-24,-55,1 5,12 -19,-46 5,13 -17,-44,-1,7,17,-1 -22,-54 6,17 -22,-52
-22,-55,-1,-22,-51,1 -23,-55 -17,-42 -21,-51 -17,-43 5,11,-1,-19,-47,-1 -16,-40
8,18,-1,-16,-41,-1 7,18 -17,-41 5,14,1,-19,-45,1 -22,-53 6,15 -14,-36 6,16 -20,-48 2,5
-12,-31 2,6 -12,-30 4,11 -12,-29 0,3 -20,-49

D=12, r=29
0,2 -16,-41,-1,8,18,-1 -21,-52 -23,-54,1,-21,-53,-1 -24,-58,1,-20,-51,-1 7,18
-19,-46,1,5,15,1 -14,-36 2,7 -12,-31 2,8 -12,-30 4,11 -12,-32 4,12,1,-20,-48,1 5,12 -23,-58
5,14 -17,-41 -23,-56 -23,-55 -19,-47 -23,-57 -19,-48 5,13 -21,-51 7,17,-1,-17,-42,-1 6,17
-18,-42 6,16 -22,-53 -20,-50 -22,-54 2,5 -18,-45

D=12, r=31
0,2 -12,-33 0,3 -12,-32 4,12 -12,-35 2,8 -12,-34 4,13,1,-20,-51,1 -23,-60 -19,-51 5,13
-23,-62 -23,-63,-1,-21,-54,1 -22,-59 2,6 -22,-58 6,15 -14,-39 6,17 -22,-57 -20,-54 2,7
-18,-46 6,18,1,-18,-45,1 7,18 -23,-59,1,-21,-57,-1 8,19 -16,-44 8,18,-1,-16,-45,-1 -21,-55
-17,-45 -23,-61 -21,-56 5,14 -19,-50 5,15,1,-19,-49,1

D=12, r=32
0,2 -12,-33 4,12 -12,-34 4,11 -12,-35 2,7 -18,-48,1,6,18,1 -17,-48 7,18 -17,-47 -23,-63 5,13
-21,-58 -21,-57 -23,-62 -19,-52 -21,-56,1,-23,-64,-1 -20,-56 8,20,-1,-16,-46,-1 7,20 -17,-46
7,19 -19,-51 5,14 -19,-50,1,5,15,1 -20,-53 4,13,1,-20,-52,1 -23,-61,1,-21,-59,-1 -22,-61
-24,-64 -20,-55 2,6 -22,-60 6,17 -22,-59 6,15 -14,-40

D=12, r=21
0,0 -24,-42 -20,-38,-1,-24,-41,1 5,10 -19,-33,1,5,11,1 -14,-26 4,7 -12,-22 2,5 -20,-36
4,10,1,-20,-35,1 -23,-41 -19,-34 7,14 -17,-30,1,7,15,1 -16,-28 2,4 -22,-40,-1,-22,-38,1
-23,-40 -21,-38 7,12 -19,-35 7,13 -17,-31 7,11,-1,-17,-32,-1 -22,-39 -16,-29

D=12, r=23
0,0 -24,-46,1,-20,-42,-1 7,15 -23,-45 -19,-37,1,5,12,1 -14,-29 4,8 -12,-24 2,6 -12,-25 4,10
-18,-37 -22,-42 -22,-44 -22,-41,1,-22,-45,-1 -19,-38 7,13 -19,-39 5,10,-1,-19,-40,-1 2,5
-18,-34,1,6,13,1 -17,-34 7,14 -23,-46 5,11 -17,-33,1,7,16,1 -16,-32 -22,-43 -20,-40

D=16, r=34
0,1 -10,-24,-1,-12,-24,1 -25,-52 7,16,1,-25,-51,1 8,16 -30,-66,-1,-22,-46,1 -31,-66
3,7,1,-27,-56,1 8,17 -22,-47 4,8 -16,-33 -14,-31 4,9 -20,-44 -26,-56 8,19 4,7 -32,-68 2,4
-32,-67 2,5 -32,-66,1,2,6,1 -21,-46 -15,-33,-1,-21,-44,1 -16,-34 6,14 -30,-65
6,15,1,-26,-55,1 -27,-57 -25,-54 3,6 -25,-55 -21,-45 -11,-24 -25,-53 7,15 -27,-58 -15,-32
-27,-59,-1,-15,-31,1 -28,-60 -20,-42

D=16, r=38
2,3 -32,-76 2,5 -32,-75 2,6,1,-32,-74,1 3,6 -21,-49,1,-15,-38,-1 -24,-59 8,17,-1,-24,-60,-1
-11,-28 -25,-60 -11,-27 -21,-50 -25,-62,-1,7,16,-1 -26,-62 6,15 -28,-68 8,19 4,9 -20,-48
4,8,-1,-26,-63,-1 3,8 -27,-63 7,17 -31,-74 3,7 -21,-51 -27,-65 -27,-64 -27,-66 -15,-37
-11,-26,1,-11,-29,-1 2,4 -12,-30 -22,-52 -14,-34 -22,-54 6,13 -24,-58 6,16 -30,-72
-22,-51,1,-30,-74,-1 -25,-61 -15,-36 -27,-67,-1,-15,-35,1 -16,-38

D=16, r=26
0,1 -30,-49 -16,-27 -22,-35 12,20 -30,-50,-1,-22,-34,1 -15,-24,1,-27,-45,-1 -14,-24 -16,-26
-14,-23 8,13 -28,-46 -20,-32 -32,-51 2,4,1,-32,-50,1 3,4 -25,-41 7,12 -27,-43
-25,-42,-1,7,11,-1 -26,-42 4,6 -20,-34,-1,-16,-25,1 -11,-18 -15,-25 -21,-34 -31,-50 3,5
-27,-44 3,6,1,-27,-42,1 8,15 -32,-52 8,12,-1,-24,-41,-1 -11,-19,-1,-11,-17,1

D=16, r=30
2,2 -12,-22 2,3 6,12 -24,-46 6,13,1,-26,-49,1 -27,-50 -25,-49 7,13 -31,-58 7,14 -27,-51
-15,-28 -27,-52 -15,-27,1,-27,-53,-1 -14,-27 4,6,-1,-26,-50,-1 3,6 -21,-41 -31,-57
-21,-42,-1,-31,-56,1 8,15,-1,-24,-47,-1 7,15 -25,-47 -15,-29 -21,-40 -15,-30
-21,-39,1,-15,-31,-1 -20,-38 4,7 -32,-60 2,4 -32,-59 2,5,1,-32,-58,1 3,5 -25,-48
-11,-22,-1,-11,-21,1 -20,-39
~~~

---

## Appendix B. Finite Lifting Certificates and Small Positive Exceptional Witnesses

### B.1 All 30 Finite Lifting Certificates

Each line lists `p a b tok_0 ... tok_{p-1}` (single-step, $p \not\equiv 2 \pmod{4}$, 24 rows) or `p a b c tok_0 ... tok_{p-1}` (paired-step, $p \equiv 2 \pmod{4}$, 6 rows) in exact verifier convention: a token $z \ge 0$ is a low label $z$, and a token $z < 0$ is a high vertex with final label $m + 1 + z$. All 30 rows match `lean/ConeGraceful/SmallCases.lean` and `verification/reproduce_all.py` byte-for-byte.

*Provenance:* Twenty-six of these 30 certificates ($p \in \{7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 38\}$) are taken verbatim from our prior archival release (Lyle, 2026; `waydelyle/graceful-cone-graphs-zhou-disproof`, `10.5281/zenodo.25772289`). The remaining four ($p \in \{3, 4, 5, 8\}$) cover small rim sizes previously settled by Bhat-Nayak and Selvam (2003) and Brundage (1994/2014).

~~~text
3 1 1 0 -3 -1
4 0 2 -1 1 -4 2
5 1 2 0 -3 3 -4 -1
7 2 4 0 -2 -3 5 -4 6 -1
8 6 2 0 -1 1 -4 -2 2 3 -3
9 1 4 0 -3 4 -4 -9 3 -8 5 -1
11 2 4 0 -2 -5 7 -6 3 -3 -9 6 -8 -1
12 1 4 0 -3 9 -9 7 -8 6 -7 -4 -6 5 -1
13 1 4 0 -4 -2 5 -7 6 -8 -5 10 -10 7 -9 -1
15 2 4 0 -1 1 -5 -12 -2 13 -10 7 -3 5 -14 11 -7 -11
16 2 4 0 -2 6 -3 -11 3 -8 -5 14 -4 -14 13 -13 7 -10 -1
17 1 4 0 -1 7 -8 3 -11 -3 -15 4 -16 12 -9 -4 14 -12 -2 -6
18 0 23 32 -1 -13 -2 -7 8 -3 1 -21 -23 -20 7 -9 -5 13 -6 6 -8 9
19 2 4 0 -1 1 -3 -15 -6 -11 9 -14 5 -9 6 -4 -19 12 -16 -10 15 -7
20 2 4 0 -2 16 -5 -20 11 -12 3 -10 14 -14 6 -3 -8 -15 18 -17 -6 5 -1
21 1 4 0 -3 3 -7 18 -16 -21 9 -10 5 -15 12 -6 -12 11 -13 16 -20 -8 4 -1
22 0 26 37 -1 16 -2 2 -10 3 -6 -23 -22 -15 -20 11 -24 6 -8 18 -3 -16 -25 12 -7 4
23 2 4 0 -1 1 -3 15 -11 -19 16 -15 21 -20 17 -12 11 -13 6 -5 5 -7 9 -18 -23 -6
24 2 4 0 -2 -19 6 -16 3 -6 -12 -3 -18 -5 -24 -4 -15 20 -21 18 -9 -14 14 -10 5 -8 -1
25 1 4 0 -3 3 -16 11 -20 -6 -19 -14 -8 20 -24 -9 5 -17 22 -11 12 -12 17 -25 9 -7 4 -1
26 0 29 42 -1 4 -9 -32 -26 3 -21 -28 -42 -27 10 -12 -17 2 -2 1 -7 18 -16 -33 -11 9 -6 -18 -10 13
27 2 4 0 -1 -19 -13 17 -14 24 -24 18 -23 -3 -22 6 -6 7 -16 -5 -15 14 -8 1 -18 -9 -12 -4 -25 -2
28 2 4 0 -1 1 -7 -13 18 -16 7 -23 -5 9 -10 -25 22 -27 -3 -24 19 -9 -18 -14 24 -20 -8 5 -19 13 -4
29 1 4 0 -3 -21 12 -11 -18 14 -13 4 -4 -29 21 -19 9 -20 -6 -23 24 -25 6 -12 23 -15 -9 -24 -8 -10 5 -1
30 0 35 50 -1 5 -5 12 -7 19 -11 -21 7 -13 -35 9 -32 15 -8 21 -24 -18 -31 -34 -38 -14 -25 -27 -2 1 -15 18 -4 8
31 2 4 0 -1 -27 18 -31 -7 6 -6 10 -17 29 -28 25 -13 21 -5 5 -19 1 -4 -26 17 -15 -20 15 -16 -9 -21 -12 -23 -2
32 2 4 0 -1 1 -17 -5 -13 22 -11 -29 29 -23 13 -19 5 -12 -18 -9 -4 -32 -7 21 -21 6 -10 -20 -3 -27 23 -28 -2 -24 -8
34 0 37 54 -1 1 -10 -39 -16 -43 -25 -19 13 -35 -21 9 -17 16 -29 -37 -15 7 -5 2 12 -24 17 -14 4 -23 11 -9 -28 -13 -44 5 -3 3
37 1 4 0 -3 -29 -4 -18 18 -33 -6 5 -8 -28 -13 -26 30 -34 34 -31 22 -19 9 -16 -25 6 -17 -14 29 -9 7 -5 -7 17 -20 19 -21 31 -32 -1
38 0 42 61 -1 4 -7 1 -2 2 -10 11 -9 -15 13 -22 -25 7 -19 -47 -37 -53 -27 -60 -40 -48 -14 19 -31 15 -39 -30 -16 18 -23 -45 -24 12 -17 25 -13 5
~~~

### B.2 All 8 Small Positive Exceptional Direct Witnesses ($p \in \{6, 10, 14\}$)

Each line lists `p q | rim_0 ... rim_{p-1} | apex_0 ... apex_{q-1}` for the eight formally certified instances of Proposition 5 (`direct6_1`..`direct14_5` in `lean/ConeGraceful/SmallCases.lean`).

*Provenance of classical witnesses:*
- `G(6, 1)`, `G(10, 1)`, `G(14, 1)`: wheel graphs $W_p$ (Hoede and Kuiper 1978; Frucht 1979).
- `G(6, 3)`: Michael Brundage (*Graceful Labellings of Cones*, 1994/2014), verbatim.
- `G(10, 3)`, `G(10, 5)`, `G(14, 3)`, `G(14, 5)`: Zhou, de Figueiredo, Machado, and Pereira de Sa (2019, Proposition 4), verbatim.

~~~text
6 1 | 12 1 10 6 8 5 | 0
6 3 | 0 14 2 7 5 20 | 13 23 24
10 1 | 20 1 18 2 15 3 10 6 14 9 | 0
10 3 | 0 40 25 3 33 13 6 29 10 21 | 37 38 39
10 5 | 0 27 1 57 14 13 2 16 3 15 | 32 23 51 55 60
14 1 | 28 1 26 2 23 3 22 6 17 5 14 18 8 15 | 0
14 3 | 0 56 6 1 28 5 2 30 34 3 33 11 22 55 | 40 47 54
14 5 | 0 84 33 17 82 34 47 54 64 68 69 32 49 83 | 14 11 8 5 2
~~~
