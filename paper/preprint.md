# An Unconditional Superpolynomial Size Lower Bound for Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ via Characteristic-2 Vandermonde–Reed–Muller Codes and Supermodular Hall Closure

**Author:** Mert Kurhan (`Conrtenor`)  
**AI Assistance:** Gemini-assisted (Google DeepMind) — proof exploration, Python prototyping, and Lean 4 formalization; Claude-assisted (Anthropic) — model audit and the textbook Res(⊕) simulation (§7.5)  
**Date:** 2026  
**Formal Verification:** Complete, sorry-free Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) proof in [`DagResXorSuperpoly`](../DagResXorSuperpoly.lean)

---

## Abstract

We prove an unconditional superpolynomial size lower bound of $n^{\Omega(\log \log n)}$ for **Unrestricted General $\mathrm{DAG\ Res}(\oplus)$** (parity resolution with arbitrary DAG reuse, arbitrary proof depth, arbitrary variable/parity re-asking, and arbitrary semantic weakening) refuting the Bit Pigeonhole Principle $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$, where $n = 2^\ell$ and the ambient bit-dimension is $N = (n + 1)\ell$. We establish our lower bounds first for the **stronger bundled collision-axiom encoding** (axioms $A_{p,q} = \{x : x_p = x_q\}$ of codimension $\ell$) and transfer every result via an explicit **factor-2 simulation** (`BphpCnfDagResXor.toBundled`) to the **standard CNF encoding** (clauses $A_{p,q,v} = \{x : x_p = v \wedge x_q = v\}$ of codimension $2\ell$). Our proof is self-contained, elementary, and fully machine-verified in Lean 4 using only Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

The argument rests on four modular components:
1. **Characteristic-2 Vandermonde–Reed–Muller Dual Codes:** Over $K = \mathbb{F}_{2^N}$ ($k = N - W - d$), we introduce the evaluation code $W_{N,W,d} = \operatorname{span}_K\{m(x)\lambda(x)^j : \deg(m) \le W,\, 0 \le j < 2^k\}$ for an $\mathbb{F}_2$-linear injection $\lambda : \mathbb{F}_2^N \to K$. Using the non-singularity of the $k \times k$ Moore matrix $(\alpha_i^{2^a})$, we constructively reduce every generator into $W + d$ coordinates and obtain $\dim_K W_{N,W,d}^\perp \ge 2^k \sum_{t=0}^{d-1}\binom{W+d}{t}$.
2. **Halving Reduction and Vandermonde Promotion Invariance:** We prove that the zero set of every function in $W_{N,W,d}^\perp$ is closed under Capped $(1 - 2^{-d})$-Promotion on all affine subspaces of codimension $\le W$, establishing the exact point-promotion bound $|B| \ge 2^{N - W - d}\sum_{t=0}^{d-1}\binom{W+d}{t}$.
3. **Lifted-Hamming-Ball Subspace-Seed Lemma:** We show that every affine subspace $E \subseteq \mathbb{F}_2^N$ of codimension $r \le W$ is generated under $(W, d)$-promotion by an explicit lifted Hamming ball $B_E \subseteq E$ of cardinality $2^{N-W-d}\sum_{t=0}^{d-1}\binom{W-r+d}{t}$. Combining this with Pillar 2 cancels the ambient factor $2^{N-W-d}$ with zero constant loss, yielding an $N$-independent subspace-promotion bound:
   $$\sum_{t=0}^{d-1}\binom{W+d}{t} \;\le\; K \cdot \sum_{t=0}^{d-1}\binom{W-r+d}{t}.$$
4. **Zero-Gap Supermodular Hall-Closure Filter with Linear-Hash Separation:** Truncating any $\mathrm{DAG\ Res}(\oplus)$ refutation $P$ at codimension $W = \ell^2$, we define an upward-closed, axiom-free semantic filter over affine subspaces using the unique maximal supermodular Hall-closure $\mathrm{Cl}_\tau(H.W)$ ($\tau = \lfloor \ell/3 \rfloor$). At any putative resolution crossing, appending $O(\ell \log \ell)$ separating linear-hash equations produces a codimension-$\le(W + \Delta)$ witness subspace $K \subseteq H$ whose non-promoted density exceeds the collision measure on $\mathrm{Cl}_\tau(W')$, proving that the high-codimension nodes of $P$ promote all of $\mathbb{F}_2^N$.

Substituting $W = \ell^2$, $d = \lfloor \ell/4 \rfloor$, and $\Delta = O(\ell \log \ell)$ into the subspace-promotion inequality gives $P.\mathrm{size} \ge (\ell / O(\log \ell))^{\Omega(\ell)} = n^{\Omega(\log \log n)}$.

**Priority note.** This bound is not the first superpolynomial bound in this setting. Braun (arXiv:2609.23015, September 2026) claims the stronger bound $\exp(n/(32768\ell^2)) = 2^{\Omega(n/\log^2 n)}$ for the same proof system and the same CNF encoding of $\mathsf{BPHP}$, by a different method; see §1.1. Our contribution is an independent, elementary, machine-checked proof of a superpolynomial bound.

---

## 1. Introduction

Resolution over $\mathbb{F}_2$-linear equations, denoted $\mathrm{Res}(\oplus)$ (also known as $\mathrm{Res}(\mathrm{Lin})$ over $\mathbb{F}_2$), generalizes classical propositional Resolution by allowing clauses to be disjunctions of $\mathbb{F}_2$-linear equations—equivalently, in dual geometric form, refutations whose lines are non-empty affine subspaces of $\mathbb{F}_2^N$. While strong lower bounds have long been known for tree-like $\mathrm{Res}(\oplus)$ and restricted DAG fragments (such as regular or bottom-regular proofs), establishing unconditional superpolynomial size lower bounds for **unrestricted general DAG $\mathrm{Res}(\oplus)$**—with arbitrary DAG sharing, re-asking of linear forms, and semantic weakening—requires overcoming two coupled obstructions:

1. **Semantic Weakening (`WEAK`) and Non-Regularity:** A general DAG proof may freely drop linear equations ($H_i \subseteq H_u$, i.e. $H_u.W \le H_i.W$) and later re-derive them along different branches. Any semantic invariant or filter used to walk down the DAG must be strictly monotone under arbitrary subspace forgetting ($W_2 \le W_1$), without incurring a loss at each weakening step.
2. **Global Affine Closure Across Arbitrary Coordinate Windows:** Unlike classical Resolution over Boolean literals, $\mathrm{Res}(\oplus)$ can query arbitrary dense linear combinations across all $N$ coordinates. Naive fixed-window Reed–Muller invariants or pure-$\mathbb{F}_2$ mixed-degree tensor spaces fail catastrophically:
   - Intersecting fixed-window low-degree ideals fails on overlapping windows;
   - Pure-$\mathbb{F}_2$ mixed-degree spaces $\mathrm{RM}(M, d-1) \otimes \mathbb{F}_2^{\mathbb{F}_2^k}$ fail to be closed under affine subspaces of codimension $W$ that mix window and complement variables (for instance, $f(y, z) = (1 + z)y_1$ vanishes on all but a $2^{-d}$-fraction of an affine subspace without vanishing identically).

In this paper we present a clean, completely self-contained proof that overcomes both obstructions simultaneously. To handle arbitrary coordinate windows with zero loss, we lift the dual space from $\mathbb{F}_2$ to the characteristic-2 extension field $K = \mathbb{F}_{2^N}$ and multiply low-degree Boolean monomials by Vandermonde powers $\lambda(x)^j$ ($0 \le j < 2^k$) of an $\mathbb{F}_2$-linear injection $\lambda : \mathbb{F}_2^N \to \mathbb{F}_{2^N}$. To cancel the ambient dimension $N$ completely when measuring collections of high-codimension affine subspaces, we introduce an explicit **Lifted-Hamming-Ball Subspace-Seed** construction. Finally, to couple this geometric lower bound to $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$ with zero weakening gap, we pair the supermodular Hall-closure $\mathrm{Cl}_\tau(W)$ with a separating linear-hash refinement inside the resolution crossing step.

Every theorem and lemma in this paper has been formally verified in Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) with zero `sorry`s and no axioms beyond Lean's standard logical foundation.

### 1.1 Relation to Prior Work

**Earlier unrestricted bound (Braun).** Kamil Braun, *An exponential lower bound for the bit pigeonhole principle in resolution over parities*, arXiv:2609.23015 (v1 19 September 2026, v2 3 November 2026), claims that every DAG-like $\mathrm{Res}(\oplus)$ refutation of the usual CNF $\mathsf{BPHP}$ with $n+1$ pigeons and $n = 2^\ell$ holes has more than $\exp(n/(32768\ell^2))$ lines for every $\ell \ge 32$, with no regularity or depth restriction. The paper's proof system is the one of our §7.5 (complementary-parity resolution on an arbitrary affine pivot, plus semantic weakening) and its formula is our standard CNF encoding, so its theorem, if correct, implies ours. It also predates ours: this repository was first released on 13 December 2026. Its main theorem is formalized in Lean 4 (`github.com/kbr-/math-research`, commit `8904bf09`), and the paper states that it was developed with substantial AI assistance. As far as we know, neither that paper nor this one has been peer reviewed.

The two proofs share no technique. Braun simulates a refutation by a low-degree polynomial-calculus refutation with extension variables, removes the extension variables, and excludes the result with a Razborov-style degree argument. We work directly with the affine subspaces of the refutation, through characteristic-2 Vandermonde–Reed–Muller dual codes (§3–5) and a supermodular Hall-closure filter (§6). Our bound is much weaker, $n^{\Omega(\log\log n)}$ against $2^{\Omega(n/\log^2 n)}$. We offer this work as an independent second proof that unrestricted DAG $\mathrm{Res}(\oplus)$ needs superpolynomial size on $\mathsf{BPHP}$, not as the first one.

**Weak BPHP with many pigeons.** Braun's theorem is stated for $n+1$ pigeons. Its general criterion allows any number $m$ of pigeons, but its stated parameter condition ($m\ln(4M) \le k^2$ with $k = O(n/\ell)$) gives roughly $\exp(\Omega(n^2/(m\ell^2)))$, which is empty once $m \gtrsim n^2/\ell^2$. This is our reading of the paper's conditions, not a claim about what its method could be adapted to prove. Our argument never counts axioms and does not depend on the ambient dimension, so it carries over unchanged to the weak principle $\mathsf{BPHP}(m \to 2^\ell)$ for every $m \ge 2^\ell + 1$ (§7.6). We are not aware of an earlier superpolynomial size bound for unrestricted DAG $\mathrm{Res}(\oplus)$ on weak $\mathsf{BPHP}$ with $m \gg n^2$ pigeons. Earlier work on that formula gives exponential bounds for bounded-depth and tree-like refutations, and a width bound for DAG-like ones.

**Restricted bounds.** Before Braun's preprint, superpolynomial size lower bounds for $\mathrm{Res}(\oplus)$ were known only for restricted refutations. Itsykson and Sokolov proved bounds for tree-like $\mathrm{Res}(\oplus)$. Efremenko, Garlík and Itsykson (STOC 2024; SIAM J. Comput. 54(4), 2025) proved an exponential bound for regular $\mathrm{Res}(\oplus)$ refutations of $\mathsf{BPHP}$. Later work reached bounded-depth and nearly-quadratic-depth refutations; Itsykson, Podolskii and Shekhovtsov (CCC 2026) note that the resulting unrestricted size consequence is only quadratic.

---

## 2. Formal Model: Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ on $\mathsf{BPHP}$

Let $\ell \in \mathbb{N}$ and $n = 2^\ell$. The ambient $\mathbb{F}_2$-vector space for the Bit Pigeonhole Principle $\mathsf{BPHP}(n + 1 \to n)$ is
$$V_\ell \;=\; (\mathbb{F}_2^\ell)^{n+1}, \qquad N \;=\; \dim_{\mathbb{F}_2}(V_\ell) \;=\; (2^\ell + 1)\ell.$$
Each $x \in V_\ell$ assigns to every pigeon $p \in \{0, \dots, 2^\ell\}$ a hole $x_p \in \mathbb{F}_2^\ell$. The standard $\mathbb{F}_2$ inner product is $\langle a, x \rangle = \sum_{p, b} a_{p,b} x_{p,b} \in \mathbb{F}_2$.

**Definition 2.1 (Affine Subspace, Bundled Collision Axioms & Standard CNF Clauses).**
- A non-empty affine subspace $H = (W, x_0)$ consists of a linear subspace $W \le V_\ell$ (its defining parity equations) and a base point $x_0 \in V_\ell$, with point set
  $$H = \{x \in V_\ell : \forall a \in W,\; \langle a, x \rangle = \langle a, x_0 \rangle\}.$$
  Its codimension is $\mathrm{codim}(H) = \dim_{\mathbb{F}_2}(W)$, and $|H| = 2^{N - \mathrm{codim}(H)}$.
- For distinct pigeons $p \neq q \in \{0, \dots, 2^\ell\}$, the **bundled collision axiom** $A_{p,q} = (W_{p,q}, 0)$ enforces $x_p = x_q$, where $W_{p,q} = \operatorname{span}_{\mathbb{F}_2}\{e_{p,b} + e_{q,b} : b \in \operatorname{Fin}\ell\}$ has $\dim_{\mathbb{F}_2}(W_{p,q}) = \ell$.
- For distinct pigeons $p \neq q$ and hole $v \in \mathbb{F}_2^\ell$, the **standard CNF clause** forbidding $x_p = v \wedge x_q = v$ has falsifying affine subspace $A_{p,q,v} = (W^{\mathrm{CNF}}_{p,q}, \mathbf{v}) = \{x \in V_\ell : x_p = v \wedge x_q = v\}$ of codimension $2\ell$, where $W^{\mathrm{CNF}}_{p,q} = \operatorname{span}_{\mathbb{F}_2}\{e_{p,b}, e_{q,b} : b \in \operatorname{Fin}\ell\}$. Clearly $A_{p,q,v} \subseteq A_{p,q}$.
- The **root** (empty clause) is $H_{\mathrm{root}} = (\{0\}, 0)$, whose point set is all of $V_\ell$.

**Definition 2.2 (Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ Refutation — `BphpDagResXor` & `BphpCnfDagResXor`).**
A refutation $P$ of size $S$ of the **bundled collision-axiom encoding** (`BphpDagResXor`) consists of a topologically ordered sequence of affine subspaces $H_0, \dots, H_{S-1}$, a designated root index $r \in \operatorname{Fin} S$ with $H_r = H_{\mathrm{root}}$, and for each $i \in \operatorname{Fin} S$ one of three derivation rules:
1. **`axiom_step`:** $H_i = A_{p,q}$ for some $p \neq q$.
2. **`weak_step`:** There exists $u < i$ such that $H_i \subseteq H_u$ semantically (equivalently $H_u.W \le H_i.W$, proved in `bphpAff_subset_imp_W_le`).
3. **`res_step`:** There exist $u_1, u_2 < i$ and a parity vector $a \in V_\ell$ such that
   $$H_{u_1}.W = H_{u_2}.W = H_i.W + \operatorname{span}_{\mathbb{F}_2}\{a\}, \qquad H_i \subseteq H_{u_1} \cup H_{u_2}.$$

A refutation of the **standard CNF encoding** (`BphpCnfDagResXor`) is defined identically except that `axiom_step` is replaced by `cnf_axiom_step`: $H_i = A_{p,q,v}$ for some $p \neq q$ and $v \in \mathbb{F}_2^\ell$.

Note that both formulations impose **zero structural restrictions**: nodes may have arbitrary fan-out (DAG sharing), arbitrary depth, repeated queries along any path, and arbitrary semantic weakening. Moreover, because every standard CNF leaf satisfies $A_{p,q,v} \subseteq A_{p,q}$, the bundled encoding is strictly stronger (up to a factor of $2$ in proof size; Section 7.4).

**Lemma 2.3 (Upward-Closed Filter Witness Lemma — `exists_res_crossing`).**
*Let $\mathcal{F}$ be any predicate on non-empty affine subspaces of $V_\ell$ such that:*
1. *(Root) $\mathcal{F}(H_{\mathrm{root}})$ holds;*
2. *(Axiom-free) $\neg \mathcal{F}(A_{p,q})$ for all $p \neq q$;*
3. *(`WEAK`-monotone) whenever $H_1 \subseteq H_2$ and $\mathcal{F}(H_1)$, we have $\mathcal{F}(H_2)$.*

*Then every refutation $P : \mathrm{BphpDagResXor}\ \ell$ contains a `res_step` node $i$ with premises $u_1, u_2 < i$ such that $\mathcal{F}(H_i)$ holds while $\neg \mathcal{F}(H_{u_1})$ and $\neg \mathcal{F}(H_{u_2})$.*

*Proof.* By strong induction on $i \in \operatorname{Fin} S$: if $\mathcal{F}(H_i)$ holds, $i$ cannot be an axiom (by 2); if $i$ is a `weak_step` from $u < i$, then $\mathcal{F}(H_u)$ holds (by 3) and induction applies to $u$; if $i$ is a `res_step` from $u_1, u_2 < i$ and either $\mathcal{F}(H_{u_1})$ or $\mathcal{F}(H_{u_2})$ holds, induction applies to that premise; otherwise $i$ itself is the crossing node. Applying this to $i = r$ (by 1) completes the proof. $\square$

*(Remark: As a warmup verified in `BphpGeneralDagQuadratic.lean`, pairing Lemma 2.3 with a point-anchored Hall-closure filter over near-bijections already yields the unconditional gap-free bound $274 \cdot P.\mathrm{size} \ge 2^\ell(2^\ell + 1)$ for bundled $\mathsf{BPHP}$ and $548 \cdot P.\mathrm{size} \ge 2^\ell(2^\ell + 1)$ for standard CNF $\mathsf{BPHP}$, for all $\ell \ge 24$.)*

---

## 3. Pillar 1: Characteristic-2 Vandermonde–Reed–Muller Dual Codes & Moore-Matrix Reduction

Fix ambient dimension $N \ge 1$ and integers $W, d \ge 0$ with $W + d \le N$, and set
$$M = W + d, \qquad k = N - (W + d) \ge 0.$$
Let $K = \mathbb{F}_{2^N}$ (`GaloisField 2 N`), a field of characteristic $2$ with $\dim_{\mathbb{F}_2}(K) = N$. Choose an $\mathbb{F}_2$-basis $\alpha_0, \dots, \alpha_{N-1} \in K$, and define the $\mathbb{F}_2$-linear injection
$$\lambda : \mathbb{F}_2^N \to K, \qquad \lambda(x) \;=\; \sum_{i=0}^{N-1} \iota(x_i)\,\alpha_i,$$
where $\iota : \mathbb{F}_2 \to K$ is the canonical embedding (`z2K`). For each subset $I \subseteq \operatorname{Fin} N$, let $m_I(x) = \prod_{i \in I} \iota(x_i) \in K$ be the corresponding multilinear Boolean monomial of degree $|I|$.

Consider the **Characteristic-2 Vandermonde–Reed–Muller code** of degree $W$ and Vandermonde degree $< 2^k$:
$$\mathcal{W}_{N,W,d} \;=\; \operatorname{span}_K\bigl\{\, m_I(x)\,\lambda(x)^j \;:\; I \subseteq \operatorname{Fin} N,\; |I| \le W,\; 0 \le j < 2^k \,\bigr\} \;\le\; K^{\mathbb{F}_2^N}.$$
A naive count of spanning generators gives $\sum_{t \le W}\binom{N}{t} \cdot 2^k$, which is far too large (it exceeds $2^N$). The crucial algebraic phenomenon in characteristic $2$ is that the first $k$ Boolean coordinates $x_0, \dots, x_{k-1}$ can be **completely eliminated** in favor of $\lambda(x)^{2^a}$ ($0 \le a < k$) and the remaining $M = W + d$ coordinates $x_k, \dots, x_{N-1}$.

**Lemma 3.1 (Moore-Matrix Invertibility — `mooreMatrix_det_ne_zero`).**
*Let $\alpha_0, \dots, \alpha_{k-1} \in K$ be linearly independent over $\mathbb{F}_2$ in any field $K$ of characteristic $2$. Then the $k \times k$ Moore matrix $A_{a,i} = \alpha_i^{2^a}$ ($0 \le a, i < k$) is invertible ($\det A \neq 0$).*

*Proof.* Suppose $c \in K^k$ satisfies $c^\top A = 0$, i.e., $\sum_{a=0}^{k-1} c_a \alpha_i^{2^a} = 0$ for every $i < k$. Define the linearized polynomial $P(T) = \sum_{a=0}^{k-1} c_a T^{2^a} \in K[T]$. Since $\operatorname{char}(K) = 2$, $P$ is additive ($P(u + v) = P(u) + P(v)$), so $P$ vanishes on the entire $\mathbb{F}_2$-linear span of $\{\alpha_0, \dots, \alpha_{k-1}\}$, which has cardinality $2^k$ by $\mathbb{F}_2$-linear independence. Yet $\deg P \le 2^{k-1} < 2^k$. A nonzero polynomial over a field cannot have more roots than its degree, hence $P = 0$ and $c = 0$. $\square$

**Lemma 3.2 (Frobenius–Moore Coordinate & Power-Wrap Identities — `moore_identities`).**
*Since $\operatorname{char}(K) = 2$ and $\iota(x_i)^2 = \iota(x_i)$, raising $\lambda(x) = \sum_{i=0}^{N-1} \iota(x_i)\alpha_i$ to the $2^a$-th power gives*
$$\lambda(x)^{2^a} \;=\; \sum_{i=0}^{k-1} \alpha_i^{2^a}\,\iota(x_i) \;+\; \sum_{r=k}^{N-1} \alpha_r^{2^a}\,\iota(x_r) \qquad (0 \le a \le k).$$
*Inverting the $k \times k$ Moore matrix $A = (\alpha_i^{2^a})_{a,i < k}$ yields explicit scalars $c_{i,a}, d_{i,r}, \beta_a, \gamma_r \in K$ such that for all $x \in \mathbb{F}_2^N$:*
1. *(Coordinate elimination)* $\displaystyle \iota(x_i) \;=\; \sum_{a=0}^{k-1} c_{i,a}\,\lambda(x)^{2^a} + \sum_{r=k}^{N-1} d_{i,r}\,\iota(x_r)$ for every $0 \le i < k$;
2. *(Power wrap-around)* $\displaystyle \lambda(x)^{2^k} \;=\; \sum_{a=0}^{k-1} \beta_a\,\lambda(x)^{2^a} + \sum_{r=k}^{N-1} \gamma_r\,\iota(x_r)$.

**Theorem 3.3 (Exact Dimension Collapse of $\mathcal{W}_{N,W,d}$ — `monFn_mul_pow_mem_reducedSpace`, `finrank_reducedSpace_le`).**
*Define the reduced space spanned exclusively by monomials in the last $M = W + d$ variables:*
$$\mathcal{S}_{N,W,d} \;=\; \operatorname{span}_K\bigl\{\, m_J(x)\,\lambda(x)^j \;:\; J \subseteq \{k, \dots, N-1\},\; |J| \le W,\; 0 \le j < 2^k \,\bigr\}.$$
*Then $\mathcal{W}_{N,W,d} \le \mathcal{S}_{N,W,d}$, and consequently*
$$\dim_K(\mathcal{S}_{N,W,d}) \;\le\; 2^k \sum_{t=0}^{W} \binom{W+d}{t}, \qquad \dim_K(\mathcal{S}_{N,W,d}^\perp) \;\ge\; 2^k \sum_{t=0}^{d-1} \binom{W+d}{t}.$$

*Proof.* We establish the stronger invariant
$$|I| + \lfloor t / 2^k \rfloor \;\le\; W \quad\Longrightarrow\quad m_I(x)\,\lambda(x)^t \;\in\; \mathcal{S}_{N,W,d}$$
in two elementary inductions:
- **Step 1 (Tail monomials, $I \subseteq \{k, \dots, N-1\}$):** By strong induction on $t \in \mathbb{N}$. If $t < 2^k$, then $|I| \le |I| + 0 \le W$, so $m_I(x)\lambda(x)^t$ is directly a generator of $\mathcal{S}_{N,W,d}$. If $t \ge 2^k$, write $t = 2^k + u$ and apply Lemma 3.2(2):
  $$m_I(x)\,\lambda(x)^t \;=\; \sum_{a=0}^{k-1} \beta_a\,m_I(x)\,\lambda(x)^{u + 2^a} \;+\; \sum_{r=k}^{N-1} \gamma_r\,m_{I \cup \{r\}}(x)\,\lambda(x)^u.$$
  For each term in the first sum, $u + 2^a < t$ and $\lfloor (u + 2^a)/2^k \rfloor \le \lfloor t / 2^k \rfloor$, preserving the invariant. For each term in the second sum, $u < t$, $|I \cup \{r\}| \le |I| + 1$, and $\lfloor u / 2^k \rfloor = \lfloor t / 2^k \rfloor - 1$, again preserving $|I \cup \{r\}| + \lfloor u / 2^k \rfloor \le W$.
- **Step 2 (General monomials $I \subseteq \operatorname{Fin} N$):** By induction on $e = |I \cap \{0, \dots, k-1\}|$. The base case $e = 0$ is Step 1. For $e \ge 1$, pick $i_0 \in I$ with $i_0 < k$, set $I' = I \setminus \{i_0\}$ (so $|I'| = |I| - 1$ and $e$ drops by $1$), and substitute Lemma 3.2(1):
  $$m_I(x)\,\lambda(x)^t \;=\; \sum_{a=0}^{k-1} c_{i_0, a}\,m_{I'}(x)\,\lambda(x)^{t + 2^a} \;+\; \sum_{r=k}^{N-1} d_{i_0, r}\,m_{I' \cup \{r\}}(x)\,\lambda(x)^t.$$
  Since $2^a < 2^k$, we have $\lfloor (t + 2^a)/2^k \rfloor \le \lfloor t/2^k \rfloor + 1$, so $|I'| + \lfloor (t + 2^a)/2^k \rfloor \le |I| + \lfloor t/2^k \rfloor \le W$. Similarly $|I' \cup \{r\}| \le |I|$ leaves the invariant intact and keeps $e - 1$ eliminated indices. By induction every term lies in $\mathcal{S}_{N,W,d}$.

Setting $t = j < 2^k$ gives $\lfloor j / 2^k \rfloor = 0$, so every generator $m_I(x)\lambda(x)^j$ ($|I| \le W, j < 2^k$) lies in $\mathcal{S}_{N,W,d}$. Since $\dim_K(K^{\mathbb{F}_2^N}) = 2^N = 2^k \cdot 2^{W+d} = 2^k \sum_{t=0}^{W+d}\binom{W+d}{t}$, rank-nullity gives
$$\dim_K(\mathcal{S}_{N,W,d}^\perp) \;=\; 2^N - \dim_K(\mathcal{S}_{N,W,d}) \;\ge\; 2^k \sum_{t=0}^{d-1}\binom{W+d}{t}. \qquad \square$$

---

## 4. Pillar 2: Halving Reduction, Vandermonde Invariance, and Exact Point-Promotion Bound

**Definition 4.1 (Capped $(1 - 2^{-d})$-Promotion Closure — `IsPromClosed`, `promClosure`).**
A subset $U \subseteq \mathbb{F}_2^N$ is **$(W, d)$-promotion-closed** (`IsPromClosed W d U`) if for every non-empty affine subspace $H \subseteq \mathbb{F}_2^N$ with $\mathrm{codim}(H) \le W$:
$$2^d \cdot |H \setminus U| \;\le\; |H| \quad\Longrightarrow\quad H \subseteq U.$$
Equivalently, whenever a codimension-$\le W$ affine subspace has density at least $1 - 2^{-d}$ inside $U$, the entire subspace $H$ is promoted into $U$. For any $B \subseteq \mathbb{F}_2^N$, its **promotion closure** $\mathrm{promClosure}_{W,d}(B)$ is the intersection of all $(W, d)$-promotion-closed supersets of $B$.

**Lemma 4.2 (Halving Reduction Lemma — `isPromClosed_of_exact_codim`).**
*Suppose $W \le N$ and $U \subseteq \mathbb{F}_2^N$ satisfies the $(W, d)$-promotion condition on every affine subspace of **exact** codimension $W$. Then $U$ is $(W, d)$-promotion-closed (for all codimensions $c \le W$).*

*Proof.* Suppose $W + d \le N$. We induct on $s = W - \mathrm{codim}(H)$. The base case $s = 0$ is the hypothesis. For $s > 0$ (so $\mathrm{codim}(H) < W \le N - d$), suppose for contradiction that $m = |H \setminus U| \ge 1$ while $2^d \cdot m \le |H|$:
- **Case $m = 1$:** Let $H \setminus U = \{x_1\}$. Since $\mathrm{codim}(H) < N$, choose any $a \notin H.W$ and let $H_0 \subset H$ be the half of codimension $\mathrm{codim}(H) + 1$ containing $x_1$. Since $\mathrm{codim}(H) + 1 \le W \le N - d$, we have $|H_0| = 2^{N - (\mathrm{codim}(H) + 1)} \ge 2^d = 2^d \cdot 1 \ge 2^d |H_0 \setminus U|$. By the induction hypothesis, $H_0 \subseteq U$, contradicting $x_1 \in H_0 \setminus U$.
- **Case $m \ge 2$:** Pick two distinct points $x_1 \neq x_2 \in H \setminus U$ and a coordinate $j \in \operatorname{Fin} N$ with $x_1(j) \neq x_2(j)$. The standard basis vector $a = e_j$ satisfies $a \notin H.W$ (as every $w \in H.W$ is constant on $H$). Splitting $H = H_0 \sqcup H_1$ along $a$ produces two disjoint affine subspaces of codimension $\mathrm{codim}(H) + 1$ with $|H_0| = |H_1| = |H|/2$ such that $x_1 \in H_0 \setminus U$ and $x_2 \in H_1 \setminus U$. Since $|H_0 \setminus U| + |H_1 \setminus U| = m \le 2^{-d}|H|$, at least one half $H_b$ satisfies $2^d |H_b \setminus U| \le |H|/2 = |H_b|$. By the induction hypothesis, $H_b \subseteq U$, contradicting $|H_b \setminus U| \ge 1$.

Hence $m = 0$, i.e., $H \subseteq U$. $\square$

**Lemma 4.3 (Vandermonde Promotion Invariance — `zeroSet_isPromClosed`).**
*For every vector $v \in \mathcal{S}_{N,W,d}^\perp \le K^{\mathbb{F}_2^N}$, its zero set $Z(v) = \{x \in \mathbb{F}_2^N : v(x) = 0\}$ is $(W, d)$-promotion-closed.*

*Proof.* By Lemma 4.2, it suffices to check every affine subspace $H \subseteq \mathbb{F}_2^N$ of **exact** codimension $W$, so $|H| = 2^{N-W} = 2^{k+d}$. Suppose $2^d |H \setminus Z(v)| \le |H|$, i.e., $|H \setminus Z(v)| \le 2^k$. Let $S = H \setminus Z(v) = \{x \in H : v(x) \neq 0\}$. Because $H$ is an affine subspace of codimension $W$, its indicator function $\mathbf{1}_H : \mathbb{F}_2^N \to K$ is a product of $W$ affine linear forms over $\mathbb{F}_2$, hence a polynomial of degree $\le W$ in the Boolean coordinates $\iota(x_0), \dots, \iota(x_{N-1})$. Therefore, for every $0 \le j < 2^k$,
$$\mathbf{1}_H(x)\,\lambda(x)^j \;\in\; \mathcal{W}_{N,W,d} \;\le\; \mathcal{S}_{N,W,d}.$$
Since $v \in \mathcal{S}_{N,W,d}^\perp$, orthogonality yields
$$\sum_{x \in S} v(x)\,\lambda(x)^j \;=\; \sum_{x \in H} v(x)\,\lambda(x)^j \;=\; \sum_{x \in \mathbb{F}_2^N} v(x)\,\mathbf{1}_H(x)\,\lambda(x)^j \;=\; 0 \qquad (0 \le j < 2^k).$$
Since $|S| \le 2^k$ and $\lambda : \mathbb{F}_2^N \to K$ is injective, the values $\{\lambda(x) : x \in S\}$ are pairwise distinct elements of $K$. The first $|S|$ equations form a homogeneous $|S| \times |S|$ Vandermonde linear system over $K$ with non-zero determinant $\prod_{x < y \in S}(\lambda(y) - \lambda(x)) \neq 0$, forcing $v(x) = 0$ for all $x \in S$. Hence $S = \emptyset$, i.e., $H \subseteq Z(v)$. $\square$

**Theorem 4.4 (Exact Point-Promotion Lower Bound — `point_promotion_lower_bound`).**
*For all $N \ge 1$ and $W + d \le N$, if $B \subseteq \mathbb{F}_2^N$ satisfies $\mathrm{promClosure}_{W,d}(B) = \mathbb{F}_2^N$, then*
$$|B| \;\ge\; 2^{N - (W + d)} \sum_{t=0}^{d-1} \binom{W + d}{t}.$$

*Proof.* Consider the restriction map $\mathrm{res}_B : \mathcal{S}_{N,W,d}^\perp \to K^B$, $v \mapsto v|_B$. If $v \in \ker(\mathrm{res}_B)$, then $B \subseteq Z(v)$. Since $Z(v)$ is $(W, d)$-promotion-closed (Lemma 4.3), we obtain $\mathbb{F}_2^N = \mathrm{promClosure}_{W,d}(B) \subseteq Z(v)$, so $v = 0$. Thus $\mathrm{res}_B$ is injective, whence
$$|B| \;=\; \dim_K(K^B) \;\ge\; \dim_K(\mathcal{S}_{N,W,d}^\perp) \;\ge\; 2^{N-(W+d)}\sum_{t=0}^{d-1}\binom{W+d}{t}. \qquad \square$$

---

## 5. Pillar 3: Lifted-Hamming-Ball Subspace-Seed Lemma & $N$-Free Subspace-Promotion Bound

Theorem 4.4 bounds the number of *points* required to promote $\mathbb{F}_2^N$, with an ambient factor $2^{N - W - d}$. To lower-bound the number $K$ of *affine subspaces* of codimension $\ge r$ whose union promotes $\mathbb{F}_2^N$, we must replace each subspace $E_j$ by a small point-seed $B_j \subseteq E_j$ that promotes all of $E_j$ under the same $(W, d)$-promotion rule, while carrying the *same* ambient factor $2^{N - W - d}$.

**Lemma 5.1 (Lifted-Hamming-Ball Subspace-Seed Lemma — `exists_subspace_lifted_seed`).**
*Let $W + d \le N$ and $r \le W$, and set $k = N - (W + d)$ and $m = W - r + d$. For every affine subspace $E \subseteq \mathbb{F}_2^N$ of exact codimension $r$, there exists a subset $B_E \subseteq E$ such that:*
$$|B_E| \;=\; 2^k \sum_{t=0}^{d-1} \binom{W - r + d}{t} \qquad \text{and} \qquad E \;\subseteq\; \mathrm{promClosure}_{W,d}(B_E).$$

*Proof.* Since $\dim_{\mathbb{F}_2}(E) = N - r = (W - r + d) + k = m + k$, choose an affine bijection
$$\varphi : \mathbb{F}_2^m \times \mathbb{F}_2^k \xrightarrow{\;\sim\;} E.$$
Define the **lifted Hamming ball** of radius $d - 1$ in the first $m$ coordinates, lifted completely over all $2^k$ fibers of the last $k$ coordinates:
$$B_E \;=\; \bigl\{\,\varphi(y, z) \;:\; y \in \mathbb{F}_2^m,\; \mathrm{wt}(y) < d,\; z \in \mathbb{F}_2^k\,\bigr\}.$$
Clearly $|B_E| = 2^k \sum_{t=0}^{d-1} \binom{m}{t} = 2^k \sum_{t=0}^{d-1}\binom{W - r + d}{t}$.

We prove $\varphi(y, z) \in \mathrm{promClosure}_{W,d}(B_E)$ for all $(y, z) \in \mathbb{F}_2^m \times \mathbb{F}_2^k$ by strong induction on the Hamming weight $w = \mathrm{wt}(y)$:
- **Base ($w < d$):** $\varphi(y, z) \in B_E \subseteq \mathrm{promClosure}_{W,d}(B_E)$.
- **Step ($w \ge d$):** Choose a subset $I \subseteq \mathrm{supp}(y)$ of exact size $|I| = d$, and define the affine subcube
  $$H \;=\; \bigl\{\,\varphi(y', z') \;:\; \forall i \notin I,\; y'_i = y_i,\;\; z' \in \mathbb{F}_2^k\,\bigr\} \;\subseteq\; E.$$
  Since $H$ fixes $m - d = W - r$ coordinates inside $E$ (which itself has codimension $r$ in $\mathbb{F}_2^N$), $H$ is an affine subspace of $\mathbb{F}_2^N$ of exact codimension $r + (W - r) = W$ and cardinality $|H| = 2^{d + k}$.
  For every point $\varphi(y', z') \in H$ with $y' \neq y$, because $y'$ agrees with $y$ outside $I$ and $y_i = 1$ on $I$, at least one bit in $I$ flipped from $1$ to $0$, so $\mathrm{wt}(y') < \mathrm{wt}(y) = w$. By the strong induction hypothesis, every such $\varphi(y', z')$ already belongs to $\mathrm{promClosure}_{W,d}(B_E)$.
  Thus the only points of $H$ possibly outside $\mathrm{promClosure}_{W,d}(B_E)$ are the $2^k$ points $\{\varphi(y, z') : z' \in \mathbb{F}_2^k\}$! Hence
  $$2^d \cdot \bigl|H \setminus \mathrm{promClosure}_{W,d}(B_E)\bigr| \;\le\; 2^d \cdot 2^k \;=\; |H|.$$
  Since $\mathrm{codim}(H) = W$ and $\mathrm{promClosure}_{W,d}(B_E)$ is $(W, d)$-promotion-closed, the entire subspace $H$—including $\varphi(y, z)$—is promoted into $\mathrm{promClosure}_{W,d}(B_E)$. $\square$

**Theorem 5.2 (Arbitrary-$N$ Capped Subspace-Promotion Lower Bound — `subspace_promotion_lower_bound`).**
*Let $N \ge 1$, $W + d \le N$, $r \le W$, and let $E_1, \dots, E_K \subseteq \mathbb{F}_2^N$ be affine subspaces of codimension $\ge r$ such that $\mathrm{promClosure}_{W,d}\bigl(\bigcup_{j=1}^K E_j\bigr) = \mathbb{F}_2^N$. Then*
$$\sum_{t=0}^{d-1} \binom{W + d}{t} \;\le\; K \cdot \sum_{t=0}^{d-1} \binom{W - r + d}{t}.$$

*Proof.* Enlarge each $E_j$ to an affine superset $E'_j \supseteq E_j$ of exact codimension $r$ (`exists_codim_eq_superset`), and apply Lemma 5.1 to obtain $B_j \subseteq E'_j$ of size $2^{N-W-d}\sum_{t<d}\binom{W-r+d}{t}$ with $E_j \subseteq E'_j \subseteq \mathrm{promClosure}_{W,d}(B_j)$. Setting $B_{\mathrm{tot}} = \bigcup_{j=1}^K B_j$, monotonicity and idempotence of $\mathrm{promClosure}_{W,d}$ yield $\mathrm{promClosure}_{W,d}(B_{\mathrm{tot}}) = \mathbb{F}_2^N$. Applying Theorem 4.4 to $B_{\mathrm{tot}}$ and dividing both sides by $2^{N-W-d} > 0$ gives the theorem with zero constant loss. $\square$

---

## 6. Pillar 4: Zero-Gap Supermodular Hall-Closure Filter with Linear-Hash Separation

We now couple Theorem 5.2 to Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ refutations of $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$.

### 6.1 Supermodular Hall-Closure Engine (`BphpHallClosure.lean`)
For any linear subspace $W \le V_\ell = (\mathbb{F}_2^\ell)^{n+1}$ and any pigeon subset $C \subseteq \operatorname{Fin}(n+1)$, let $V_C = \{v \in V_\ell : \forall i \notin C,\; v_i = 0\}$ be the block-support submodule, and let $g_W(C) = \dim_{\mathbb{F}_2}(W \cap V_C)$.

**Proposition 6.1 (Supermodularity & Unique Maximal Closure).**
1. *(Supermodularity, `dimInterVC_supermodular`):* For all $A, B \subseteq \operatorname{Fin}(n+1)$,
   $$g_W(A) + g_W(B) \;\le\; g_W(A \cup B) + g_W(A \cap B).$$
   *(Proof: modularity of $\dim$ applied to $U_1 = W \cap V_A$ and $U_2 = W \cap V_B$, since $U_1 + U_2 \le W \cap V_{A \cup B}$ and $U_1 \cap U_2 = W \cap V_{A \cap B}$.)*
2. *(Unique Maximal Closure, `exists_hallClosure`):* For every threshold $\tau \in \mathbb{R}$, the objective $\mathrm{score}_{W,\tau}(C) = g_W(C) - \tau |C|$ admits a unique inclusion-maximal maximizer $\mathrm{Cl}_\tau(W) \subseteq \operatorname{Fin}(n+1)$.
3. *(Exact `WEAK`-Monotonicity, `hallClosure_mono`):* Whenever $W_1 \le W_2$,
   $$\mathrm{Cl}_\tau(W_1) \;\subseteq\; \mathrm{Cl}_\tau(W_2).$$
4. *(Size Bound, `hallCl_card_mul_le`):* For integer $\tau > 0$, since $\mathrm{score}_{W,\tau}(\emptyset) = 0 \le \mathrm{score}_{W,\tau}(\mathrm{Cl}_\tau(W))$,
   $$\tau \cdot |\mathrm{Cl}_\tau(W)| \;\le\; g_W(\mathrm{Cl}_\tau(W)) \;\le\; \dim_{\mathbb{F}_2}(W).$$
5. *(Axiom Capture, `hallCl_axiom_contains_pair`):* If $2\tau < \ell$ and $p \neq q$, then $\{p, q\} \subseteq \mathrm{Cl}_\tau(W_{p,q})$, because adding $\{p, q\}$ adds $\ell$ dimensions at cost $2\tau < \ell$.

### 6.2 Pair-Collision Bound & Separating Linear Hash
Let $H = (W, x_0)$ be a non-empty affine subspace and $C = \mathrm{Cl}_\tau(W)$. Suppose $K = (W_K, x) \subseteq H$ is a refined affine subspace whose equation space satisfies $W_K \le W + V_C$ (meaning $K$ only adds new parity constraints supported on pigeons already inside $C$).

**Lemma 6.2 (Pair-Collision Bound Outside $C$ — `bphp_pair_collision_le`).**
*For any distinct pigeons $p \neq q$ with $\neg(p \in C \wedge q \in C)$, the number of points $y \in K$ satisfying $y_p = y_q$ satisfies*
$$2^{\ell - 2\tau} \cdot |\{y \in K : y_p = y_q\}| \;\le\; |K|.$$

*Proof.* The collision condition $y_p = y_q$ enforces the $\ell$-dimensional equation space $W_{p,q}$. The fraction of $K$ satisfying $y_p = y_q$ is either $0$ (if inconsistent on $K$) or $2^{-\dim((W_K + W_{p,q}) / W_K)} = 2^{-(\ell - \dim(W_K \cap W_{p,q}))}$. Since $W_K \le W + V_C$ and $W_{p,q} \le V_{\{p,q\}}$, every vector in $W_K \cap W_{p,q}$ lies in $(W + V_C) \cap V_{C \cup \{p,q\}} = (W \cap V_{C \cup \{p,q\}}) + V_C$. By the optimality of $C = \mathrm{Cl}_\tau(W)$,
$$g_W(C \cup \{p, q\}) - g_W(C) \;\le\; \tau \cdot |(C \cup \{p, q\}) \setminus C| \;\le\; 2\tau.$$
Projecting out $V_C$ shows $\dim(W_K \cap W_{p,q}) \le 2\tau$ (since $W_{p,q} \cap V_C = \{0\}$ whenever $\neg(p \in C \wedge q \in C)$), leaving at least $\ell - 2\tau$ independent collision equations on $K$. $\square$

**Lemma 6.3 (Separating Linear Hash — `exists_separating_linear_hash`).**
*If $x \in V_\ell$ is injective on $C$ and $|C|^2 < 2^t$, then there exist $t$ linear functionals $A_0, \dots, A_{t-1} \in \mathbb{F}_2^\ell$ separating every distinct pair $p \neq q \in C$: for all $p \neq q \in C$, there exists $j < t$ with $\langle A_j, x_p \rangle \neq \langle A_j, x_q \rangle$.*

*Proof.* For a uniformly random $A \in (\mathbb{F}_2^\ell)^t$, any fixed pair $p \neq q \in C$ has $x_p \neq x_q$, so $\Pr_A[\forall j < t,\, \langle A_j, x_p \rangle = \langle A_j, x_q \rangle] = 2^{-t}$. By a union bound over the at most $\binom{|C|}{2} < |C|^2/2 < |C|^2$ unordered pairs, the probability that some pair is unseparated is strictly less than $|C|^2 \cdot 2^{-t} < 1$. $\square$

### 6.3 Truncation Forces Full Promotion (`bphp_truncation_forces_prom_univ`)
Fix $\ell \ge 240$ and set the explicit parameters:
$$W = \ell^2, \quad \tau = \lfloor \ell / 3 \rfloor, \quad d = \lfloor \ell / 4 \rfloor, \quad \mathrm{maxC} = \lfloor W / \tau \rfloor, \quad t = \lfloor \log_2(\mathrm{maxC}^2) \rfloor + 1,$$
$$\Delta = t \cdot \mathrm{maxC} = O(\ell \log \ell), \qquad W_{\mathrm{prom}} = W + \Delta.$$
For $\ell \ge 240$, direct integer arithmetic verifies both the collision inequality $\mathrm{maxC}^2 \cdot 2^d \le 2^{\ell - 2\tau}$ (`bphp_collision_param_ok`, since $\ell - 2\tau \approx \ell/3$, $d \approx \ell/4$, leaving gap $\approx \ell/12 \ge \log_2(16\ell^2)$) and the ambient dimension bound $W_{\mathrm{prom}} + d \le (2^\ell + 1)\ell$ (`bphp_ambient_dim_ok`).

**Theorem 6.4 (Zero-Gap Truncation Forces Full Promotion — `bphp_truncation_forces_prom_univ`).**
*Let $P$ be any Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ refutation of $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$ ($\ell \ge 240$). Let $\mathcal{H}_{\ge W} = \{i \in \operatorname{Fin} P.\mathrm{size} : \mathrm{codim}(H_i) \ge W\}$ be the high-codimension nodes of $P$, and let $U_0 = \bigcup_{i \in \mathcal{H}_{\ge W}} H_i$. Then*
$$U^* \;:=\; \mathrm{promClosure}_{W_{\mathrm{prom}},\, d}(U_0) \;=\; V_\ell.$$

*Proof.* Suppose for contradiction that $U^* \neq V_\ell$, and fix $y_{\mathrm{root}} \in V_\ell \setminus U^*$. Define the semantic filter $\mathcal{F}$ on non-empty affine subspaces $H$ of $V_\ell$ by:
$$\mathcal{F}(H) \;:\Longleftrightarrow\; \mathrm{codim}(H) < W \;\wedge\; \exists x \in H \setminus U^*,\; x\text{ is injective on }\mathrm{Cl}_\tau(H.W).$$
We verify the three hypotheses of Lemma 2.3 with **zero gap**:
1. **Root:** $\mathrm{codim}(H_{\mathrm{root}}) = 0 < W$, $\mathrm{Cl}_\tau(\{0\}) = \emptyset$, and $y_{\mathrm{root}} \in H_{\mathrm{root}} \setminus U^*$.
2. **Axiom-free:** For every collision axiom $A_{p,q}$ ($p \neq q$), Proposition 6.1(5) gives $\{p, q\} \subseteq \mathrm{Cl}_\tau(W_{p,q})$, yet every $x \in A_{p,q}$ satisfies $x_p = x_q$, so no $x \in A_{p,q}$ can be injective on $\mathrm{Cl}_\tau(W_{p,q})$.
3. **`WEAK`-monotonicity (Zero Gap):** If $H_1 \subseteq H_2$, then $H_2.W \le H_1.W$, so $\mathrm{codim}(H_2) \le \mathrm{codim}(H_1) < W$ and $\mathrm{Cl}_\tau(H_2.W) \subseteq \mathrm{Cl}_\tau(H_1.W)$ (Proposition 6.1(3)). Thus the exact same witness $x \in H_1 \setminus U^* \subseteq H_2 \setminus U^*$ remains injective on $\mathrm{Cl}_\tau(H_2.W)$.

By Lemma 2.3, there exists a `res_step` node $i$ with $H = H_i$, premises $H_{u_1}, H_{u_2}$ having common linear part $W' = H.W + \operatorname{span}_{\mathbb{F}_2}\{a\}$, such that $\mathcal{F}(H)$ holds while $\neg \mathcal{F}(H_{u_1})$ and $\neg \mathcal{F}(H_{u_2})$.

Let $x \in H \setminus U^*$ be the witness for $\mathcal{F}(H)$, let $C = \mathrm{Cl}_\tau(H.W)$, and let $C' = \mathrm{Cl}_\tau(W')$. Since $\mathrm{codim}(H) < W$, we have $\dim(W') \le W$, so by Proposition 6.1(4) both $|C| \le \mathrm{maxC}$ and $|C'| \le \mathrm{maxC}$. Since $|C|^2 \le \mathrm{maxC}^2 < 2^t$, Lemma 6.3 yields a separating linear hash $A_0, \dots, A_{t-1}$ for $x|_C$. Define the hash-refined affine subspace anchored at $x$:
$$K \;=\; \bigl\{\,y \in H \;:\; \forall p \in C,\; \forall j < t,\; \langle A_j, y_p \rangle = \langle A_j, x_p \rangle\,\bigr\} \;\subseteq\; H.$$
Observe four properties of $K$:
- $K.W \le H.W + V_C$, and $\mathrm{codim}(K) \le \mathrm{codim}(H) + t |C| < W + \Delta = W_{\mathrm{prom}}$.
- Since $x \in K \setminus U^*$ and $U^*$ is $(W_{\mathrm{prom}}, d)$-promotion-closed, we must have strict non-promoted density:
  $$|K| \;<\; 2^d \cdot |K \setminus U^*|.$$
- Every $y \in K$ is **automatically injective on $C$**, because $y_p = y_q$ for $p \neq q \in C$ would force $\langle A_j, x_p \rangle = \langle A_j, y_p \rangle = \langle A_j, y_q \rangle = \langle A_j, x_q \rangle$ for all $j < t$, contradicting Lemma 6.3.
- Consequently, any collision of $y \in K$ inside $C'$ must occur on a pair $(p, q) \in \mathrm{BadPairs} = \{(p, q) \in C' \times C' : p \neq q \wedge \neg(p \in C \wedge q \in C)\}$. By Lemma 6.2 and $|\mathrm{BadPairs}| \le \mathrm{maxC}^2$, the set $\mathrm{Bad}_K \subseteq K$ of points failing injectivity on $C'$ satisfies
  $$2^{\ell - 2\tau} \cdot |\mathrm{Bad}_K| \;\le\; \mathrm{maxC}^2 \cdot |K| \;\implies\; |\mathrm{Bad}_K| \;\le\; \frac{\mathrm{maxC}^2}{2^{\ell - 2\tau}} |K| \;\le\; 2^{-d} |K| \;<\; |K \setminus U^*|.$$

Therefore there exists a point $z \in (K \setminus U^*) \setminus \mathrm{Bad}_K$. By construction, $z \in H \setminus U^*$ and $z$ is injective on $C' = \mathrm{Cl}_\tau(W')$. Because $H \subseteq H_{u_1} \cup H_{u_2}$, we have $z \in H_{u_b}$ for some $b \in \{1, 2\}$. Moreover, we must have $\mathrm{codim}(H_{u_b}) < W$ (otherwise $u_b \in \mathcal{H}_{\ge W}$, giving $z \in H_{u_b} \subseteq U_0 \subseteq U^*$, contradiction). Thus $z$ witnesses $\mathcal{F}(H_{u_b})$, contradicting $\neg \mathcal{F}(H_{u_b})$. $\square$

---

## 7. Main Lower Bound Theorems

Combining Theorem 5.2 (with promotion cap $W_{\mathrm{prom}} = W + \Delta$ and subspace codimension threshold $r = W$, so $W_{\mathrm{prom}} - r = \Delta$) and Theorem 6.4 yields our main results directly.

**Theorem 7.1 (Exact Binomial Lower Bound — `bphp_general_dag_res_xor_binom_lb`).**
*For every $\ell \ge 240$ and every Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ refutation $P$ of $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$,*
$$\sum_{i=0}^{d-1} \binom{W_{\mathrm{prom}} + d}{i} \;\le\; P.\mathrm{size} \cdot \sum_{i=0}^{d-1} \binom{\Delta + d}{i}.$$

**Theorem 7.2 (Explicit $n^{\Omega(\log \log n)}$ Lower Bound — `bphp_general_dag_res_xor_superpoly_explicit`).**
*For every $\ell \ge 240$, every $q \in \mathbb{N}$ with $q(\Delta + d) \le W_{\mathrm{prom}} + 1$, and every refutation $P : \mathrm{BphpDagResXor}\ \ell$,*
$$q^{d - 1} \;\le\; d \cdot P.\mathrm{size}.$$

*Proof.* Bound the left-hand side of Theorem 7.1 below by its top term $\binom{W_{\mathrm{prom}} + d}{d - 1}$, and bound the right-hand sum above by $d \cdot \binom{\Delta + d}{d - 1}$ using left-half binomial monotonicity (since $d \le \Delta$, `choose_mono_left_half`). Finally, apply the elementary descending-factorial inequality (`pow_mul_choose_le_choose`): whenever $q(B + m) \le A$,
$$q^m \binom{B + m}{m} \;=\; \frac{q^m \prod_{j=0}^{m-1}(B + m - j)}{m!} \;\le\; \frac{\prod_{j=0}^{m-1}(A + m - j)}{m!} \;=\; \binom{A + m}{m}$$
with $A = W_{\mathrm{prom}} + 1$, $B = \Delta + 1$, $m = d - 1$. Canceling $\binom{\Delta + d}{d - 1} > 0$ gives $q^{d-1} \le d \cdot P.\mathrm{size}$. $\square$

**Theorem 7.3 (Unconditional Superpolynomial Lower Bound — `bphp_general_dag_res_xor_superpoly`).**
*For every constant $C \in \mathbb{N}$, there exists $\ell_0 \in \mathbb{N}$ such that for every $\ell \ge \ell_0$ and every Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ refutation $P$ of $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$,*
$$(2^\ell)^C \;\le\; P.\mathrm{size}.$$

*Proof.* Set $q = 2^{4(C+2)}$ and $\ell_0 = \max(240,\; 1024 q^2,\; 32(C+2))$. For $\ell \ge \ell_0$, elementary natural-number arithmetic verifies $q(\Delta + d) \le W_{\mathrm{prom}} + 1$ (since $\Delta = O(\ell \log \ell)$ and $W_{\mathrm{prom}} \ge \ell^2$) as well as $d \cdot (2^\ell)^C \le 2^{\ell + C\ell} \le 2^{4(C+2)(d-1)} = q^{d-1}$. Applying Theorem 7.2 and canceling $d > 0$ completes the proof. $\square$

### 7.4 Transfer to the Standard CNF Encoding

Because every standard CNF leaf $A_{p,q,v} = \{x : x_p = v \wedge x_q = v\}$ is a semantic subset of the bundled collision axiom $A_{p,q} = \{x : x_p = x_q\}$, simulating a standard-CNF refutation inside the bundled proof system requires only **one bundled axiom node per used CNF leaf**—a **multiplicative factor of $2$**, rather than an additive $\binom{n+1}{2}$ cost for introducing all collision pairs up front.

**Theorem 7.4 (Factor-2 Simulation — `BphpCnfDagResXor.toBundled`).**
*For every $\ell \in \mathbb{N}$ and every standard-CNF refutation $P : \mathrm{BphpCnfDagResXor}\ \ell$ of size $S$, there is a bundled-collision refutation $P' : \mathrm{BphpDagResXor}\ \ell$ of exact size $2S$.*

*Proof.* Construct $P'$ of length $2S$ in two halves. For $j < S$: if node $j$ of $P$ is a `cnf_axiom_step` with $A_{p,q,v}$, place the bundled collision axiom $A_{p,q}$ at index $j$; otherwise place a dummy collision axiom $A_{0,1}$ (valid for all $\ell \ge 0$ since $2^\ell + 1 \ge 2$). For $j = S + i$ ($i < S$): set $H'_{S+i} = H_i$; if node $i$ of $P$ was a `cnf_axiom_step` for $A_{p,q,v}$, derive $H'_{S+i} = A_{p,q,v} \subseteq A_{p,q} = H'_i$ via a single `weak_step` from $i < S + i$; if node $i$ was a `weak_step` or `res_step`, shift its premise indices by $+S$. Setting the root to $S + r$ completes the refutation. $\square$

**Corollary 7.5 (Standard CNF Lower Bounds — `BphpCnfTransfer.lean`).**
*For every Unrestricted General $\mathrm{DAG\ Res}(\oplus)$ refutation $P$ of the standard CNF encoding of $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$:*
1. *(Quadratic, `bphp_cnf_dag_res_xor_quadratic_lb`)* For all $\ell \ge 24$, $548 \cdot P.\mathrm{size} \ge 2^\ell(2^\ell + 1)$.
2. *(Exact binomial, `bphp_cnf_dag_res_xor_binom_lb`)* For all $\ell \ge 240$, $\sum_{i=0}^{d-1}\binom{W_{\mathrm{prom}} + d}{i} \le 2 P.\mathrm{size} \cdot \sum_{i=0}^{d-1}\binom{\Delta + d}{i}$.
3. *(Explicit $n^{\Omega(\log \log n)}$, `bphp_cnf_dag_res_xor_superpoly_explicit`)* For all $\ell \ge 240$ and $q(\Delta + d) \le W_{\mathrm{prom}} + 1$, $q^{d-1} \le 2 d \cdot P.\mathrm{size}$.
4. *(Superpolynomial, `bphp_cnf_dag_res_xor_superpoly`)* For every $C \in \mathbb{N}$, there exists $\ell_0 \in \mathbb{N}$ such that for all $\ell \ge \ell_0$, $(2^\ell)^C \le P.\mathrm{size}$.

Note that `BphpCnfDagResXor` changes only the axioms: its `res_step` is still the model's rule, which asks both premises to have exactly the conclusion's linear part plus one form. Section 7.5 removes this restriction.

### 7.5 Textbook Syntactic $\mathrm{Res}(\oplus)$

**Definition 7.6 (Syntactic $\mathrm{Res}(\oplus)$ — `StdResXorRefutation`).** A *linear clause* is a finite disjunction of linear literals $\langle f, x\rangle = c$ ($f \in V_\ell$, $c \in \mathbb{F}_2$); $x$ *falsifies* it if every literal is false at $x$. A refutation of the $\mathsf{BPHP}$ CNF is a sequence of linear clauses $C_0, \dots, C_{S-1}$ ending in the empty clause, each justified by one of:
- **Axiom:** $C_i$ is the CNF clause $\bigvee_b (x_{p,b} = v_b + 1) \vee \bigvee_b (x_{q,b} = v_b + 1)$ for some $p \ne q$ and $v \in \mathbb{F}_2^\ell$.
- **Resolution:** for $u_1, u_2 < i$ and a form $f$, every literal of $C_{u_1}$ is in $C_i$ or equals $(f = 0)$, and every literal of $C_{u_2}$ is in $C_i$ or equals $(f = 1)$. This is the rule "from $C \vee (f = 0)$ and $D \vee (f = 1)$ derive $C \vee D$", with $C_i \supseteq C \cup D$ allowed.
- **Weakening:** for $u < i$, every point falsifying $C_i$ falsifies $C_u$.

**Theorem 7.7 (Factor-3 Simulation — `stdResXorEmbed`).** *Every syntactic refutation with $S$ lines yields a refutation $P' : \mathrm{BphpDagResXor}\ \ell$ of exact size $3S$.*

*Proof.* Line $i$ is placed at index $3i+2$ as its falsifying set $F(C_i)$, an affine subspace (if $F(C_i)$ is empty, any axiom node is placed there instead and nothing later uses it). Indices $3i$ and $3i+1$ are auxiliary.
- Axiom $C_{p,q,v}$: index $3i$ is $A_{p,q}$; index $3i+2$ is a `weak_step` from it, since $F(C_{p,q,v}) = A_{p,q,v} \subseteq A_{p,q}$.
- Weakening from $u$: a `weak_step` from $3u+2$.
- Resolution on $f$, with $H = F(C_i)$: if both halves $H \cap \{\langle f, x\rangle = b\}$ are nonempty, index $3i$ holds $H \cap \{f = 1\}$ and index $3i+1$ holds $H \cap \{f = 0\}$, both with linear part $W_H + \langle f\rangle$. Each is a `weak_step` from the matching premise $3u_k + 2$: on $H \cap \{f = 1\}$ the literal $(f = 0)$ is false, so $C_{u_1}$ is falsified, and similarly for $u_2$. Index $3i+2$ is then a model `res_step` from $3i, 3i+1$. If one half is empty, $H$ lies inside the other half, and index $3i+2$ is a single `weak_step` from the corresponding premise.
- Unused auxiliary indices hold the axiom $A_{0,1}$.

The root is placed at index $3r + 2$; it is $F(\emptyset) = V_\ell$. $\square$

**Corollary 7.8 (`bphp_std_res_xor_superpoly`).** *For every $C \in \mathbb{N}$ there is $\ell_0$ such that for all $\ell \ge \ell_0$, every syntactic $\mathrm{Res}(\oplus)$ refutation of the $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$ CNF has at least $(2^\ell)^C$ lines.* (Apply `bphp_general_dag_res_xor_superpoly` with exponent $C + 1$ and use $3 < 4 \le 2^\ell$.)

### 7.6 Weak BPHP: Any Number of Pigeons

Nothing in §3–7 uses the number of pigeons beyond the dimension check $W_{\mathrm{prom}} + d \le N$. Pillars 1–3 do not depend on $N$, and the filter of §6 excludes axioms without counting them. So the whole argument runs on $\mathsf{BPHP}(m \to 2^\ell)$, with ambient space $(\mathbb{F}_2^\ell)^m$ and collision axioms for all pairs $p \ne q$ in $[m]$, for every $m \ge 2^\ell + 1$. `WeakBphpSuperpoly.lean` and `WeakBphpResXorEmbedding.lean` (namespace `DagResXorSuperpoly.Weak`) are generated from the $2^\ell+1$ development by replacing `Fin (2^ℓ+1)` with `Fin m`.

**Theorem 7.9 (`Weak.bphp_general_dag_res_xor_superpoly`, `Weak.bphp_std_res_xor_superpoly`).** *For every $C \in \mathbb{N}$ there is $\ell_0$ such that for all $\ell \ge \ell_0$ and all $m \ge 2^\ell + 1$, every bundled `BphpDagResXor ℓ m` refutation, and every syntactic $\mathrm{Res}(\oplus)$ refutation of the $\mathsf{BPHP}(m \to 2^\ell)$ CNF, has at least $(2^\ell)^C$ lines.* The threshold $\ell_0$ does not depend on $m$. The exact binomial bound (`Weak.bphp_general_dag_res_xor_binom_lb`) holds verbatim for every such $m$.

---

## 8. Formal Verification in Lean 4

The entire proof is formalized in 8 self-contained Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) modules totaling ~6,950 lines:

| Module | Role | Key Verified Declarations |
| :--- | :--- | :--- |
| `BphpHallClosure.lean` | Supermodular Hall-closure engine | `dimInterVC_supermodular`, `exists_hallClosure`, `hallClosure_mono`, `dimInterVC_add_span_le` |
| `BphpGeneralDagQuadratic.lean` | Bundled `BphpDagResXor` model, filter lemma, $\Omega(n^2)$ bound | `BphpDagResXor`, `exists_res_crossing`, `bphp_general_dag_res_xor_quadratic_lb` |
| `VandermondeRmPromotion.lean` | Pillars 1–3 (arbitrary $N$) | `mooreMatrix_det_ne_zero`, `monFn_mul_pow_mem_reducedSpace`, `isPromClosed_of_exact_codim`, `zeroSet_isPromClosed`, `point_promotion_lower_bound`, `exists_subspace_lifted_seed`, `subspace_promotion_lower_bound` |
| `BphpGeneralDagSuperpoly.lean` | Pillar 4 & Bundled Main Theorems | `bphp_pair_collision_le`, `exists_separating_linear_hash`, `bphp_truncation_forces_prom_univ`, `bphp_general_dag_res_xor_binom_lb`, `bphp_general_dag_res_xor_superpoly_explicit`, `bphp_general_dag_res_xor_superpoly` |
| `BphpCnfTransfer.lean` | Standard CNF `BphpCnfDagResXor` model, factor-2 simulation & transferred bounds | `BphpCnfDagResXor.toBundled`, `bphp_cnf_dag_res_xor_quadratic_lb`, `bphp_cnf_dag_res_xor_binom_lb`, `bphp_cnf_dag_res_xor_superpoly_explicit`, `bphp_cnf_dag_res_xor_superpoly` |
| `BphpResXorEmbedding.lean` | Textbook syntactic Res(⊕) on the BPHP CNF, factor-3 simulation & lower bound | `StdResXorRefutation`, `stdResXorEmbed`, `stdResXor_embed_size`, `bphp_std_res_xor_superpoly` |
| `WeakBphpSuperpoly.lean` | Weak $\mathsf{BPHP}(m \to 2^\ell)$, any $m \ge 2^\ell+1$: bundled model & bounds (§7.6) | `Weak.bphp_general_dag_res_xor_binom_lb`, `Weak.bphp_general_dag_res_xor_superpoly` |
| `WeakBphpResXorEmbedding.lean` | Weak $\mathsf{BPHP}(m \to 2^\ell)$: textbook syntactic Res(⊕) & bound (§7.6) | `Weak.StdResXorRefutation`, `Weak.stdResXorEmbed`, `Weak.bphp_std_res_xor_superpoly` |

All proofs compile with `lake build DagResXorSuperpoly` with zero warnings, zero `sorry`/`admit`/`native_decide`, and kernel `#print axioms` audit (`scripts/audit_axioms.lean`) confirms every theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## 9. Discussion & Open Directions Toward Exponential Bounds ($2^{n^{\Omega(1)}}$)

Braun's claimed bound (§1.1) already reaches $2^{\Omega(n/\log^2 n)}$ by an algebraic route. The question in this section is narrower: how far the closure-and-promotion method of this paper can be pushed on its own.

Our bound is $n^{\Omega(\log \log n)}$ because of three transparent parameter ceilings in Pillar 4:
1. **Hash slack $\Delta = O(\ell \log \ell)$:** Separating $|C| \le W/\tau$ pigeons via linear hashing costs $t|C| = \Theta(\frac{W}{\tau} \log \frac{W}{\tau})$ additional codimension, limiting the ratio $W_{\mathrm{prom}} / (\Delta + d) = \Theta(\tau / \log(W/\tau)) = \Theta(\ell / \log \ell)$.
2. **Promotion degree ceiling $d < \ell/2$:** Each collision axiom $x_p = x_q$ provides $\ell$ linear equations, bounding $\ell - 2\tau > d$, so $d = \Theta(\ell) = \Theta(\log n)$.
3. **Truncation ceiling $W = \ell^2$:** Increasing $W$ to $n^\varepsilon$ causes $|C| \le W/\tau \approx n^\varepsilon/\ell$, making $\mathrm{maxC}^2 \cdot 2^d > 2^{\ell - 2\tau}$ unless either the collision gap grows with $n$ or the Hall-closure size is decoupled from $W$.

Notice that Pillars 1–3 (`subspace_promotion_lower_bound`) already operate at **arbitrary** $N, W, d, r$ with **zero constant loss**—if a formula and filter achieve $W / (\Delta + d) \ge 2$ with $d = n^{\Omega(1)}$ (or $W / \Delta = n^{\Omega(1)}$ with $d = \Omega(\log n)$), Theorem 5.2 immediately delivers a truly exponential $2^{n^{\Omega(1)}}$ lower bound. Investigating tighter filters or alternative hard tautologies to push beyond $n^{\Omega(\log \log n)}$ is a natural next direction.

---

## Acknowledgments

This work is **Gemini-assisted**: the proof exploration, constructive Python experiments, Lean 4 / Mathlib formalization, and manuscript drafting were developed collaboratively by Mert Kurhan with assistance from Gemini (Google DeepMind). Claude (Anthropic) was used as an AI tool to audit the formal model's definitions and to formalize the textbook syntactic $\mathrm{Res}(\oplus)$ system and its factor-3 simulation (§7.5, `BphpResXorEmbedding.lean`), and to generalize the formalization to the weak principle with any number of pigeons (§7.6, `WeakBphp*.lean`). The AI systems are tools, not authors. All mathematical results are fully and independently machine-verified by the Lean 4 kernel with zero `sorry`s and strictly standard logical axioms.
