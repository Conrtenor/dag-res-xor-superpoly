# Superpolynomial Lower Bound for Unrestricted General DAG Res(⊕)

[![Lean 4 CI & Axiom Audit](https://github.com/Conrtenor/dag-res-xor-superpoly/actions/workflows/ci.yml/badge.svg)](https://github.com/Conrtenor/dag-res-xor-superpoly/actions/workflows/ci.yml)
[![Gemini-Assisted](https://img.shields.io/badge/AI-Gemini--Assisted-4285F4?logo=googlegemini&logoColor=white)](#acknowledgments--ai-assistance)
[![Claude-Assisted](https://img.shields.io/badge/AI-Claude--Assisted-D97757?logo=claude&logoColor=white)](#acknowledgments--ai-assistance)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**Machine-verified in Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) — zero `sorry`, zero custom axioms, zero warnings.**

This repository contains a completely self-contained Lean 4 formalization and accompanying technical preprint proving an **unconditional superpolynomial ($n^{\Omega(\log \log n)}$) size lower bound** for **Unrestricted General `DAG Res(⊕)`** (arbitrary DAG sharing, arbitrary proof depth, arbitrary re-asking, and arbitrary semantic weakening `WEAK`) refuting the Bit Pigeonhole Principle $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$ — proved first for the **stronger bundled collision-axiom encoding** (`BphpDagResXor`, axioms $A_{p,q} = \{x : x_p = x_q\}$) and transferred via an explicit **factor-2 simulation** (`BphpCnfDagResXor.toBundled`) to the **standard CNF encoding** (`BphpCnfDagResXor`, clauses $A_{p,q,v} = \{x : x_p = v \wedge x_q = v\}$).

---

## Main Results

Let $n = 2^\ell$ and consider $\mathsf{BPHP}(n + 1 \to n)$ over the ambient $\mathbb{F}_2$-vector space $V = (\mathbb{F}_2^\ell)^{n+1}$ of dimension $N = (n + 1)\ell$.
- **Bundled collision-axiom encoding (`BphpDagResXor`):** Axioms are the codimension-$\ell$ collision subspaces $A_{p,q} = \{x \in V : x_p = x_q\}$ ($p \neq q$).
- **Standard CNF encoding (`BphpCnfDagResXor`):** Axioms are the codimension-$2\ell$ falsifying subspaces $A_{p,q,v} = \{x \in V : x_p = v \wedge x_q = v\}$ ($p \neq q$, $v \in \mathbb{F}_2^\ell$) of the width-$2\ell$ CNF clauses $\bigvee_b (x_{p,b} \neq v_b) \vee \bigvee_b (x_{q,b} \neq v_b)$.

In both encodings, an **Unrestricted General `DAG Res(⊕)`** refutation is a DAG of non-empty affine subspaces $H_i = (W_i, x_0^{(i)}) \subseteq V$ derived from axioms via unrestricted semantic weakening ($H_i \subseteq H_u$) and parity resolution ($H_i \subseteq H_{u_1} \cup H_{u_2}$ with $W_{u_1} = W_{u_2} = W_i + \operatorname{span}_{\mathbb{F}_2}\{a\}$), terminating at the root $H_{\text{root}} = (\{0\}, 0) = V$.

Because $A_{p,q,v} \subseteq A_{p,q}$, every standard-CNF leaf is a single `weak_step` from its corresponding collision axiom $A_{p,q}$. Introducing only the collision axioms used by a standard-CNF refutation $P$ yields a bundled refutation `P.toBundled` of **exact size $2 \cdot P.\mathrm{size}$** (a multiplicative factor of $2$, not an additive $\binom{n+1}{2}$ overhead). Thus every lower bound for bundled `BphpDagResXor` transfers immediately to standard CNF `BphpCnfDagResXor`.

`BphpCnfDagResXor` still uses the model's resolution rule (both premises share the conclusion's linear part plus one form). `BphpResXorEmbedding.lean` removes that restriction: `StdResXorRefutation` is textbook syntactic Res(⊕) — linear clauses as lists of literals, CNF axioms, the rule `C ∨ (f = 0)`, `D ∨ (f = 1)` ⊢ `C ∨ D` with arbitrary `C`, `D`, and semantic weakening — and `stdResXorEmbed` turns any such refutation with $S$ lines into a `BphpDagResXor` refutation with $3S$ nodes. The headline bound `bphp_std_res_xor_superpoly` is stated for this system.

### 1. Unconditional Superpolynomial Lower Bound (`bphp_general_dag_res_xor_superpoly`, `bphp_cnf_dag_res_xor_superpoly`)
For every constant degree $C \in \mathbb{N}$, there exists $\ell_0 \in \mathbb{N}$ such that for every $\ell \ge \ell_0$ and every Unrestricted General `DAG Res(⊕)` refutation $P$ of either bundled or standard CNF $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$,
$$P.\mathrm{size} \ge (2^\ell)^C = n^C.$$

### 2. Explicit $n^{\Omega(\log \log n)}$ & Exact Binomial Bounds (`bphp_general_dag_res_xor_binom_lb`, `bphp_general_dag_res_xor_superpoly_explicit`, and `bphp_cnf_*`)
For every $\ell \ge 240$, setting $W = \ell^2$, $\tau = \lfloor \ell / 3 \rfloor$, $d = \lfloor \ell / 4 \rfloor$, $\mathrm{maxC} = \lfloor W / \tau \rfloor$, $t = \lfloor \log_2(\mathrm{maxC}^2) \rfloor + 1$, $\Delta = t \cdot \mathrm{maxC} = O(\ell \log \ell)$, and $W_{\mathrm{prom}} = W + \Delta$:
$$\sum_{i=0}^{d-1} \binom{W_{\mathrm{prom}} + d}{i} \;\le\; P.\mathrm{size} \cdot \sum_{i=0}^{d-1} \binom{\Delta + d}{i} \quad (\text{bundled}), \qquad \sum_{i=0}^{d-1} \binom{W_{\mathrm{prom}} + d}{i} \;\le\; 2 P.\mathrm{size} \cdot \sum_{i=0}^{d-1} \binom{\Delta + d}{i} \quad (\text{standard CNF}),$$
and hence for every $q \in \mathbb{N}$ with $q(\Delta + d) \le W_{\mathrm{prom}} + 1$,
$$q^{d - 1} \;\le\; d \cdot P.\mathrm{size} \quad (\text{bundled}), \qquad q^{d - 1} \;\le\; 2 d \cdot P.\mathrm{size} \quad (\text{standard CNF}).$$
Since $(W_{\mathrm{prom}} + 1)/(\Delta + d) = \Theta(\ell / \log \ell)$ and $d = \Theta(\ell)$, both encodings satisfy
$$P.\mathrm{size} \;\ge\; \left(\frac{\ell}{O(\log \ell)}\right)^{\Omega(\ell)} \;=\; n^{\Omega(\log \log n)}.$$

### 3. Arbitrary-$N$ Capped Subspace-Promotion Lower Bound (`subspace_promotion_lower_bound`)
As a standalone algebraic-combinatorial theorem over $\mathbb{F}_2^N$ (with **zero $N$-dependence** and **zero constant loss**): for any $N \ge W + d$ ($N \ge 1$), any $r \le W$, and any $K$ affine subspaces $E_1, \dots, E_K \subseteq \mathbb{F}_2^N$ of codimension $\ge r$ whose Capped $(1 - 2^{-d})$-Promotion closure (with codimension cap $W$) equals all of $\mathbb{F}_2^N$,
$$\sum_{t=0}^{d-1} \binom{W + d}{t} \;\le\; K \cdot \sum_{t=0}^{d-1} \binom{W - r + d}{t}.$$

### 4. Gap-Free Quadratic Baseline (`bphp_general_dag_res_xor_quadratic_lb`, `bphp_cnf_dag_res_xor_quadratic_lb`)
For every $\ell \ge 24$ and every Unrestricted General `DAG Res(⊕)` refutation $P$ of $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$,
$$274 \cdot P.\mathrm{size} \;\ge\; 2^\ell (2^\ell + 1) \quad (\text{bundled}), \qquad 548 \cdot P.\mathrm{size} \;\ge\; 2^\ell (2^\ell + 1) \quad (\text{standard CNF}).$$

### 5. Weak BPHP: Any Number of Pigeons (`Weak.bphp_general_dag_res_xor_superpoly`, `Weak.bphp_std_res_xor_superpoly`)
The argument never counts axioms and Pillars 1–3 do not depend on $N$, so it carries over to the weak principle $\mathsf{BPHP}(m \to 2^\ell)$ unchanged. For every $C$ there is $\ell_0$ such that for every $\ell \ge \ell_0$ and **every $m \ge 2^\ell + 1$**, every bundled refutation, and every textbook syntactic Res(⊕) refutation of the $\mathsf{BPHP}(m \to 2^\ell)$ CNF, has at least $n^C$ lines. $\ell_0$ does not depend on $m$. See [Relation to Prior Work](#relation-to-prior-work) for how this relates to Braun's result.

---

## Proof Architecture (4 Pillars)

```mermaid
flowchart TD
    P1["Pillar 1: Char-2 Vandermonde-RM Code<br/>(Moore-matrix reduction over GF(2^N))"]
    P2["Pillar 2: Halving Reduction & Vandermonde Invariance<br/>(Exact Point-Promotion Bound: |B| >= 2^k * RM(W+d, d-1))"]
    P3["Pillar 3: Lifted-Hamming-Ball Subspace-Seed Lemma<br/>(Cancels 2^k cleanly -> N-free Subspace-Promotion Bound)"]
    P4["Pillar 4: Zero-Gap Supermodular Hall-Closure Filter<br/>(Linear-Hash Separation -> Truncation forces promClosure = univ)"]
    MT["Main Theorem: Unconditional n^{Omega(log log n)} Lower Bound<br/>for Unrestricted General DAG Res(oplus) on BPHP"]

    P1 --> P2 --> P3 --> MT
    P4 --> MT
```

1. **Characteristic-2 Vandermonde–Reed–Muller Dual Code (`VandermondeRmPromotion.lean`):**
   Over $K = \mathbb{F}_{2^N}$ ($k = N - W - d$), with an $\mathbb{F}_2$-linear injection $\lambda : \mathbb{F}_2^N \to K$, the invertible $k \times k$ Moore matrix $(\alpha_i^{2^a})$ reduces every monomial-power product $m(x)\lambda(x)^j$ ($\deg(m) \le W$, $j < 2^k$) into $\mathcal{S} = \operatorname{span}_K\{m_2(x_{k..N-1})\lambda(x)^j : \deg(m_2) \le W, j < 2^k\}$, bounding $\dim_K \mathcal{S}^\perp \ge 2^k \sum_{t < d} \binom{W+d}{t}$.
2. **Halving Reduction & Vandermonde Promotion Invariance (`VandermondeRmPromotion.lean`):**
   Every function $v \in \mathcal{S}^\perp$ has a promotion-closed zero set (by Vandermonde determinant non-singularity on every exact-codimension-$W$ affine subspace, lifted to codimension $\le W$ via the Halving Reduction Lemma), giving $|B| \ge 2^{N - W - d} \sum_{t < d} \binom{W+d}{t}$ whenever $\mathrm{promClosure}_{W,d}(B) = \mathbb{F}_2^N$.
3. **Lifted-Hamming-Ball Subspace-Seed Lemma (`VandermondeRmPromotion.lean`):**
   Each codimension-$r$ affine subspace $E \subseteq \mathbb{F}_2^N$ is generated under $(W, d)$-promotion by an explicit lifted Hamming ball $B_E \subseteq E$ of size $2^{N - W - d} \sum_{t < d} \binom{W - r + d}{t}$. Taking the union across $K$ subspaces cancels $2^{N - W - d}$ with zero constant loss.
4. **Zero-Gap Supermodular Hall-Closure Filter with Linear-Hash Separation (`BphpHallClosure.lean`, `BphpGeneralDagSuperpoly.lean`):**
   Truncating a refutation $P$ at codimension $W = \ell^2$, the supermodular Hall-closure $\mathrm{Cl}_\tau(H.W)$ ($\tau = \lfloor \ell/3 \rfloor$) is strictly monotone under `WEAK` (`hallClosure_mono`) and bounded in size by $\mathrm{maxC} = \lfloor W/\tau \rfloor$. At any putative `RES` crossing, adding $t \cdot |\mathrm{Cl}_\tau(H.W)| \le \Delta$ separating linear hash equations produces an affine subspace $K \subseteq H$ of codimension $\le W + \Delta$ whose non-promoted density exceeds the collision fraction on $\mathrm{Cl}_\tau(W')$, forcing $\mathrm{promClosure}_{W+\Delta, d}(U_0) = \mathbb{F}_2^N$.

---

## Repository Layout

| File | Description | Key Theorems |
| :--- | :--- | :--- |
| [`DagResXorSuperpoly/BphpHallClosure.lean`](DagResXorSuperpoly/BphpHallClosure.lean) | Pure-Mathlib supermodular Hall-closure engine | `dimInterVC_supermodular`, `exists_hallClosure`, `hallClosure_mono`, `dimInterVC_add_span_le` |
| [`DagResXorSuperpoly/BphpGeneralDagQuadratic.lean`](DagResXorSuperpoly/BphpGeneralDagQuadratic.lean) | Bundled `BphpDagResXor` model, upward-closed filter lemma & $\Omega(n^2)$ lower bound | `exists_res_crossing`, `filter_size_lower_bound`, `bphp_general_dag_res_xor_quadratic_lb` |
| [`DagResXorSuperpoly/VandermondeRmPromotion.lean`](DagResXorSuperpoly/VandermondeRmPromotion.lean) | Pillars 1–3: Char-2 Vandermonde–RM code, Moore reduction, Halving, Lifted-Hamming-Ball seeds | `mooreMatrix_det_ne_zero`, `point_promotion_lower_bound`, `exists_subspace_lifted_seed`, `subspace_promotion_lower_bound` |
| [`DagResXorSuperpoly/BphpGeneralDagSuperpoly.lean`](DagResXorSuperpoly/BphpGeneralDagSuperpoly.lean) | Pillar 4 & Bundled Main Theorems: Hall-closure hash filter, exact binomial & superpolynomial lower bounds | `bphp_truncation_forces_prom_univ`, `bphp_general_dag_res_xor_binom_lb`, `bphp_general_dag_res_xor_superpoly_explicit`, `bphp_general_dag_res_xor_superpoly` |
| [`DagResXorSuperpoly/BphpCnfTransfer.lean`](DagResXorSuperpoly/BphpCnfTransfer.lean) | Standard CNF `BphpCnfDagResXor` model, factor-2 simulation & transferred quadratic/superpoly bounds | `BphpCnfDagResXor.toBundled`, `bphp_cnf_dag_res_xor_quadratic_lb`, `bphp_cnf_dag_res_xor_binom_lb`, `bphp_cnf_dag_res_xor_superpoly_explicit`, `bphp_cnf_dag_res_xor_superpoly` |
| [`DagResXorSuperpoly/BphpResXorEmbedding.lean`](DagResXorSuperpoly/BphpResXorEmbedding.lean) | Textbook syntactic Res(⊕) on the BPHP CNF (linear clauses, resolution `C ∨ (f=0)`, `D ∨ (f=1)` ⊢ `C ∨ D`), factor-3 simulation & superpolynomial bound | `StdResXorRefutation`, `stdResXorEmbed`, `bphp_std_res_xor_superpoly` |
| [`DagResXorSuperpoly/WeakBphpSuperpoly.lean`](DagResXorSuperpoly/WeakBphpSuperpoly.lean) | Weak $\mathsf{BPHP}(m \to 2^\ell)$ for any $m \ge 2^\ell + 1$: bundled model, binomial & superpolynomial bounds | `Weak.bphp_general_dag_res_xor_binom_lb`, `Weak.bphp_general_dag_res_xor_superpoly` |
| [`DagResXorSuperpoly/WeakBphpResXorEmbedding.lean`](DagResXorSuperpoly/WeakBphpResXorEmbedding.lean) | Weak $\mathsf{BPHP}(m \to 2^\ell)$: textbook syntactic Res(⊕), factor-3 simulation & bound | `Weak.StdResXorRefutation`, `Weak.stdResXorEmbed`, `Weak.bphp_std_res_xor_superpoly` |
| [`scripts/audit_axioms.lean`](scripts/audit_axioms.lean) | Kernel `#print axioms` audit script for all 21 main declarations | Confirms strictly `[propext, Classical.choice, Quot.sound]` |
| [`scripts/verify_numerics.py`](scripts/verify_numerics.py) | Standalone Python constructive sanity check for Pillars 1–3 & parameter scaling | Zero external dependencies (Python 3 stdlib) |
| [`paper/preprint.md`](paper/preprint.md) | Full technical preprint (Markdown + LaTeX math) | Complete self-contained mathematical exposition |
| [`paper/preprint.tex`](paper/preprint.tex) | arXiv-ready LaTeX source of the preprint | Compilable with `pdflatex` / `xelatex` |

---

## Building & Auditing Locally

Requires [elan / Lean 4](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` via `lean-toolchain`).

```bash
# 1. Fetch prebuilt Mathlib oleans (recommended for fast first build)
lake exe cache get

# 2. Build the entire library
lake build DagResXorSuperpoly

# 3. Verify zero sorry / admit / native_decide / custom axioms
grep -rnE "\b(sorry|admit|native_decide)\b" DagResXorSuperpoly.lean DagResXorSuperpoly/
grep -rnE "^[[:space:]]*axiom[[:space:]]" DagResXorSuperpoly.lean DagResXorSuperpoly/

# 4. Run kernel #print axioms audit on all main theorems
lake env lean scripts/audit_axioms.lean

# 5. (Optional) Run standalone numerical constructive check
python3 scripts/verify_numerics.py
```

---

## Relation to Prior Work

**This is not the first superpolynomial bound for unrestricted DAG Res(⊕).** Kamil Braun, [*An exponential lower bound for the bit pigeonhole principle in resolution over parities*](https://arxiv.org/abs/2609.23015) (arXiv:2609.23015, September 2026), claims the much stronger bound $\exp(n/(32768\ell^2)) = 2^{\Omega(n/\log^2 n)}$ for every $\ell \ge 32$. It covers the same proof system (textbook Res(⊕) with semantic weakening, as in `StdResXorRefutation`) and the same CNF encoding of $\mathsf{BPHP}(2^\ell + 1 \to 2^\ell)$, so if correct it implies every bound here, and it came first. It is also Lean-formalized ([kbr-/math-research](https://github.com/kbr-/math-research)) and AI-assisted.

The proofs are independent and use unrelated methods: Braun goes through polynomial calculus with extension variables and a Razborov-style degree bound, while this repository uses Vandermonde–Reed–Muller dual codes and a supermodular Hall-closure filter on the affine subspaces themselves. This repository is offered as an independent second proof of a superpolynomial bound. Neither work has been peer reviewed, to our knowledge. Braun's theorem is stated for $n+1$ pigeons; reading its stated parameter conditions, it gives roughly $\exp(\Omega(n^2/(m\ell^2)))$ for $m$ pigeons and nothing once $m \gtrsim n^2/\ell^2$. Our bound (result 5) holds for every $m$, and we know of no earlier superpolynomial size bound for unrestricted DAG Res(⊕) on weak BPHP with $m \gg n^2$ pigeons. Earlier results covered only restricted refutations (tree-like, regular, bounded or near-quadratic depth); see §1.1 of the [preprint](paper/preprint.md).

---

## Preprint & Citation

Read the full mathematical write-up in [`paper/preprint.md`](paper/preprint.md) or compile [`paper/preprint.tex`](paper/preprint.tex).

```bibtex
@misc{kurhan2026dagresxorsuperpoly,
  author       = {Mert Kurhan},
  title        = {An Unconditional Superpolynomial Size Lower Bound for Unrestricted General DAG Res($\oplus$) via Characteristic-2 Vandermonde--Reed--Muller Codes and Supermodular Hall Closure},
  year         = {2026},
  howpublished = {\url{https://github.com/Conrtenor/dag-res-xor-superpoly}},
  note         = {Machine-verified in Lean 4 (v4.36.0 / Mathlib v4.36.0)}
}
```

## Acknowledgments & AI Assistance

This research, proof development, numerical verification, and Lean 4 formalization were carried out by **Mert Kurhan** with **Gemini** (Google DeepMind) assistance (`gemini-assisted`), combining human research direction with AI-assisted mathematical exploration, Python prototyping, and Lean 4 / Mathlib proof engineering. **Claude** (Anthropic) was used as an AI tool for an audit of the formal model's definitions, the Lean formalization of the textbook syntactic Res(⊕) system and its factor-3 simulation (`BphpResXorEmbedding.lean`), the generalization to any number of pigeons (`WeakBphp*.lean`), and the corresponding preprint sections (§1.1, §7.5, §7.6). The AI systems are tools, not authors; the author is Mert Kurhan. Every mathematical claim is independently machine-checked by the Lean 4 kernel (`scripts/audit_axioms.lean` and GitHub Actions CI).

## License

Released under the [Apache License 2.0](LICENSE). Copyright (c) 2026 Mert Kurhan.
