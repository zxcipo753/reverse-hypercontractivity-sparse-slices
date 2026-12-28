# Reverse hypercontractivity on sparse slices

**Peiwei Wu, Qian Peng** · v1.0.0 · December 28, 2026

Sole corresponding author **Qian Peng** · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au) · [Author metadata](formalization.yaml)

[Zenodo preprint](https://doi.org/10.5281/zenodo.25701360) · [Source repository](https://github.com/zxcipo753/reverse-hypercontractivity-sparse-slices) · [Challenge](SliceRevChallenge.lean) · [Solution](SliceRevSolution.lean) · [Comparison](comparator.json)

Pick a uniform $k$-subset of $n$ labels and let every unordered pair exchange at rate $1/n$.
How long does the walk need to raise the $q$-mean of **every** strictly positive input to at least its initial $p$-mean?
A single label already gives a test. Its presence has probability $k/n$ and evolves by resampling at rate one.
Theorem 1 controls the additional time that functions of the entire set can require. Write $\tau$ for the sharp time that works for one-coordinate resampling across all finite full-support laws. Order zero denotes the geometric mean.

For fixed finite real $q<p<1$, with $1\le k\le n/2$ and $k/n\to0$, the two time estimates are

$$
T^-_{p,q}(L_k)=\tau(p,q)+O_{p,q}(k/n),\qquad
\int_q^p B_r(L_k)\,dr=I_{p,q}+O_{p,q}(k/n),\qquad
\tau(p,q)< I_{p,q}.
$$

The second time comes from optimizing the power-entropy inequality separately at every order over all positive inputs.
The strict inequality compares the **limits**. It holds even for intervals containing zero.
For example, $p=1/2$ and $q=-1$ give conjugate orders. The threshold tends to $\log 2$ while the integrated cost tends to a strictly larger number.

## Why the distinction matters

For probabilists studying Bernoulli–Laplace diffusion, exclusion processes and the Johnson graph, the issue is whether conditioning a sample to have fixed size changes the sharp resampling time. There is no bound on $k^2/n$ in this result. At $k=\lfloor n^{2/3}\rfloor$, independent draws are almost certain to repeat a label, yet the error still tends to zero. For analysts working with Markov semigroups, Theorem 2 quantifies the loss incurred by optimizing a derivative bound over fresh inputs at each order.

### Comparison with prior results

These comparisons expand on §1.3 of [Wu and Peng, v1.0.0](https://doi.org/10.5281/zenodo.25701360). Novelty and priority remain undetermined.

- **Sufficient times.** [Mossel, Oleszkiewicz and Sen](https://doi.org/10.1007/s00039-013-0229-4) give $\log((1-q)/(1-p))$ for resampling and its products, with improvements when $q<p\le0$ or $0\le q<p<1$ ([preprint](https://arxiv.org/abs/1108.1210v5), Corollary 1.11 and Theorem 1.12). Their simple-semigroup argument tests a prescribed correlation in the variable $x-1$. Lemma 3 optimizes the scalar test below. The differential comparison here allows an integrable majorant varying with the order.
- **Sharp resampling.** [T. Correia (Tomás Correia), v2.0](https://doi.org/10.5281/zenodo.25260786), Theorem 2, reduces the finite-law threshold to the least mass $m$ after a possible change to dual orders. Theorem 3 gives the sharp uniform correlation and, off conjugacy, $R_m=\rho_*+c_{p,q}m+O_{p,q}(m^2)$ with $c_{p,q}>0$. At $m=1/n$, taking negative logarithms gives the order of the rank-one time gap. Wu and Peng §§2–2.1 prove the needed estimates directly on both sides of $x=1$. The adaptation in §3 transfers the uniform comparison to dependent sampling without replacement. The exact least-mass formula, expansion coefficient and product theorem are outside this formalization.
- **Type classes.** [Liu](https://doi.org/10.1109/TIT.2020.3041791) projects random transpositions of permutations onto type classes. A binary word of weight $k$ records a slice by its occupied positions. In the [preprint](https://arxiv.org/abs/1805.03367v2), Appendix VI.A–B, (100) sums over ordered pairs, so its $e^{tL_n}$ acts here as $e^{-2tL_k}$. Thus (103) and (106) give a sufficient time $2\log((1-q)/(1-p))$ in our units.
- **Multislices.** At the same unordered rate $1/n$, [Salez](https://doi.org/10.5802/ahl.99), Remark 1.2 and Lemma 1.3, gives Poincaré constant one and modified log-Sobolev constant at most one. The latter gives $C=4$ as a valid constant in Definition 1.3 of the Mossel–Oleszkiewicz–Sen preprint, so their Theorem 1.10 yields the sufficient time $\log((1-q)/(1-p))$. We recover the binary Poincaré result directly by exchange differences and the centered indicator. The slice time and cost results identify two distinct sparse limits at multiplicative constant one in the mean inequality.

## Objects in the Challenge

A `Law` on a finite type assigns strictly positive real weights summing to one. Write $\pi f$ for expectation, $\langle f,g\rangle_\pi=\pi(fg)$ and $\mathcal E_L(f,g)=\langle f,Lg\rangle_\pi$. A `RevGenerator` has nonpositive off-diagonal entries, zero row sums and detailed balance. Its heat operator is the matrix exponential $H_t=\exp(-tL)$ acting on column vectors. For $f>0$,

$$
M_r(f)=(\pi f^r)^{1/r}\ (r\ne0),\qquad M_0(f)=\exp(\pi\log f),\qquad
T^-_{p,q}(L)=\inf\{t\ge0:\ \forall f>0,\ M_q(H_tf)\ge M_p(f)\}.
$$

All logs are natural. `Slice n k` consists of finsets of cardinality $k$ in `Fin n`. Relabeling by the transposition $S_{xy}$ gives
$L_k=n^{-1}\sum_{x<y}(I-S_{xy})$ under the uniform law. The preprint converts to rate-one exchange time by multiplying by $k(n-k)/n$. The statements use the displayed transposition normalization throughout.

### Resampling and the threshold

With $\Pi f=\pi f$, write $R_\rho f=\Pi f+\rho(f-\Pi f)$. Put $F_r(x)=(x^r-1)/r$ for nonzero $r$, $F_0(x)=\log x$, $\Psi_r(x)=x-1-F_r(x)$ and $\Delta_\rho(x)=\Psi_p(x)-\Psi_q(1+\rho(x-1))$. Then

$$
\rho_*=\sup\{\rho\in[0,1]:\ \forall x>0,\ \Delta_\rho(x)\ge0\},\qquad
\rho_0=\sqrt{(1-p)/(1-q)},\qquad \tau=-\log\rho_* .
$$

The feasibility theorem below justifies using the maximum in the paper. For $q<p<1$, Lemma 3 shows that $\rho_*$ works for every finite law. Lemma 4 rules out any larger fixed correlation by taking the rare mass to zero. Since $e^{-t(I-\Pi)}=R_{e^{-t}}$, this gives the stated uniform time. A particular finite law can have a smaller threshold. The orders are conjugate when $(1-p)(1-q)=1$.

### All-input cost

For $r<1$, `powerEntropyCost` is the supremum over positive nonconstant $u$ of

$$
\frac{\operatorname{Ent}_\pi(u^r)}{r^2[-\mathcal E_L(u,u^{r-1})]}\quad(r\ne0),\qquad
\frac{\operatorname{Var}_\pi(\log u)}{2[-\mathcal E_L(u,1/u)]}\quad(r=0).
$$

Here $\operatorname{Ent}_\pi(h)=\pi(h\log h)-(\pi h)\log(\pi h)$ and $\operatorname{Var}_\pi(g)=\pi((g-\pi g)^2)$.
Times and costs lie in `ℝ≥0∞`. Empty time sets give infinity, positive numerators over zero give infinity, and the empty supremum on a singleton gives zero. A singleton also has time zero. For $L=0$ on two states both quantities are infinite in the stated order ranges. The cost bounds establish finiteness on the relevant slices before the real-valued integral is interpreted. The general integral theorem requires this explicitly.

The scalar comparison uses $\psi(v)=v\log v-v+1$ and $W_r(x)=(x-1)(1-x^{r-1})$. For $x>0$ set

$$
J_r(x)=\frac{\psi(x^r)}{r^2 W_r(x)},\qquad B(r)=\sup_{x>0}J_r(x),\qquad I_{p,q}=\int_q^p B(r)\,dr .
$$

Use $J_r(1)=1/[2(1-r)]$ and $J_0(x)=(\log x)^2/[2W_0(x)]$ for $x\ne1$.
The single-label lower bound in §4.4, for $\varepsilon=k/n$, $0<x\ne1$ and $0\ne r<1$, is

$$
\frac{J_r(x)}{1-\varepsilon}
\left(1-\frac{\psi(1+\varepsilon(x^r-1))}{\varepsilon\psi(x^r)}\right)
\le B_r(L_k).
$$

### One-element extension

In Lemma 6 the Lean rank $k$ is the paper's $i-1$. Given $A,B$ at that rank, write $D_A=[n]\setminus A$, $D_B=[n]\setminus B$, $C=D_A\cap D_B$, $c=|C|$ and $m=n-k$. For $2k+2\le n$ choose distinct $u,v\in C$. The deleted walk omits transpositions meeting either label and retains the denominator $n$. With $P_{k,t}=\exp(-tL_k)$, for $t>0$ put

$$
b_{AB}=e^{-t}\frac{P^{(-uv)}_{k,t}(A,B)}{P_{k,t}(A,B)},\qquad
T_{AB}(x,y)=\frac1m+\frac{b_{AB}}m\,\mathbf1_{\{x,y\in C\}}(c\mathbf1_{\{x=y\}}-1).
$$

For a rank-$(k+1)$ function $f$, let $f_A(x)=f(A\cup\{x\})$. The extension identity is

$$
\langle f,P_{k+1,t}g\rangle_{k+1}
=\mathbb E_{A,B}\langle f_A,T_{AB}g_B\rangle_{D_A},
$$

where $A$ is uniform, $B$ follows $P_{k,t}(A,\cdot)$ and each inner product uses its indicated uniform law. The full kernel is positive for $t>0$. Although Lean division is total, the extension result only uses the ratio in this range.

## Declaration map

These tables follow [comparator.json](comparator.json) in order. All names have prefix `SliceRevHyper.`. File links point to the proof modules. Section and result numbers refer to the [December 28, 2026 text](https://github.com/zxcipo753/reverse-hypercontractivity-sparse-slices/blob/v1.0.0/main.tex). The definitions have concrete values on both sides.

Of the 30 selections, 22 already appear in the companion’s `Statements.lean`. The first four rows below and the four from `permSlice_card` through `existsAvoidPair` name facts proved inside the original constructions. Their section references identify the underlying objects. The eight numbered results start in the second table.

### Supporting statements

| Declaration | Source and precise claim | Proof |
| --- | --- | --- |
| `Law.uniform_sum` | §1. On a nonempty finite type, assigning reciprocal cardinality to every point gives total mass one. | [Basic](SliceRevHyper/Basic.lean) |
| `Law.twoPoint_pos` | §2. For $0<\varepsilon<1$, the weights $\varepsilon$ on true and $1-\varepsilon$ on false are strictly positive. | [Basic](SliceRevHyper/Basic.lean) |
| `Law.twoPoint_sum` | §2. For every real $\varepsilon$, the two weights $\varepsilon,1-\varepsilon$ sum to one. Positivity is separate. | [Basic](SliceRevHyper/Basic.lean) |
| `RevGenerator.resampling_valid` | §2. For every finite full-support law, $I-\Pi$ satisfies all three generator conditions. | [Markov](SliceRevHyper/Markov.lean) |
| `measurable_powerEntropyCost_Iio` | §4.1. For any finite reversible generator, the extended cost as a function of $r$ is measurable when set to zero for $r\ge1$. The proof of slice integrability then composes with `.toReal`. | [Differential](SliceRevHyper/Differential.lean) |
| `differential_ineq_bound` | §4.1. For $q<p<1$ and any finite reversible generator, take an interval-integrable real function $b$ with $b(r)\ge0$ and $b(r)\ge B_r(L)$ at every $r\in[q,p]$. Then $T^-\le\int_q^p b(r)\,dr$. | [Differential](SliceRevHyper/Differential.lean) |
| `revHyperTime_le_integral_cost` | §4.1. Take $b(r)=B_r(L)$ for $q<p<1$ assuming pointwise finiteness on the entire interval and interval integrability of the real values. | [Differential](SliceRevHyper/Differential.lean) |
| `rhoStar_mem_feasibleSet` | §1.1. For $p<1$ and any real $q$, the supremum belongs to the feasible set. | [Resampling](SliceRevHyper/Resampling.lean) |
| `integratedCostI_gt_tau` | §5. For every $q<p<1$ the scalar inequality is strict, $\tau<I_{p,q}$. | [ScalarCost](SliceRevHyper/ScalarCost.lean) |
| `slice_nonempty` | §1. A $k$-set exists for $k\le n$, including $k=0$. | [SliceCore](SliceRevHyper/SliceCore.lean) |
| `avoidSlice_nonempty` | §3.1. For distinct labels and $k+2\le n$ a $k$-set avoiding both exists. | [SliceCore](SliceRevHyper/SliceCore.lean) |
| `coAlphabet_nonempty` | §3.1. Every rank-$k$ set with $k<n$ has an unused label. | [SliceCore](SliceRevHyper/SliceCore.lean) |
| `permSlice_card` | §1. Every permutation of the labels maps a rank-$k$ set to a set of the same cardinality. | [SliceCore](SliceRevHyper/SliceCore.lean) |
| `sliceGen_valid` | §1. For $k\le n$, the transposition matrix satisfies the generator conditions under the uniform law. | [SliceCore](SliceRevHyper/SliceCore.lean) |
| `sliceGenAvoid_valid` | §3.1. For distinct deleted labels and $k+2\le n$, the restricted matrix satisfies the same conditions on the avoiding slice. | [SliceCore](SliceRevHyper/SliceCore.lean) |
| `existsAvoidPair` | §3.1. For $2k+2\le n$ and arbitrary endpoints $A,B$, the common complement contains two distinct labels. | [SliceExtension](SliceRevHyper/SliceExtension.lean) |
| `bCoeff_eq_any` | §3.1. Under that rank bound the expression for $b_{AB}$ agrees with every valid pair choice at any real $t$ under total division. | [SliceExtension](SliceRevHyper/SliceExtension.lean) |
| `sliceGen_poincare` | §3.2. For every $k\le n$ and real $f$, $\operatorname{Var}(f)\le\mathcal E_{L_k}(f,f)$. The endpoint slices are singletons. | [SliceExtension](SliceRevHyper/SliceExtension.lean) |
| `sliceGen_indicator_eigen` | §3.2. For $n>0$, $k\le n$ and each label, $L_k$ fixes its membership indicator minus $k/n$. This equation holds even for the zero vector at the endpoint ranks. For $0<k<n$ the vector is nonzero, giving gap one with Poincaré. | [SliceExtension](SliceRevHyper/SliceExtension.lean) |
| `sliceGen_rank_one_time_eq` | §2.1. For $n\ge1$ and all real $p,q$, the rank-one threshold equals that for uniform $n$-point resampling. The proof identifies the matrices via $i\mapsto\{i\}$. | [SliceExtension](SliceRevHyper/SliceExtension.lean) |
| `slice_cost_indicator_lower` | §4.4. For $1\le k\le n/2$, $r<1$ with $r\ne0$ and every positive $x\ne1$, the single-label expression above bounds the cost from below. The proof computes this exact quotient for the test input taking value $x$ on the event and one elsewhere. | [SliceCost](SliceRevHyper/SliceCost.lean) |

### Numbered results and joint statement

[Main.lean](SliceRevHyper/Main.lean) assembles the following nine statements. Here $q<p<1$ are fixed finite real orders except where a row gives its own range. Slice bounds use $1\le k\le n/2$ unless specified. All asymptotic constants can depend on the order pair.

| Declaration | Preprint and content | Main proof inputs |
| --- | --- | --- |
| `thm_slice` | Theorem 1, §1.1. $T^-\le\tau/(1-2(k-1)/n)$. For some $\delta,C>0$, whenever $k/n\le\delta$ the time is finite and its absolute error from $\tau$ is at most $Ck/n$. At conjugacy $\tau=-\log(1-p)$ and $T^-\ge\tau$ throughout the rank range. Otherwise positive multiples of $1/n$ bound $\tau-T^-(L_1)$ above and below for every $n\ge2$, ruling out uniform $o(k/n)$. | [SliceTime](SliceRevHyper/SliceTime.lean) |
| `thm_cost` | Theorem 2, §1.2 and §4.1. The cost is finite and differs from $B(r)$ by at most $Ck/n$ throughout $[q,p]$, for every admissible rank. It is interval integrable and bounds the time upon integration. The integral differs from $I_{p,q}$ by at most another constant times $k/n$, and $\tau<I_{p,q}$. | [SliceCost](SliceRevHyper/SliceCost.lean), [Differential](SliceRevHyper/Differential.lean), [ScalarCost](SliceRevHyper/ScalarCost.lean) |
| `lem_scalar` | Lemma 3, §2. $0<\rho_*\le\rho_0<1$, with equality of the correlations exactly at conjugacy. Otherwise there is a unique positive zero of $\Delta_{\rho_*}$ distinct from one, with positive second derivative. For every finite full-support law, $0\le\rho\le\rho_*$ and $f>0$, $M_q(R_\rho f)\ge M_p(f)$. | [Resampling](SliceRevHyper/Resampling.lean) |
| `lem_rare` | Lemma 4, §2. For masses $\varepsilon,1-\varepsilon$ in $(0,1)$ and $\rho\in[0,1]$, validity for every positive binary input forces $\rho\le\rho_0$. Some $C>0$ and $\varepsilon_0\in(0,1)$ give $\rho\le\rho_*+C\varepsilon$ whenever $\varepsilon<\varepsilon_0$ under the same hypotheses. | [RareAndRankOne](SliceRevHyper/RareAndRankOne.lean) |
| `prop_one` | Proposition 5, §2.1. Off conjugacy there is $c>0$ such that $\rho_*+c/n\le1$ is admissible for all positive inputs on the uniform $n$-point law, simultaneously for all $n\ge2$. Its generator has finite threshold with two-sided positive $1/n$ bounds on the shortfall from $\tau$. The rank-one identity above transfers this to the slice. | [RareAndRankOne](SliceRevHyper/RareAndRankOne.lean) |
| `lem_extend` | Lemma 6, §3.1. For $k\ge0$, $2k+2\le n$ and $t>0$, every $T_{AB}$ is nonnegative with row and column sums one, $0\le b_{AB}\le e^{-t(1-2k/n)}$, and the extension identity holds for all real $f,g$ at rank $k+1$. | [SliceExtension](SliceRevHyper/SliceExtension.lean) |
| `lem_B` | Lemma 7, §4.2. For $q\le p<1$, $B$ is continuous on $[q,p]$. Some $0<a<1<b$ give attainment and contain every maximizer in $[a,b]$ throughout the interval. $B(0)=1/2$. For every $r<1$ the resampling cost is at most $B(r)$ on every finite full-support law, and for $r\ne0$ one has $B(r)>1/[2(1-r)]$. | [ScalarCost](SliceRevHyper/ScalarCost.lean) |
| `prop_upper` | Proposition 8 and its proof, §4.3. For $r<1$, $B_r(L_k)\le B(r)(n/k)\sum_{j=1}^k(n-k+j)^{-1}\le B(r)/(1-k/n)$. The Lean statement includes the exact value $B_0(L_k)=1/2$ from the proof. | [SliceCost](SliceRevHyper/SliceCost.lean) |
| `main` | Combined statement. Poincaré for all $k\le n$, then the finite time bound, sparse time estimate, uniform cost estimate, integrability, time comparison, integrated error and strict limiting gap of Theorems 1–2. The conjugacy and sharpness clauses appear in `thm_slice`. | [Main](SliceRevHyper/Main.lean) |

The finite laws quantified inside Lemmas 3 and 7 use `α : Type`. The latter also carries `DecidableEq α` for the identity matrix. The three selected statements in [Differential](SliceRevHyper/Differential.lean) use `Type*` with `Fintype` and `DecidableEq`. The rank conditions are inequalities of natural numbers. Fractions and order parameters are real, with `ENNReal.ofReal` for bounds on extended quantities. In Lemma 7 the library result `scalarCostB_attained` proves boundedness above of the set defining the real supremum. The selected lemma gives attainment and the common compact interval.

## Proof structure and limits

[Basic](SliceRevHyper/Basic.lean) and [Markov](SliceRevHyper/Markov.lean) develop power means, reversible heat flow and extended thresholds. [SliceCore](SliceRevHyper/SliceCore.lean) intertwines the discrete gradient with the deleted generator and bounds the killed heat kernel by matrix comparison. [SliceExtension](SliceRevHyper/SliceExtension.lean) uses the gradient identity to recover the correction missing from two independent marks. [SliceTime](SliceRevHyper/SliceTime.lean) combines the resulting transition with concavity and nested means to induct on rank. The single-coordinate test supplies the converse estimate.

[Differential](SliceRevHyper/Differential.lean) restricts the cost supremum to a countable family of rational vectors for measurability and treats the derivative at order zero separately. [SliceCost](SliceRevHyper/SliceCost.lean) conditions on a marked member for the harmonic bound and uses the indicator lower bound with compact maximizers for the opposite estimate. In [ScalarCost](SliceRevHyper/ScalarCost.lean) strictness follows at conjugacy by integrating the local gap. Off conjugacy, equality would force the path from the nontrivial scalar contact to maximize the quotient along the order interval. On an open subinterval avoiding zero this would make the logarithm a rational function, which the proof excludes. These intermediate arguments, including the derivative formulas, are library results unless listed separately above.

The comparison excludes the literature discussion in §1.3, the small-time diagonal sharpness remark about $b_{AA}$ in §3, the general closed-endpoint remark about admissible times, and the concluding finite checks. The separate `verify.py` experiments supply no proof assumptions. The dense limit, general finite optimizers, the best error for growing ranks and inequalities restricted to inputs already smoothed by the heat flow remain outside the claims. The selected time estimates stop at half rank.

## Provenance and verification scope

This repository contains the proof development from the authors’ [v1.0.0 Lean companion](https://github.com/zxcipo753/reverse-hypercontractivity-sparse-slices/releases/download/v1.0.0/slice-reverse-hypercontractivity-lean4-v1.0.0.tar). Its scope record identifies the manuscript by SHA-256 `ec373024ebce54eb41c0968056cdc468f40cb19c89e99510085c9e7e0d277454`. The port uses public modules, explicit witnesses for rank constraints and named lemmas for the proof fields of the concrete laws and generators. Both sides use the same 22 Mathlib imports listed in [Library](SliceRevHyper/Library.lean). The Challenge imports them directly. The Solution re-exports [SliceRevHyper](SliceRevHyper.lean) and never imports the Challenge.

- Lean `leanprover/lean4:v4.35.0` and [Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) are pinned. The two default libraries treat warnings as errors.
- The separate Challenge has 30 theorem statements with one intentional `by sorry` per statement. Three elementary rank lemmas carry the same term proofs in both modules. All definitions are specified, including the choice of an avoiding pair whose independence is proved. The comparison permits only `propext`, `Quot.sound` and `Classical.choice`.
- The authors’ archived verification covers the original companion. A separate **unsandboxed** run of this port reports successful builds, Comparator exit zero and acceptance by Lean default, Lean paranoid, lean4lean, NanoDa, con-leche and con-ron. The log lists the same 30 selections on both sides and contains no commit identifier.
- Codex conducted a static pre-submission review of the declarations, definitions, proof sources and references. No independent human review of the port, protected verification, Palomar review or registration is claimed.

Peiwei Wu and Qian Peng report conceiving the research program, shaping the mathematical framework and proof strategy, and reviewing and revising the manuscript and formalization scope. They credit Antigravity and Codex with proof exploration, Lean formalization, verification scripting and drafting. Codex prepared this module port, statement file, configuration, documentation and static checks. The [metadata](formalization.yaml) records the distinction between the original work and this preparation.

The [MIT license](LICENSE) covers this repository snapshot. The [original Zenodo release](https://doi.org/10.5281/zenodo.25701360) carries [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cited works and external dependencies retain their own terms.
