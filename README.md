# Reverse hypercontractivity on sparse slices

Peiwei Wu and Qian Peng  
December 28, 2026; expanded December 30, 2026  
Corresponding author Qian Peng · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Current paper source](main.tex) · [Earlier typeset version](main.pdf) · [Finite checks](verify.py) · [Archived proof files](https://zenodo.org/records/25701360)

The first release was December 28, 2026. The PDF here is the December 30 expansion as released (v1.1.0). The source contains further results described below. The numbering in this guide follows the source. The earlier PDF has 15 numbered results and does not include the new stability theorem or the sharpened bounds. Regenerate the PDF from the source before distributing them as a pair.

## Results

On the uniform family of $k$-subsets of $[n]$, let each unordered pair of labels exchange at rate $1/n$. The generator $\mathcal L_k$ has spectral gap one. For fixed finite real orders $q<p<1$, the reverse hypercontractivity time $T^-_{p,q}$ is the first time when the output $q$-mean dominates the initial $p$-mean for every positive input. Order zero denotes the geometric mean. For the walk making one uniform exchange per unit time, multiply all times by $k(n-k)/n$.

For $k\ge1$ and $k/n\to0$, Theorems 1, 2 and 9 give

$$
\begin{aligned}
T^-_{p,q}(\mathcal L_k)&=\tau(p,q)+O_{p,q}(k/n),\\
T^{\rm ran}_{p,q}(\mathcal L_k)&=K_{p,q}+O_{p,q}(k/n),\\
\int_q^p B_r(\mathcal L_k)\,dr&=I_{p,q}+O_{p,q}(k/n),
\qquad \tau(p,q)<K_{p,q}\le I_{p,q}.
\end{aligned}
$$

- A coupling of consecutive ranks transfers the sharp uniform resampling time $\tau$. No restriction on $k^2/n$ is needed. For $(1-p)(1-q)=1$ we have $\tau=-\log(1-p)$. Otherwise the rank-one deficit has order $1/n$, a consequence of [Correia's stronger resampling expansion](https://doi.org/10.5281/zenodo.25260786) also proved directly here.
- The last line integrates the optimal power-entropy costs at each order over all positive inputs. The middle line tests only heat trajectories, with one absolutely continuous time schedule for all inputs. A scalar differential equation determines $K$. Theorem 10 characterizes both equalities at finite size. For each fixed nontrivial finite irreducible reversible chain the spectral time is exact for every pair of orders sufficiently close to zero if and only if every gap eigenfunction has zero third moment under the stationary law. On every slice strictly below half rank the heat-flow bound is already strict.
- Theorem 11 compares the normalized power-entropy costs with those of one membership bit. The error is $O(\log\log n/(\log n)^2)$ uniformly over $1\le k<n$ and all real $r\le1$, and $O_\delta(\log n/n)$ for $\delta\le k/n\le 1-\delta$. The normalization is $(1-r)B_r$ for $r<1$, with inverse modified log-Sobolev rate at $r=1$. At half rank the time is $\frac12\log((1-q)/(1-p))+O_{p,q}(\log n/n)$.
- Theorem 14 classifies local stability at half rank. For the normalized edge energy with parameter $s\ge1$, arbitrarily small violations of the spectral entropy bound occur exactly at $n=4$ with $s(s-1)<1/4$ and at $n=6$ with $s=1$. The neighborhood can depend on $n,s$. Local stability leaves the global minimum undetermined.
- Theorem 15 bounds the excess of the threshold for functions of at most $d$ labels above the one-bit threshold by $C_{p,q}(d-1)/n$ at every nontrivial rank. This gives the one-bit limit on every sublinear block, and its first sparse correction for $d=o(k)$. Lemma 16 transfers a two-function reverse comparison under small relative changes of the joint law, independently of the alphabet sizes.

The proof for observed labels conditions on the two prefix words. Removing a hidden occupied and a hidden vacant label yields the exact regression coefficient for the next bit, and comparison of the jump rates controls it at a single common time. At limiting densities strictly between zero and one half the unrestricted time is still undetermined here. So is its first sparse correction for growing ranks.

## Version notes

The source retains statements 1–8 from the first release. Relative to the December 30 PDF, it extends the finite-chain equality test to heat-flow schedules and gives the third-moment criterion, replaces the uniform $o(1)$ entropy error by a rate, and inserts Theorem 14. The former Theorem 14 (now 15) covered $d=o(\sqrt n)$ at interior densities with error $O_{\delta,p,q}(d^2/n)$. Its separate comparison of joint probabilities and the perturbation lemma (now 16) remain in Section 8.

## Reproduction

The paper is self-contained in [main.tex](main.tex). Typeset it with Tectonic to generate [main.pdf](main.pdf). The checksum manifest covers the paper files, the verifier and the two citation metadata files. Refresh it whenever one of those files is replaced.

The verifier uses the Python 3.8 or later standard library, reads no external files and needs no network access. Run in this directory with assertions enabled.

~~~sh
python3 -B -W error verify.py
~~~

A successful run exits with status zero and ends with `PASS   all finite checks`.

## Verification scope

| Arithmetic | Calculation | Coverage |
| --- | --- | --- |
| Exact | Radial heat polynomials and the one-element extension | 189 distance identities for $2\le n\le14$ and all positive ranks through half rank. Each proposed heat polynomial satisfies the initial condition and the heat equation coefficient by coefficient. |
| Exact | Conditional matrices | 420 matrices across $z=e^{-t/n}\in\{1/2,9/10,99/100\}$. The program checks positivity, the deleted-kernel bound, both marginals and stochasticity after rescaling the correction. |
| Exact | Direct transpositions | 11,378 labeled gradient and killing rows through $n=10$. On the same 25 slices, the code counts the marked fiber marginals, directed exchange multiplicities, containment rates and the time conversion. |
| Floating point | Resampling | Scalar samples for conjugate orders, a violation at the quadratic bound off conjugacy, and six nonconjugate pairs with numerical contacts. The rank-one tests use one binary input per pair at $n=128,512,2048$. |
| Floating point | Entropy | 200 comparisons of a direct edge sum with the containment quotient on five slices, including order zero and $\pm10^{-5}$. The code also checks the marked entropy decomposition and the expansion near a constant. |
| Floating point | Integrated costs | Four exponent intervals, with endpoints or interior points at zero. Each comparison uses 61 orders and 257 input values for the scalar quotient and for binary tests with event masses $1/64$ and $1/256$. |

The finite grids give lower bounds on the maximum before rounding. They cannot locate all optimizers or certify strict separation. The proofs of the uniform estimates, strict inequality and limiting statements are analytic.

## Lean 4 formalization

The [archived Lean 4 supplement](https://github.com/zxcipo753/reverse-hypercontractivity-sparse-slices/releases/download/v1.0.0/slice-reverse-hypercontractivity-lean4-v1.0.0.tar) proves statements 1–8 unconditionally. These statements have the same mathematical content here. The supplement includes a direct proof of the strict gap in Theorem 2. Its statement map, verification record and replay instructions refer to the eight-result manuscript deposited with the archive.

Theorems 9–11, 14 and 15, Lemmas 12, 13 and 16, and the additional finite-rank and finite-alphabet estimates are analytic results outside that archive. Its recorded manuscript hash is for the first release. The verifier is unchanged. The finite tests above do not certify the new results.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
