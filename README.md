# Reverse hypercontractivity on sparse slices

Peiwei Wu and Qian Peng  
December 28, 2026  
Corresponding author Qian Peng · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Paper](main.pdf) · [Source](main.tex) · [Finite checks](verify.py) · [Concept DOI](https://doi.org/10.5281/zenodo.25701359) · [v1.0.0](https://doi.org/10.5281/zenodo.25701360) · [v1.1.0](https://doi.org/10.5281/zenodo.25780767)

The v1.1.2 PDF and source contain the same 16 numbered results. The companion archive is `slice-reverse-hypercontractivity-lean4-e2e-v112.tar.gz`.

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

- A coupling of consecutive ranks transfers the sharp uniform resampling time $\tau$. No restriction on $k^2/n$ is needed. For $(1-p)(1-q)=1$ we have $\tau=-\log(1-p)$. Otherwise the rank-one deficit has order $1/n$, as also follows from [Correia’s sharper resampling expansion](https://doi.org/10.5281/zenodo.25260786). We prove the rank-one estimate directly.
- The last line integrates the optimal power-entropy costs at each order over all positive inputs. The middle line tests only heat trajectories, with one absolutely continuous time schedule for all inputs. A scalar differential equation determines $K$. Theorem 10 characterizes both equalities at finite size. For each fixed nontrivial finite irreducible reversible chain the spectral time is exact for every pair of orders sufficiently close to zero if and only if every gap eigenfunction has zero third moment under the stationary law. On every slice strictly below half rank the heat-flow bound is already strict.
- Theorem 11 compares the normalized power-entropy costs with those of one membership bit. The error is $O(\log\log n/(\log n)^2)$ uniformly over $1\le k<n$ and all real $r\le1$, and $O_\delta(\log n/n)$ for $\delta\le k/n\le 1-\delta$. The normalization is $(1-r)B_r$ for $r<1$, with inverse modified log-Sobolev rate at $r=1$. At half rank the time is $\frac12\log((1-q)/(1-p))+O_{p,q}(\log n/n)$.
- Theorem 14 classifies local stability at half rank. For the normalized edge energy with parameter $s\ge1$, arbitrarily small violations of the spectral entropy bound occur exactly at $n=4$ with $s(s-1)<1/4$ and at $n=6$ with $s=1$. The neighborhood can depend on $n,s$. Local stability leaves the global minimum undetermined.
- Theorem 15 bounds the excess of the threshold for functions of at most $d$ labels above the one-bit threshold by $C_{p,q}(d-1)/n$ at every nontrivial rank. This gives the one-bit limit on every sublinear block, and its first sparse correction for $d=o(k)$. Lemma 16 transfers a two-function reverse comparison under small relative changes of the joint law, independently of the alphabet sizes.

The proof for observed labels conditions on the two prefix words. Removing a hidden occupied and a hidden vacant label yields the exact regression coefficient for the next bit, and comparison of the jump rates controls it at a single common time. At limiting densities strictly between zero and one half the unrestricted time is still undetermined here. So is its first sparse correction for growing ranks.

## Changes from v1.1.1 to v1.1.2

The PDF now matches the expanded source, including the local stability classification in Theorem 14. The formalization paragraph describes the companion proofs. The mathematical statements and their proofs in the source are unchanged.

## Reproduction

Build [main.pdf](main.pdf) from [main.tex](main.tex) with `SOURCE_DATE_EPOCH=1798416000 tectonic --chatter minimal main.tex`. The checksum manifest covers the source, PDF, verifier, README and citation file.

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

The companion development proves the 16 displayed results, including the strict gap in Theorem 2 and the finite-chain equivalences in Theorem 10. For the all-rank bound in Theorem 11, the proof uses the sufficient threshold $\log n\ge 10^{10}$ and coefficient $21{,}000{,}000$. The proof of Theorem 14 covers the boundary $s(s-1)=1/4$ at four sites.

The archive's `SCOPE.md` maps the statements to their Lean proofs and distinguishes additional observations in the text. Informal remarks and the checks in `verify.py` lie outside the formalization.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
