# Reverse hypercontractivity on sparse slices

Peiwei Wu and Qian Peng  
December 28, 2026  
Corresponding author Qian Peng · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [Source](main.tex) · [Finite checks](verify.py) · [Cite this work](CITATION.cff) · [License](LICENSE)

**Version 1.1.3** · Manuscript dated December 28, 2026 · [Zenodo Concept DOI and Lean 4 archive](https://doi.org/10.5281/zenodo.25701359) (recording the [December 28 first preprint](https://doi.org/10.5281/zenodo.25701360) and the [December 30 expansion](https://doi.org/10.5281/zenodo.25780767)).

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

- A coupling of consecutive ranks transfers the sharp uniform resampling time $\tau$. No restriction on $k^2/n$ is needed. For $(1-p)(1-q)=1$ we have $\tau=-\log(1-p)$. Otherwise the rank-one deficit has order $1/n$, by a direct argument. [Correia’s Theorems 2 and 3](https://doi.org/10.5281/zenodo.25260786) give the sharper expansion in the least atom. A first-order gain in correlation is divided by the limiting correlation when converted to a time deficit.
- The last line integrates the optimal power-entropy costs at each order over all positive inputs. The middle line tests only heat trajectories, with one absolutely continuous time schedule for all inputs. A scalar differential equation determines $K$. Theorem 10 characterizes both equalities at finite size. For each fixed nontrivial finite irreducible reversible chain the spectral time is exact for every pair of orders sufficiently close to zero if and only if every gap eigenfunction has zero third moment under the stationary law. On every slice strictly below half rank the heat-flow bound is already strict.
- Theorem 11 compares the normalized power-entropy costs with those of one membership bit. The error is $O(\log\log n/(\log n)^2)$ uniformly over $1\le k<n$ and all real $r\le1$, and $O_\delta(\log n/n)$ for $\delta\le k/n\le 1-\delta$. The normalization is $(1-r)B_r$ for $r<1$, with inverse modified log-Sobolev rate at $r=1$. At half rank the time is $\frac12\log((1-q)/(1-p))+O_{p,q}(\log n/n)$.
- Theorem 14 classifies local stability at half rank. For the normalized edge energy with parameter $s\ge1$, arbitrarily small violations of the spectral entropy bound occur exactly at $n=4$ with $s(s-1)<1/4$ and at $n=6$ with $s=1$. The neighborhood can depend on $n,s$. Local stability leaves the global minimum undetermined.
- Theorem 15 bounds the excess of the threshold for functions of at most $d$ labels above the one-bit threshold by $C_{p,q}(d-1)/n$ at every nontrivial rank. This gives the one-bit limit on every sublinear block. The endpoint values are limits from $0<k/n<1$. The first sparse correction agrees with the one-bit term when $k/n\to0$ and $d=o(k)$. Lemma 16 transfers a two-function reverse comparison under small relative changes of the joint law, independently of the alphabet sizes.

The proof for observed labels conditions on the two prefix words. Removing a hidden occupied and a hidden vacant label yields the exact regression coefficient for the next bit, and comparison of the jump rates controls it at a single common time. At limiting densities strictly between zero and one half the unrestricted time is still undetermined here. So is its first sparse correction for growing ranks.

## Publication history

- [December 28, 2026 · v1.0.0](https://doi.org/10.5281/zenodo.25701360) introduced the coupling at consecutive ranks and the strict gap between the sparse threshold and the integrated power-entropy cost.
- [December 30, 2026 · v1.1.0](https://doi.org/10.5281/zenodo.25780767) treated common schedules on heat trajectories, equality for finite chains and comparison with one bit across ranks. The initial block estimate was $O_{\delta,p,q}(d^2/n)$ at interior densities.
- [December 30, 2026 · v1.1.1](https://github.com/zxcipo753/reverse-hypercontractivity-sparse-slices/tree/v1.1.1) sharpened the block estimate to $O_{p,q}((d-1)/n)$ at every nontrivial rank. The source also gives the near-zero criterion and the local stability classification at half rank.
- [December 31, 2026 · v1.1.2](https://github.com/zxcipo753/reverse-hypercontractivity-sparse-slices/tree/v1.1.2) brought the PDF into agreement with the expanded source, including the classification in Theorem 14.
- January 2, 2027 · v1.1.3 provides expository revisions and the updated Lean 4 archive (`slice-reverse-hypercontractivity-lean4-v113.tar.gz`) pinned to this manuscript and `verify.py`.

## Reproduction

Build [main.pdf](main.pdf) from [main.tex](main.tex) with `SOURCE_DATE_EPOCH=1798416000 tectonic --chatter minimal main.tex`. The epoch fixes the manuscript date. [SHA256SUMS.txt](SHA256SUMS.txt) covers the source, PDF, verification program, README, citation file and license.

The verifier uses the Python 3.8 or later standard library, reads no external files and needs no network access. Run in this directory with assertions enabled.

~~~sh
python3 -I -B -W error verify.py
~~~

A successful run exits with status zero and ends with `PASS   all finite checks`.

## Verification scope

| Arithmetic | Calculation | Coverage |
| --- | --- | --- |
| Exact | Radial heat polynomials and the one-element extension | 189 distance identities for $2\le n\le14$ and all positive ranks through half rank. Each proposed heat polynomial satisfies the initial condition and the heat equation coefficient by coefficient. |
| Exact | Conditional matrices | 420 matrices across $z=e^{-t/n}\in\{1/2,9/10,99/100\}$. The program checks positivity, the deleted-kernel bound, both marginals and stochasticity after rescaling the correction. |
| Exact | Direct transpositions | 11,378 labeled gradient and killing rows through $n=10$. On the same 25 slices, the code counts the marked fiber marginals, directed exchange multiplicities, containment rates and the time conversion. |
| Floating point | Resampling | Scalar samples for conjugate orders, a violation at the quadratic bound off conjugacy, and six nonconjugate pairs with numerical contacts. The rank-one tests use one binary input per pair at $n=128,512,2048$. |
| Floating point | Entropy | 200 comparisons of a direct edge sum with the containment quotient on five slices, including order zero and $\pm10^{-5}$. The program checks the marked entropy decomposition and the slope of $J_r(x)$ at $x=1$. |
| Floating point | Integrated costs | Four exponent intervals, with endpoints or interior points at zero. Each comparison uses 61 orders and 257 input values for the scalar quotient and for binary tests with event masses $1/64$ and $1/256$. |

In exact arithmetic a grid maximum gives a lower bound on the pointwise supremum. The floating-point trapezoidal sums have no certified error sign. They do not establish strict separation, locate every optimizer or solve the schedule equation.

## Lean 4 companion

The Lean 4 development rooted at `SliceRevHyper.lean` formalizes the 16 numbered theorems, propositions, and lemmas against this `v1.1.3` manuscript (`main.tex` and `verify.py`). For Theorem 11 the formal proof uses $\log n\ge10^{10}$ and coefficient $21{,}000{,}000$ as sufficient choices. Informal remarks and the finite checks in `verify.py` lie outside the formalization.

The companion archive on Zenodo (`slice-reverse-hypercontractivity-lean4-v113.tar.gz`, 47,085,518 bytes, SHA-256 `33fd83e8d69902235dbe6a77b97a301246524ad20f0e9c944d33981f5e15de76`, MD5 `6da4cc94872f60c1d5f34a1a2e1a7682`) packages 120 proof modules (plus 1 library entry point and 2 inspection files, 123 `.lean` files total), 582 public theorems, and 55,226 exported kernel declarations verified with standard axioms only (`[Classical.choice, Quot.sound, propext]`), together with `scope.log`, `verification.json`, and replay records.

To verify the archive alongside this repository, extract it into a `lean4/` subdirectory and run the checksum and scope checks:

```sh
mkdir -p lean4
tar -xzf slice-reverse-hypercontractivity-lean4-v113.tar.gz -C lean4
(cd lean4 && shasum -a 256 -c SHA256SUMS && OMP_NUM_THREADS=1 python3 -I -B -W error check_scope.py && OMP_NUM_THREADS=1 python3 -I -B -O -W error check_scope.py)
```

## License

The manuscript and the accompanying verification program are distributed under [Creative Commons Attribution 4.0 International](LICENSE).

## AI Disclosure

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
