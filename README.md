# Reverse hypercontractivity on sparse slices

Peiwei Wu and Qian Peng  
December 28, 2026  
Corresponding author Qian Peng · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact verification program](verify.py) · [Lean 4 companion](https://github.com/zxcipo753/reverse-hypercontractivity-sparse-slices/releases/download/v1.0.0/slice-reverse-hypercontractivity-lean4-v1.0.0.tar)

## Results

On the uniform family of $k$-subsets of $[n]$, let each unordered pair of labels exchange at rate $1/n$. This generator $\mathcal L_k$ has spectral gap one. For $1\le k\le n/2$, $k/n\to0$, and fixed finite real orders $q<p<1$, the paper proves

$$
T^-_{p,q}(\mathcal L_k)=\tau(p,q)+O_{p,q}(k/n),
\qquad
\int_q^p B_r(\mathcal L_k)\,dr=I_{p,q}+O_{p,q}(k/n),
\qquad
I_{p,q}>\tau(p,q).
$$

The threshold is the infimum of times at which the output $q$-mean dominates the initial $p$-mean for every positive input. Order zero denotes the geometric mean. In rate-one exchange time, multiply the displayed times by $k(n-k)/n$. No assumption on $k^2/n$ is needed.

- Theorem 1 transfers the sharp uniform resampling time $\tau$ to the slice by coupling consecutive ranks. For conjugate orders $(1-p)(1-q)=1$, the limit is $-\log(1-p)$. Otherwise the rank-one difference $\tau-T^-_{p,q}(\mathcal L_1)$ has order $1/n$. The paper includes a short proof of this consequence of [Correia's stronger resampling expansion](https://doi.org/10.5281/zenodo.25260786).
- Theorem 2 compares the threshold with the integrated optimal power-entropy costs $B_r$ for all positive inputs at each order. The strict gap concerns the limiting times. Restricting the derivative inequality to inputs already smoothed by the heat kernel is a separate question.

The paper leaves the dense limit, general finite optimizers and the sharp error for growing ranks undetermined.

## Reproduction

Use Python 3.8 or later. The verifier uses only the standard library, reads no external files and needs no network access. Run from this directory.

~~~sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
~~~

A successful run exits with status zero and ends with `PASS   all finite checks`. Assertions must be enabled. To verify the distributed files before rebuilding the PDF, run

~~~sh
shasum -a 256 -c SHA256SUMS.txt
~~~

The manifest covers the manuscript, PDF, verifier, this guide and the citation metadata. The archive metadata and the manifest itself are excluded. Rebuild the paper with Tectonic.

~~~sh
tectonic main.tex
~~~

The creation timestamp can change the checksum of a rebuilt PDF.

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

The accompanying Lean 4 archive (`slice-reverse-hypercontractivity-lean4-v1.0.0.tar`, SHA-256 `dd9200d6cc864466fd7786c87f478b171347d272d5772b39d54a3408dce916d4`) formalizes unconditionally all eight numbered statements of the manuscript (Theorems 1–2, Lemmas 3–4 and 6–7, and Propositions 5 and 8) together with the foundational spectral-gap, differential-inequality, measurability, indicator lower-bound, and strict-separation arguments across 13 modules (229 public theorems, 47,820 exported declarations checked by `lake --wfail build`, `lean4checker`, and `nanoda_bin` using only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`). Extract the archive and see `LEAN_BUNDLE/SCOPE.md` for the exact statement map and replay instructions.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
