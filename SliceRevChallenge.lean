module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.AEMeasurableSequence
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Reverse hypercontractivity on sparse slices
For q < p < 1, compare the sparse threshold with integrated cost at rate 1/n per unordered pair. -/
@[expose] public section
open scoped BigOperators Matrix ENNReal
namespace SliceRevHyper
/-- Full-support probability weights on a finite set. -/
structure Law (α : Type*) [Fintype α] where
  prob : α → ℝ
  pos : ∀ x, 0 < prob x
  sum_one : ∑ x, prob x = 1
namespace Law
variable {α : Type*} [Fintype α]
/-- Expectation. -/ def expect (π : Law α) (f : α → ℝ) : ℝ := ∑ x, π.prob x * f x
/-- Weighted inner product. -/ def inner (π : Law α) (f g : α → ℝ) : ℝ := π.expect (fun x => f x * g x)
/-- Uniform weights sum to one. -/
theorem uniform_sum (α : Type*) [Fintype α] [Nonempty α] : (∑ _ : α, (Fintype.card α : ℝ)⁻¹) = 1 := by sorry
/-- Equal mass on each state. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : Law α :=
  ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), uniform_sum α⟩
/-- Both binary probabilities are positive. -/
theorem twoPoint_pos (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (b : Bool) : 0 < (if b then ε else 1 - ε) := by sorry
/-- The binary probabilities sum to one. -/
theorem twoPoint_sum (ε : ℝ) : (∑ b : Bool, if b then ε else 1 - ε) = 1 := by sorry
/-- Mass ε on true and 1 − ε on false. -/
def twoPoint (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : Law Bool := ⟨fun b => if b then ε else 1 - ε, twoPoint_pos ε h0 h1, twoPoint_sum ε⟩
end Law
section
variable {α : Type*} [Fintype α]
/-- Power mean of a positive input, geometric at zero. -/
noncomputable def powerMean (π : Law α) (r : ℝ) (f : α → ℝ) : ℝ := if r = 0 then Real.exp (π.expect (fun x => Real.log (f x)))
  else (π.expect (fun x => (f x) ^ r)) ^ r⁻¹
/-- Power increment, log at order zero. -/ noncomputable def powerF (r x : ℝ) : ℝ := if r = 0 then Real.log x else (x ^ r - 1) / r
/-- Tangent deficit of the power increment. -/ noncomputable def psiR (r x : ℝ) : ℝ := x - 1 - powerF r x
/-- Difference of deficits after resampling. -/ noncomputable def deltaRho (p q ρ x : ℝ) : ℝ := psiR p x - psiR q (1 + ρ * (x - 1))
/-- Quadratic correlation bound at one. -/ noncomputable def rhoZero (p q : ℝ) : ℝ := Real.sqrt ((1 - p) / (1 - q))
/-- Correlations passing every scalar test. -/ def feasibleSet (p q : ℝ) : Set ℝ := {ρ ∈ Set.Icc (0 : ℝ) 1 | ∀ x > 0, 0 ≤ deltaRho p q ρ x}
/-- Largest feasible correlation. -/ noncomputable def rhoStar (p q : ℝ) : ℝ := sSup (feasibleSet p q)
/-- Uniform resampling time. -/ noncomputable def tau (p q : ℝ) : ℝ := -Real.log (rhoStar p q)
/-- Conjugacy of orders. -/ def IsConjugate (p q : ℝ) : Prop := (1 - p) * (1 - q) = 1
/-- Resample with chance 1−ρ. -/ def resamplingOp (π : Law α) (ρ : ℝ) (f : α → ℝ) : α → ℝ := fun x => π.expect f + ρ * (f x - π.expect f)
/-- Entropy density. -/ noncomputable def psiEntropy (v : ℝ) : ℝ := v * Real.log v - v + 1
/-- Entropy relative to the mean. -/
noncomputable def entropy (π : Law α) (h : α → ℝ) : ℝ := π.expect (fun x => h x * Real.log (h x)) - π.expect h * Real.log (π.expect h)
/-- Mean squared deviation. -/ def variance (π : Law α) (g : α → ℝ) : ℝ := π.expect (fun x => (g x - π.expect g) ^ 2)
variable [DecidableEq α]
/-- Matrix exponential. -/ noncomputable def matExp (A : Matrix α α ℝ) : Matrix α α ℝ := NormedSpace.exp A
/-- Positive generator with zero row sums and detailed balance. -/
structure RevGenerator (π : Law α) where
  mat : Matrix α α ℝ
  offDiag_nonpos : ∀ x y, x ≠ y → mat x y ≤ 0
  row_sum_zero : ∀ x, ∑ y, mat x y = 0
  reversible : ∀ x y, π.prob x * mat x y = π.prob y * mat y x
/-- The same conditions on an explicit matrix. -/
def IsRevMatrix (π : Law α) (M : Matrix α α ℝ) : Prop := (∀ x y, x ≠ y → M x y ≤ 0) ∧ (∀ x, ∑ y, M x y = 0) ∧
  ∀ x y, π.prob x * M x y = π.prob y * M y x
namespace RevGenerator
variable {π : Law α}
/-- Heat kernel for t ≥ 0. -/ noncomputable def heatKernel (L : RevGenerator π) (t : ℝ) : Matrix α α ℝ := matExp ((-t) • L.mat)
/-- Heat flow on observables. -/ noncomputable def heatOp (L : RevGenerator π) (t : ℝ) (f : α → ℝ) : α → ℝ := L.heatKernel t *ᵥ f
/-- Bilinear energy. -/ def dirichlet (L : RevGenerator π) (f g : α → ℝ) : ℝ := π.inner f (L.mat *ᵥ g)
/-- Infimum of admissible times for all positive inputs, infinity if none. -/
noncomputable def revHyperTime (L : RevGenerator π) (p q : ℝ) : ℝ≥0∞ := sInf {t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧
    ∀ f : α → ℝ, (∀ x, 0 < f x) → powerMean π p f ≤ powerMean π q (L.heatOp s f)}
/-- Input cost with extended division and variance of the log at order zero. -/
noncomputable def powerEntropyQuotient (L : RevGenerator π) (r : ℝ) (u : α → ℝ) : ℝ≥0∞ :=
  if r = 0 then ENNReal.ofReal (variance π (fun x => Real.log (u x))) / ENNReal.ofReal (((2 : ℕ) : ℝ) * (-L.dirichlet u (fun x => (u x)⁻¹)))
  else ENNReal.ofReal (entropy π (fun x => (u x) ^ r)) / ENNReal.ofReal (r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1))))
/-- Supremum over positive nonconstant inputs, zero on a singleton. -/
noncomputable def powerEntropyCost (L : RevGenerator π) (r : ℝ) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ u : α → ℝ, (∀ x, 0 < u x) ∧ (∃ x y, u x ≠ u y) ∧ v = L.powerEntropyQuotient r u}
/-- Independent resampling satisfies the generator conditions. -/
theorem resampling_valid (π : Law α) : IsRevMatrix π (Matrix.of fun x y => (if x = y then 1 else 0) - π.prob y) := by sorry
/-- Identity minus stationary averaging. -/
def resamplingGen (π : Law α) : RevGenerator π := ⟨Matrix.of fun x y => (if x = y then 1 else 0) - π.prob y,
    (resampling_valid π).1, (resampling_valid π).2.1, (resampling_valid π).2.2⟩
end RevGenerator
/-- §4.1. Measurability below one, extended by zero. -/
theorem measurable_powerEntropyCost_Iio {π : Law α} (L : RevGenerator π) :
    Measurable (fun r : ℝ => if r < 1 then L.powerEntropyCost r else 0) := by sorry
/-- §4.1. Integrate any nonnegative integrable majorant. -/
theorem differential_ineq_bound {π : Law α} (L : RevGenerator π) {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    (b : ℝ → ℝ) (hb_nn : ∀ r ∈ Set.Icc q p, 0 ≤ b r) (hb_int : IntervalIntegrable b MeasureTheory.volume q p)
    (hb_ge : ∀ r ∈ Set.Icc q p, L.powerEntropyCost r ≤ ENNReal.ofReal (b r)) :
    L.revHyperTime p q ≤ ENNReal.ofReal (∫ r in q..p, b r) := by sorry
/-- §4.1. The integrated pointwise cost bounds the threshold when finite and integrable. -/
theorem revHyperTime_le_integral_cost {π : Law α} (L : RevGenerator π) {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    (hfin : ∀ r ∈ Set.Icc q p, L.powerEntropyCost r ≠ ⊤)
    (hint : IntervalIntegrable (fun r => (L.powerEntropyCost r).toReal) MeasureTheory.volume q p) :
    L.revHyperTime p q ≤ ENNReal.ofReal (∫ r in q..p, (L.powerEntropyCost r).toReal) := by sorry
end
/-- Scalar energy factor. -/ noncomputable def costW (r x : ℝ) : ℝ := (x - 1) * (1 - x ^ (r - 1))
/-- Scalar quotient continued at order zero and argument one. -/
noncomputable def costJ (r x : ℝ) : ℝ := if x = 1 then (((2 : ℕ) : ℝ) * (1 - r))⁻¹ else if r = 0 then (Real.log x) ^ 2 / (((2 : ℕ) : ℝ) * costW 0 x)
  else psiEntropy (x ^ r) / (r ^ 2 * costW r x)
/-- Best scalar cost. -/ noncomputable def scalarCostB (r : ℝ) : ℝ := sSup {v : ℝ | ∃ x > 0, v = costJ r x}
/-- Integrated scalar cost. -/ noncomputable def integratedCostI (p q : ℝ) : ℝ := ∫ r in q..p, scalarCostB r
/-- The supremal correlation is feasible. -/
theorem rhoStar_mem_feasibleSet {p q : ℝ} (hp1 : p < 1) : rhoStar p q ∈ feasibleSet p q := by sorry
/-- §5. Strict separation for every order pair. -/
theorem integratedCostI_gt_tau {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : tau p q < integratedCostI p q := by sorry

/-- Rank k subsets. -/ abbrev Slice (n k : ℕ) := {S : Finset (Fin n) // S.card = k}
/-- Sets avoiding two labels. -/ abbrev AvoidSlice (n k : ℕ) (u v : Fin n) := {S : Slice n k // u ∉ S.1 ∧ v ∉ S.1}
/-- Labels available for insertion. -/ abbrev CoAlphabet {n k : ℕ} (A : Slice n k) := {x : Fin n // x ∉ A.1}
lemma rankLE {n k : ℕ} (h : 2 * k ≤ n) : k ≤ n := (Nat.le_add_right k k).trans ((two_mul k).symm.le.trans h)
lemma nextRankLE {n k : ℕ} (h : 2 * k + 2 ≤ n) : k + 1 ≤ n := rankLE (k := k + 1) h
lemma deletedRankLE {n k : ℕ} (h : 2 * k + 2 ≤ n) : k + 2 ≤ n := (add_le_add (rankLE (k := k) (le_refl (2 * k))) (le_refl 2)).trans h
/-- Every admissible rank occurs. -/
theorem slice_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (Slice n k) := by sorry
/-- The avoiding slice is nonempty. -/
theorem avoidSlice_nonempty {n k : ℕ} {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) : Nonempty (AvoidSlice n k u v) := by sorry
/-- A nonfull set admits an insertion. -/
theorem coAlphabet_nonempty {n k : ℕ} (A : Slice n k) (hk : k < n) : Nonempty (CoAlphabet A) := by sorry
/-- Uniform measure at rank k. -/
noncomputable def sliceLaw (n k : ℕ) (hk : k ≤ n) : Law (Slice n k) := @Law.uniform (Slice n k) inferInstance (slice_nonempty hk)
/-- Uniform law after two deletions. -/
noncomputable def avoidSliceLaw (n k : ℕ) {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) : Law (AvoidSlice n k u v) :=
  @Law.uniform (AvoidSlice n k u v) inferInstance (avoidSlice_nonempty huv hk)
/-- Uniform choice of an unused label. -/
noncomputable def coLaw {n k : ℕ} (A : Slice n k) (hk : k < n) : Law (CoAlphabet A) :=
  @Law.uniform (CoAlphabet A) inferInstance (coAlphabet_nonempty A hk)
/-- Permutations preserve the size of a set. -/
theorem permSlice_card {n k : ℕ} (σ : Equiv.Perm (Fin n)) (S : Slice n k) : (S.1.map σ.toEmbedding).card = k := by sorry
/-- Relabel a set. -/
def permSlice {n k : ℕ} (σ : Equiv.Perm (Fin n)) (S : Slice n k) : Slice n k := ⟨S.1.map σ.toEmbedding, permSlice_card σ S⟩
/-- Exchange two labels. -/ def swapSlice {n k : ℕ} (x y : Fin n) (S : Slice n k) : Slice n k := permSlice (Equiv.swap x y) S
/-- Insert an unused label. -/
def insertSlice {n k : ℕ} (A : Slice n k) (x : Fin n) (hx : x ∉ A.1) : Slice n (k + 1) :=
  ⟨insert x A.1, (Finset.card_insert_of_notMem hx).trans (congrArg Nat.succ A.2)⟩
/-- One identity minus transposition per unordered pair, scaled by 1/n. -/
noncomputable def sliceGenMat (n k : ℕ) : Matrix (Slice n k) (Slice n k) ℝ :=
  ((n : ℝ)⁻¹) • ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    (1 - Matrix.of fun S T : Slice n k => if T = swapSlice p.1 p.2 S then (1 : ℝ) else 0)
/-- Omit transpositions touching either deleted label. Keep the factor 1/n. -/
noncomputable def sliceGenAvoidMat (n k : ℕ) (u v : Fin n) : Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ :=
  ((n : ℝ)⁻¹) • ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v),
    (1 - Matrix.of fun S T : AvoidSlice n k u v => if T.1 = swapSlice p.1 p.2 S.1 then (1 : ℝ) else 0)
/-- Exchange is reversible under the uniform law. -/
theorem sliceGen_valid (n k : ℕ) (hk : k ≤ n) : IsRevMatrix (sliceLaw n k hk) (sliceGenMat n k) := by sorry
/-- Slice generator. -/
noncomputable def sliceGen (n k : ℕ) (hk : k ≤ n) : RevGenerator (sliceLaw n k hk) :=
  ⟨sliceGenMat n k, (sliceGen_valid n k hk).1, (sliceGen_valid n k hk).2.1, (sliceGen_valid n k hk).2.2⟩
/-- The deleted walk is reversible on the avoiding slice. -/
theorem sliceGenAvoid_valid (n k : ℕ) {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) :
    IsRevMatrix (avoidSliceLaw n k huv hk) (sliceGenAvoidMat n k u v) := by sorry
/-- Deleted-pair generator. -/
noncomputable def sliceGenAvoid (n k : ℕ) {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) : RevGenerator (avoidSliceLaw n k huv hk) :=
  ⟨sliceGenAvoidMat n k u v, (sliceGenAvoid_valid n k huv hk).1,
    (sliceGenAvoid_valid n k huv hk).2.1, (sliceGenAvoid_valid n k huv hk).2.2⟩
/-- There are two distinct labels outside both endpoints. -/
theorem existsAvoidPair {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (A B : Slice n k) :
    ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧ p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1 := by sorry
/-- Choose such a pair for the kernel ratio. -/
noncomputable def pickAvoidPair {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (A B : Slice n k) :
    {p : Fin n × Fin n // p.1 ≠ p.2 ∧ p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1} :=
  ⟨(existsAvoidPair h2k A B).choose, (existsAvoidPair h2k A B).choose_spec⟩
/-- Deleted heat kernel divided by the full kernel, discounted by exp(−t). -/
noncomputable def bCoeff {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (t : ℝ) (A B : Slice n k) : ℝ :=
  let p := pickAvoidPair h2k A B
  Real.exp (-t) *
    (sliceGenAvoid n k p.2.1 (deletedRankLE h2k)).heatKernel t ⟨A, p.2.2.1, p.2.2.2.1⟩ ⟨B, p.2.2.2.2.1, p.2.2.2.2.2⟩ /
    (sliceGen n k ((Nat.le_succ k).trans (nextRankLE h2k))).heatKernel t A B
/-- The ratio is independent of the deleted pair. -/
theorem bCoeff_eq_any {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (t : ℝ) (A B : Slice n k)
    {u v : Fin n} (huv : u ≠ v) (hA : u ∉ A.1 ∧ v ∉ A.1) (hB : u ∉ B.1 ∧ v ∉ B.1) : bCoeff h2k t A B =
      Real.exp (-t) * (sliceGenAvoid n k huv (deletedRankLE h2k)).heatKernel t ⟨A, hA⟩ ⟨B, hB⟩ /
        (sliceGen n k ((Nat.le_succ k).trans (nextRankLE h2k))).heatKernel t A B := by sorry
/-- Conditional transition of the two marks, corrected on their common alphabet. -/
noncomputable def condTransMat {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (t : ℝ) (A B : Slice n k) : Matrix (CoAlphabet A) (CoAlphabet B) ℝ :=
  let m : ℝ := ((n - k : ℕ) : ℝ)
  let c : ℝ := ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ)
  Matrix.of fun x y => m⁻¹ + (bCoeff h2k t A B / m) * (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then c else 0) - 1 else 0)
/-- Membership indicator. -/ def coordInd (n k : ℕ) (i : Fin n) (S : Slice n k) : ℝ := if i ∈ S.1 then 1 else 0
/-- §3. Variance is bounded by the exchange energy at every rank. -/
theorem sliceGen_poincare (n k : ℕ) (hk : k ≤ n) (f : Slice n k → ℝ) :
    variance (sliceLaw n k hk) f ≤ (sliceGen n k hk).dirichlet f f := by sorry
/-- §3. Centered membership satisfies the eigenvalue-one equation. -/
theorem sliceGen_indicator_eigen (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (i : Fin n) :
    sliceGenMat n k *ᵥ (fun S => coordInd n k i S - (k : ℝ) / (n : ℝ)) = fun S => coordInd n k i S - (k : ℝ) / (n : ℝ) := by sorry
/-- §2.1. Rank one has the uniform resampling threshold. -/
theorem sliceGen_rank_one_time_eq {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (sliceGen n 1 hn).revHyperTime p q = (RevGenerator.resamplingGen (Law.uniform (Fin n))).revHyperTime p q := by sorry
/-- §4.4. The single-label test bounds the nonzero-order cost from below. -/
theorem slice_cost_indicator_lower {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    {r x : ℝ} (hr : r < 1) (hr0 : r ≠ 0) (hx : 0 < x) (hx1 : x ≠ 1) :
    let ε : ℝ := (k : ℝ) / (n : ℝ)
    ENNReal.ofReal ((costJ r x / (1 - ε)) * (1 - psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r)))) ≤
      (sliceGen n k (rankLE h2k)).powerEntropyCost r := by sorry

/-- Theorem 1. Finite bound, sparse error, conjugacy and sharpness at rank one. -/
theorem thm_slice {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : (∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≤ ENNReal.ofReal (tau p q / (1 - ((2 : ℕ) : ℝ) * ((k : ℝ) - 1) / (n : ℝ)))) ∧
    (∃ δ > 0, ∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) → (k : ℝ) / (n : ℝ) ≤ δ →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≠ ⊤ ∧ |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤
        C * ((k : ℝ) / (n : ℝ))) ∧
    (IsConjugate p q → tau p q = -Real.log (1 - p) ∧ ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
        ENNReal.ofReal (tau p q) ≤ (sliceGen n k (rankLE h2k)).revHyperTime p q) ∧
    (¬ IsConjugate p q → (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
        let T := (sliceGen n 1 ((Nat.le_succ 1).trans hn)).revHyperTime p q
        T ≠ ⊤ ∧ c₁ / (n : ℝ) ≤ tau p q - T.toReal ∧ tau p q - T.toReal ≤ c₂ / (n : ℝ)) ∧
      ¬ (∀ c > 0, ∃ δ > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) → (k : ℝ) / (n : ℝ) ≤ δ →
        |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤ c * ((k : ℝ) / (n : ℝ)))) := by sorry
/-- Theorem 2. Uniform and integrated costs, threshold comparison and strict limiting gap. -/
theorem thm_cost {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) → ∀ r ∈ Set.Icc q p,
        (sliceGen n k (rankLE h2k)).powerEntropyCost r ≠ ⊤ ∧ |((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal - scalarCostB r| ≤
          C * ((k : ℝ) / (n : ℝ))) ∧
    (∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) → IntervalIntegrable (fun r => ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal)
        MeasureTheory.volume q p ∧ (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
        ENNReal.ofReal (∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal)) ∧
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      |(∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) - integratedCostI p q| ≤ C * ((k : ℝ) / (n : ℝ))) ∧
    tau p q < integratedCostI p q := by sorry
/-- Lemma 3. Scalar threshold, conjugacy criterion, unique curved contact and resampling. -/
theorem lem_scalar {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : (0 < rhoStar p q ∧ rhoStar p q ≤ rhoZero p q ∧ rhoZero p q < 1) ∧
    (rhoStar p q = rhoZero p q ↔ IsConjugate p q) ∧
    (¬ IsConjugate p q → ∃ xstar : ℝ, (0 < xstar ∧ xstar ≠ 1 ∧ deltaRho p q (rhoStar p q) xstar = 0 ∧ 0 < (1 - p) * xstar ^ (p - ((2 : ℕ) : ℝ)) -
          (rhoStar p q) ^ 2 * (1 - q) * (1 + rhoStar p q * (xstar - 1)) ^ (q - ((2 : ℕ) : ℝ))) ∧
        ∀ y : ℝ, 0 < y ∧ y ≠ 1 ∧ deltaRho p q (rhoStar p q) y = 0 → y = xstar) ∧
    (∀ {α : Type} [Fintype α] (π : Law α) {ρ : ℝ}, 0 ≤ ρ → ρ ≤ rhoStar p q → ∀ f : α → ℝ, (∀ x, 0 < f x) →
        powerMean π p f ≤ powerMean π q (resamplingOp π ρ f)) := by sorry
/-- Lemma 4. Necessary bounds from a binary law with a rare atom. -/
theorem lem_rare {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : (∀ {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1), 0 ≤ ρ → ρ ≤ 1 →
      (∀ f : Bool → ℝ, (∀ b, 0 < f b) → powerMean (Law.twoPoint ε hε0 hε1) p f ≤
          powerMean (Law.twoPoint ε hε0 hε1) q (resamplingOp (Law.twoPoint ε hε0 hε1) ρ f)) → ρ ≤ rhoZero p q) ∧
    (∃ C > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε (h0 : 0 < ε) (h1 : ε < 1), ε < ε₀ → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∀ f : Bool → ℝ, (∀ b, 0 < f b) →
            powerMean (Law.twoPoint ε h0 h1) p f ≤ powerMean (Law.twoPoint ε h0 h1) q (resamplingOp (Law.twoPoint ε h0 h1) ρ f)) →
          ρ ≤ rhoStar p q + C * ε) := by sorry
/-- Proposition 5. Away from conjugacy, uniform resampling gains order 1/n. -/
theorem prop_one {p q : ℝ} (hqp : q < p) (hp1 : p < 1) (hnc : ¬ IsConjugate p q) : (∃ c > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
      let _ : Nonempty (Fin n) := ⟨⟨0, (Nat.le_succ 1).trans hn⟩⟩
      rhoStar p q + c / (n : ℝ) ≤ 1 ∧ ∀ f : Fin n → ℝ, (∀ i, 0 < f i) → powerMean (Law.uniform (Fin n)) p f ≤
          powerMean (Law.uniform (Fin n)) q (resamplingOp (Law.uniform (Fin n)) (rhoStar p q + c / (n : ℝ)) f)) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
      let _ : Nonempty (Fin n) := ⟨⟨0, (Nat.le_succ 1).trans hn⟩⟩
      let T := (RevGenerator.resamplingGen (Law.uniform (Fin n))).revHyperTime p q
      T ≠ ⊤ ∧ c₁ / (n : ℝ) ≤ tau p q - T.toReal ∧ tau p q - T.toReal ≤ c₂ / (n : ℝ)) := by sorry
/-- Lemma 6. Doubly stochastic marks, decay and exact extension from k to k + 1. -/
theorem lem_extend {n k : ℕ} (h2k : 2 * k + 2 ≤ n) {t : ℝ} (ht : 0 < t) : (∀ A B : Slice n k, (∀ x y, 0 ≤ condTransMat h2k t A B x y) ∧
      (∀ x, ∑ y : CoAlphabet B, condTransMat h2k t A B x y = 1) ∧ (∀ y, ∑ x : CoAlphabet A, condTransMat h2k t A B x y = 1)) ∧
    (∀ A B : Slice n k, 0 ≤ bCoeff h2k t A B ∧ bCoeff h2k t A B ≤ Real.exp (-t * (1 - ((2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)))) ∧
    (∀ f g : Slice n (k + 1) → ℝ, (sliceLaw n (k + 1) (nextRankLE h2k)).inner f ((sliceGen n (k + 1) (nextRankLE h2k)).heatOp t g) =
        (sliceLaw n k ((Nat.le_succ k).trans (nextRankLE h2k))).expect (fun A =>
          ∑ B : Slice n k, (sliceGen n k ((Nat.le_succ k).trans (nextRankLE h2k))).heatKernel t A B *
            (coLaw A (nextRankLE h2k)).inner (fun x => f (insertSlice A x.1 x.2))
              (condTransMat h2k t A B *ᵥ fun y => g (insertSlice B y.1 y.2)))) := by sorry
/-- Lemma 7. Compact maximizers, continuity, local gap and resampling cost. -/
theorem lem_B {p q : ℝ} (hqp : q ≤ p) (hp1 : p < 1) : ContinuousOn scalarCostB (Set.Icc q p) ∧ (∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∀ r ∈ Set.Icc q p, (∃ x ∈ Set.Icc a b, costJ r x = scalarCostB r) ∧ ∀ x > 0, costJ r x = scalarCostB r → x ∈ Set.Icc a b) ∧
    scalarCostB 0 = 1 / ((2 : ℕ) : ℝ) ∧
    (∀ r < 1, r ≠ 0 → (((2 : ℕ) : ℝ) * (1 - r))⁻¹ < scalarCostB r) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (π : Law α) {r : ℝ}, r < 1 →
      (RevGenerator.resamplingGen π).powerEntropyCost r ≤ ENNReal.ofReal (scalarCostB r)) := by sorry
/-- Proposition 8. Exact zero-order cost and harmonic upper bound. -/
theorem prop_upper {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) : (sliceGen n k (rankLE h2k)).powerEntropyCost 0 = ENNReal.ofReal (1 / ((2 : ℕ) : ℝ)) ∧
    ∀ {r : ℝ}, r < 1 →
      let harm : ℝ := ((n : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (((n - k : ℕ) + j : ℕ) : ℝ)⁻¹
      (sliceGen n k (rankLE h2k)).powerEntropyCost r ≤ ENNReal.ofReal (scalarCostB r * harm) ∧
        scalarCostB r * harm ≤ scalarCostB r / (1 - (k : ℝ) / (n : ℝ)) := by sorry
/-- Joint Poincaré, finite time, sparse time and cost conclusions. -/
theorem main {p q : ℝ} (hqp : q < p) (hp1 : p < 1) : (∀ n k : ℕ, (hk : k ≤ n) → ∀ f : Slice n k → ℝ,
      variance (sliceLaw n k hk) f ≤ (sliceGen n k hk).dirichlet f f) ∧
    (∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) → (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
        ENNReal.ofReal (tau p q / (1 - ((2 : ℕ) : ℝ) * ((k : ℝ) - 1) / (n : ℝ)))) ∧
    (∃ δ > 0, ∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) → (k : ℝ) / (n : ℝ) ≤ δ →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≠ ⊤ ∧ |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤
        C * ((k : ℝ) / (n : ℝ))) ∧
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) → ∀ r ∈ Set.Icc q p, (sliceGen n k (rankLE h2k)).powerEntropyCost r ≠ ⊤ ∧
        |((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal - scalarCostB r| ≤ C * ((k : ℝ) / (n : ℝ))) ∧
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      IntervalIntegrable (fun r => ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) MeasureTheory.volume q p ∧
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
        ENNReal.ofReal (∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) ∧
      |(∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) - integratedCostI p q| ≤ C * ((k : ℝ) / (n : ℝ))) ∧
    tau p q < integratedCostI p q := by sorry
end SliceRevHyper
