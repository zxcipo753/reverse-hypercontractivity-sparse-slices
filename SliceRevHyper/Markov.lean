module

public import SliceRevHyper.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section MatrixExp

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Matrix exponential `exp(A)` on finite real square matrices. -/
noncomputable def matExp (A : Matrix α α ℝ) : Matrix α α ℝ :=
  NormedSpace.exp A

theorem matExp_zero : matExp (0 : Matrix α α ℝ) = 1 :=
  NormedSpace.exp_zero

theorem matExp_add_of_commute {A B : Matrix α α ℝ} (h : Commute A B) :
    matExp (A + B) = matExp A * matExp B :=
  Matrix.exp_add_of_commute A B h

theorem matExp_smul_one (c : ℝ) :
    matExp (c • (1 : Matrix α α ℝ)) = Real.exp c • (1 : Matrix α α ℝ) := by
  have hdiag : c • (1 : Matrix α α ℝ) = Matrix.diagonal (fun _ : α => c) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hdiag2 : Real.exp c • (1 : Matrix α α ℝ) = Matrix.diagonal (fun _ : α => Real.exp c) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [matExp, hdiag, hdiag2, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.exp_def, Real.exp_eq_exp_ℝ]

theorem matExp_transpose (A : Matrix α α ℝ) :
    (matExp A)ᵀ = matExp Aᵀ :=
  (Matrix.exp_transpose A).symm

private lemma matExp_eq_tsum (A : Matrix α α ℝ) :
    matExp A = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • A ^ n := by
  rw [matExp, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]

private lemma matExp_entry_summable (A : Matrix α α ℝ) (i j : α) :
    Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) i j) := by
  let M : ℝ := 1 + ∑ x : α, ∑ y : α, |A x y|
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∑ x : α, ∑ y : α, |A x y| :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _
    linarith
  have hA_le : ∀ x y, |A x y| ≤ M := by
    intro x y
    have h1 : |A x y| ≤ ∑ z : α, |A x z| :=
      Finset.single_le_sum (f := fun z : α => |A x z|) (fun z _ => abs_nonneg _) (Finset.mem_univ y)
    have h2 : ∑ z : α, |A x z| ≤ ∑ u : α, ∑ z : α, |A u z| :=
      Finset.single_le_sum (f := fun u : α => ∑ z : α, |A u z|)
        (fun u _ => Finset.sum_nonneg fun z _ => abs_nonneg _) (Finset.mem_univ x)
    linarith
  have hbound : ∀ n : ℕ, ∀ x y, |(A ^ n) x y| ≤ M ^ n := by
    intro n
    induction n with
    | zero =>
      intro x y
      by_cases hxy : x = y <;> simp [hxy]
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      calc |∑ k : α, (A ^ n) x k * A k y|
          ≤ ∑ k : α, |(A ^ n) x k * A k y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : α, |(A ^ n) x k| * |A k y| := by
            refine Finset.sum_congr rfl fun k _ => abs_mul _ _
        _ ≤ ∑ k : α, M ^ n * |A k y| :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ih x k) (abs_nonneg _)
        _ = M ^ n * ∑ k : α, |A k y| := by rw [← Finset.mul_sum]
        _ ≤ M ^ n * M := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 n)
            have hcol : ∑ k : α, |A k y| ≤ ∑ k : α, ∑ z : α, |A k z| :=
              Finset.sum_le_sum fun k _ =>
                Finset.single_le_sum (f := fun z : α => |A k z|)
                  (fun z _ => abs_nonneg _) (Finset.mem_univ y)
            linarith
  refine Summable.of_norm_bounded (g := fun n : ℕ => M ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial M) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hbound n i j) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma matExp_summable (A : Matrix α α ℝ) :
    Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) := by
  let f : ℕ → α → α → ℝ := fun n i j => (n.factorial : ℝ)⁻¹ * (A ^ n) i j
  have hf : Summable f :=
    Pi.summable.mpr fun i => Pi.summable.mpr fun j => matExp_entry_summable A i j
  exact hf

private lemma matExp_entry_eq_tsum (A : Matrix α α ℝ) (i j : α) :
    matExp A i j = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (A ^ n) i j := by
  rw [matExp_eq_tsum]
  let ev : Matrix α α ℝ →+ ℝ :=
    { toFun := fun M => M i j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcont : Continuous ev := (continuous_apply j).comp (continuous_apply i)
  have h1 : (∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (A ^ n) i j) =
      (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • A ^ n) i j :=
    ((matExp_summable A).hasSum.map ev hcont).tsum_eq
  exact h1.symm

/-- Intertwining property for rectangular matrices: `M * A = B * M → M * exp(A) = exp(B) * M`. -/
theorem matExp_intertwine (M : Matrix β α ℝ) (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (h : M * A = B * M) :
    M * matExp A = matExp B * M := by
  have hpow : ∀ n : ℕ, M * A ^ n = B ^ n * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← pow_succ]
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [matExp_entry_eq_tsum]
  have hL : ∑ k : α, M y k * ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (A ^ n) k x =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (M * A ^ n) y x := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun k _ => (matExp_entry_summable A k x).mul_left (M y k))]
    refine tsum_congr fun n => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hR : ∑ k : β, (∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (B ^ n) y k) * M k x =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (B ^ n * M) y x := by
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun k _ => (matExp_entry_summable B y k).mul_right (M k x))]
    refine tsum_congr fun n => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hL, hR]
  exact tsum_congr fun n => by rw [hpow n]

/-- Intertwining property for linear maps on vector spaces. -/
theorem matExp_mulVec_intertwine (Φ : (α → ℝ) →ₗ[ℝ] (β → ℝ))
    (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (h : ∀ f, Φ (A *ᵥ f) = B *ᵥ (Φ f)) (f : α → ℝ) :
    Φ (matExp A *ᵥ f) = matExp B *ᵥ (Φ f) := by
  let M : Matrix β α ℝ := Matrix.of fun y x => Φ (Pi.single x 1) y
  have hΦ : ∀ g : α → ℝ, Φ g = M *ᵥ g := by
    intro g
    ext y
    have hg : g = ∑ x : α, g x • Pi.single x (1 : ℝ) := by
      ext z; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hM : M * A = B * M := by
    ext y x
    have h1 := congrFun (h (Pi.single x 1)) y
    rw [hΦ, hΦ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec_single] using h1
  have hint := matExp_intertwine M A B hM
  rw [hΦ, hΦ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hint]

private lemma matPow_nonneg {A : Matrix α α ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ n : ℕ, ∀ i j, 0 ≤ (A ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

private lemma matPow_le {A B : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ n : ℕ, ∀ i j, (A ^ n) i j ≤ (B ^ n) i j := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j => le_trans (hA i j) (hAB i j)
  intro n
  induction n with
  | zero => intro i j; simp
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul (ih i k) (hAB k j) (hA k j) (matPow_nonneg hB n i k)

theorem matExp_nonneg_of_nonneg {A : Matrix α α ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : α) :
    0 ≤ matExp A i j := by
  rw [matExp_entry_eq_tsum]
  exact tsum_nonneg fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (matPow_nonneg hA n i j)

theorem matExp_entrywise_le {A B : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (i j : α) :
    matExp A i j ≤ matExp B i j := by
  rw [matExp_entry_eq_tsum, matExp_entry_eq_tsum]
  refine Summable.tsum_le_tsum (fun n => ?_) (matExp_entry_summable A i j) (matExp_entry_summable B i j)
  exact mul_le_mul_of_nonneg_left (matPow_le hA hAB n i j) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem matExp_entry_ge_pow_term {A : Matrix α α ℝ} (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : α) :
    (n.factorial : ℝ)⁻¹ * (A ^ n) i j ≤ matExp A i j := by
  rw [matExp_entry_eq_tsum]
  exact Summable.le_tsum (matExp_entry_summable A i j) n fun k _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (matPow_nonneg hA k i j)

theorem hasDerivAt_matExp_entry_smul (A : Matrix α α ℝ) (i j : α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => matExp (s • A) i j) ((matExp (t • A) * A) i j) t := by
  -- Use `Matrix.linftyOpNormedAlgebra` inside this Prop proof to differentiate `s ↦ exp(s • A)`
  let _ := Matrix.linftyOpNormedAddCommGroup (m := α) (n := α) (α := ℝ)
  let _ := Matrix.linftyOpNormedSpace (R := ℝ) (m := α) (n := α) (α := ℝ)
  let _ := Matrix.linftyOpNormedRing (n := α) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := α) (α := ℝ)
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const A t
  let eval : Matrix α α ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact eval.hasFDerivAt.comp_hasDerivAt t h1

theorem hasDerivAt_matExp_neg_smul_mulVec (L : Matrix α α ℝ) (f : α → ℝ) (t : ℝ) (x : α) :
    HasDerivAt (fun s : ℝ => (matExp ((-s) • L) *ᵥ f) x)
      (-(L *ᵥ (matExp ((-t) • L) *ᵥ f)) x) t := by
  have hcomm : matExp ((-t) • L) * L = L * matExp ((-t) • L) := by
    have := matExp_intertwine L ((-t) • L) ((-t) • L) (by simp)
    exact this.symm
  have hterm : ∀ y ∈ (Finset.univ : Finset α),
      HasDerivAt (fun s : ℝ => matExp ((-s) • L) x y * f y)
        (((matExp ((-t) • L) * (-L)) x y) * f y) t := by
    intro y _
    have h1 := hasDerivAt_matExp_entry_smul (-L) x y t
    have hval : (matExp (t • (-L)) * (-L)) x y = (matExp ((-t) • L) * (-L)) x y := by
      simp [neg_smul, smul_neg]
    rw [hval] at h1
    have h1' : HasDerivAt (fun s : ℝ => matExp ((-s) • L) x y) ((matExp ((-t) • L) * (-L)) x y) t := by
      have heq : (fun s : ℝ => matExp ((-s) • L) x y) = (fun s : ℝ => matExp (s • (-L)) x y) := by
        ext s; simp [neg_smul, smul_neg]
      rwa [heq]
    exact h1'.mul_const (f y)
  have hsum := HasDerivAt.fun_sum hterm
  have hval : ∑ y : α, (matExp ((-t) • L) * (-L)) x y * f y =
      -(L *ᵥ (matExp ((-t) • L) *ᵥ f)) x := by
    change ((matExp ((-t) • L) * (-L)) *ᵥ f) x = -(L *ᵥ (matExp ((-t) • L) *ᵥ f)) x
    rw [Matrix.mul_neg, hcomm, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_mulVec]
  rw [hval] at hsum
  exact hsum

end MatrixExp

section RevGenerator

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite-state reversible Markov generator `L` with stationary full-support law `π`. -/
structure RevGenerator (π : Law α) where
  mat : Matrix α α ℝ
  offDiag_nonpos : ∀ x y, x ≠ y → mat x y ≤ 0
  row_sum_zero : ∀ x, ∑ y, mat x y = 0
  reversible : ∀ x y, π.prob x * mat x y = π.prob y * mat y x

/-- The three generator conditions for a concrete matrix in the positive sign convention. -/
def IsRevMatrix (π : Law α) (M : Matrix α α ℝ) : Prop :=
  (∀ x y, x ≠ y → M x y ≤ 0) ∧ (∀ x, ∑ y, M x y = 0) ∧
  ∀ x y, π.prob x * M x y = π.prob y * M y x

namespace RevGenerator

variable {π : Law α}

/-- Heat kernel matrix `H_t = exp(-t L)`. -/
noncomputable def heatKernel (L : RevGenerator π) (t : ℝ) : Matrix α α ℝ :=
  matExp ((-t) • L.mat)

/-- Heat semigroup action `H_t f = exp(-t L) f`. -/
noncomputable def heatOp (L : RevGenerator π) (t : ℝ) (f : α → ℝ) : α → ℝ :=
  L.heatKernel t *ᵥ f

/-- Dirichlet form `E_L(f, g) = ⟨f, L g⟩_π`. -/
def dirichlet (L : RevGenerator π) (f g : α → ℝ) : ℝ :=
  π.inner f (L.mat *ᵥ g)

theorem heatKernel_zero (L : RevGenerator π) : L.heatKernel 0 = 1 := by
  simp [heatKernel, matExp_zero]

theorem heatOp_zero (L : RevGenerator π) (f : α → ℝ) : L.heatOp 0 f = f := by
  simp [heatOp, heatKernel_zero]

theorem heatKernel_add (L : RevGenerator π) (s t : ℝ) :
    L.heatKernel (s + t) = L.heatKernel s * L.heatKernel t := by
  unfold heatKernel
  have h1 : (-(s + t)) • L.mat = ((-s) • L.mat) + ((-t) • L.mat) := by
    rw [neg_add, add_smul]
  rw [h1]
  apply matExp_add_of_commute
  ext i j
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem heatOp_add (L : RevGenerator π) (s t : ℝ) (f : α → ℝ) :
    L.heatOp (s + t) f = L.heatOp s (L.heatOp t f) := by
  simp [heatOp, heatKernel_add, Matrix.mulVec_mulVec]

theorem heatKernel_nonneg (L : RevGenerator π) {t : ℝ} (ht : 0 ≤ t) (x y : α) :
    0 ≤ L.heatKernel t x y := by
  let c : ℝ := 1 + ∑ z : α, |L.mat z z|
  let A : Matrix α α ℝ := c • 1 - L.mat
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hle : L.mat i i ≤ ∑ z : α, |L.mat z z| :=
        le_trans (le_abs_self _)
          (Finset.single_le_sum (f := fun z : α => |L.mat z z|)
            (fun z _ => abs_nonneg _) (Finset.mem_univ i))
      linarith [c]
    · simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, zero_sub, neg_nonneg]
      exact L.offDiag_nonpos i j hij
  have hsplit : (-t) • L.mat = (-(t * c)) • (1 : Matrix α α ℝ) + t • A := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-(t * c)) • (1 : Matrix α α ℝ)) (t • A) := by
    ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hker : L.heatKernel t = Real.exp (-(t * c)) • matExp (t • A) := by
    unfold heatKernel
    rw [hsplit, matExp_add_of_commute hcomm, matExp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [hker, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (le_of_lt (Real.exp_pos _))
    (matExp_nonneg_of_nonneg (fun i j => mul_nonneg ht (hA i j)) x y)

theorem heatKernel_row_sum (L : RevGenerator π) (t : ℝ) (x : α) :
    ∑ y, L.heatKernel t x y = 1 := by
  have hL1 : L.mat *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, L.row_sum_zero]
  have hpow : ∀ n : ℕ, (((-t) • L.mat) ^ (n + 1) *ᵥ (fun _ => (1 : ℝ))) = 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_one, Matrix.smul_mulVec, hL1, smul_zero]
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hL1, smul_zero, Matrix.mulVec_zero]
  have hsum : ∑ y, L.heatKernel t x y =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ((((-t) • L.mat) ^ n *ᵥ (fun _ => (1 : ℝ))) x) := by
    simp_rw [heatKernel, matExp_entry_eq_tsum]
    rw [← Summable.tsum_finsetSum (fun y _ => matExp_entry_summable ((-t) • L.mat) x y)]
    refine tsum_congr fun n => ?_
    rw [← Finset.mul_sum]
    simp [Matrix.mulVec, dotProduct]
  rw [hsum, tsum_eq_single 0]
  · simp [Matrix.one_mulVec]
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      rw [hpow m]
      simp

theorem heatKernel_reversible (L : RevGenerator π) (t : ℝ) (x y : α) :
    π.prob x * L.heatKernel t x y = π.prob y * L.heatKernel t y x := by
  let D : Matrix α α ℝ := Matrix.diagonal π.prob
  have hD : D * ((-t) • L.mat) = ((-t) • L.mat)ᵀ * D := by
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    have hrev := L.reversible i j
    calc π.prob i * (-t * L.mat i j) = -t * (π.prob i * L.mat i j) := by ring
      _ = -t * (π.prob j * L.mat j i) := by rw [hrev]
      _ = -t * L.mat j i * π.prob j := by ring
  have hint := matExp_intertwine D ((-t) • L.mat) ((-t) • L.mat)ᵀ hD
  rw [← matExp_transpose] at hint
  have hij := congrFun (congrFun hint x) y
  simpa [D, heatKernel, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    mul_comm] using hij

theorem heatKernel_col_sum (L : RevGenerator π) (t : ℝ) (y : α) :
    ∑ x, π.prob x * L.heatKernel t x y = π.prob y := by
  have h1 : ∑ x, π.prob x * L.heatKernel t x y = ∑ x, π.prob y * L.heatKernel t y x :=
    Finset.sum_congr rfl fun x _ => L.heatKernel_reversible t x y
  rw [h1, ← Finset.mul_sum, L.heatKernel_row_sum t y, mul_one]

theorem heatOp_const (L : RevGenerator π) (t : ℝ) (c : ℝ) :
    L.heatOp t (fun _ => c) = fun _ => c := by
  ext x
  simp only [heatOp, Matrix.mulVec, dotProduct, ← Finset.sum_mul, L.heatKernel_row_sum t x, one_mul]

theorem heatOp_pos (L : RevGenerator π) {t : ℝ} (ht : 0 ≤ t)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) (x : α) :
    0 < L.heatOp t f x := by
  have hex : ∃ y, 0 < L.heatKernel t x y := by
    by_contra h
    push Not at h
    have h0 : ∑ y, L.heatKernel t x y = 0 :=
      Finset.sum_eq_zero fun y _ => le_antisymm (h y) (L.heatKernel_nonneg ht x y)
    linarith [L.heatKernel_row_sum t x]
  rcases hex with ⟨y0, hy0⟩
  show 0 < ∑ y, L.heatKernel t x y * f y
  exact Finset.sum_pos' (fun y _ => mul_nonneg (L.heatKernel_nonneg ht x y) (le_of_lt (hf y)))
    ⟨y0, Finset.mem_univ y0, mul_pos hy0 (hf y0)⟩

theorem heatOp_expect (L : RevGenerator π) (t : ℝ) (f : α → ℝ) :
    π.expect (L.heatOp t f) = π.expect f := by
  unfold Law.expect heatOp
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ x, π.prob x * (L.heatKernel t x y * f y)
      = (∑ x, π.prob x * L.heatKernel t x y) * f y := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
    _ = π.prob y * f y := by rw [L.heatKernel_col_sum t y]

theorem powerMean_heatOp_ge (L : RevGenerator π) {t : ℝ} (ht : 0 ≤ t)
    {r : ℝ} (hr : r ≤ 1) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    powerMean π r f ≤ powerMean π r (L.heatOp t f) :=
  powerMean_le_of_stochastic π π (L.heatKernel t) (L.heatKernel_nonneg ht)
    (L.heatKernel_row_sum t) (L.heatKernel_col_sum t) hr hf

theorem powerMean_heatOp_mono (L : RevGenerator π) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {r : ℝ} (hr : r ≤ 1) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    powerMean π r (L.heatOp s f) ≤ powerMean π r (L.heatOp t f) := by
  have hts : t = (t - s) + s := by ring
  rw [hts, L.heatOp_add]
  exact L.powerMean_heatOp_ge (sub_nonneg.mpr hst) hr (L.heatOp_pos hs hf)

omit [DecidableEq α] in
theorem dirichlet_eq_edge_sum (L : RevGenerator π) (f g : α → ℝ) :
    L.dirichlet f g =
      (1 / 2) * ∑ x, ∑ y, π.prob x * (-L.mat x y) * (f x - f y) * (g x - g y) := by
  have hrow_f : ∀ x, ∑ y, π.prob x * L.mat x y * f x * g x = 0 := by
    intro x
    have : ∑ y, π.prob x * L.mat x y * f x * g x =
        (π.prob x * f x * g x) * ∑ y, L.mat x y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [this, L.row_sum_zero x, mul_zero]
  have hcol_g : ∑ x, ∑ y, π.prob x * L.mat x y * f y * g y = 0 := by
    have hswap : ∑ x, ∑ y, π.prob x * L.mat x y * f y * g y =
        ∑ y, ∑ x, π.prob y * L.mat y x * f y * g y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
        rw [L.reversible x y]
    rw [hswap]
    exact Finset.sum_eq_zero fun y _ => hrow_f y
  have hcross : ∑ x, ∑ y, π.prob x * L.mat x y * f y * g x = L.dirichlet f g := by
    rw [Finset.sum_comm]
    unfold dirichlet Law.inner Law.expect
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hrev := L.reversible x y
    calc π.prob x * L.mat x y * f y * g x
        = (π.prob x * L.mat x y) * (f y * g x) := by ring
      _ = (π.prob y * L.mat y x) * (f y * g x) := by rw [hrev]
      _ = π.prob y * (f y * (L.mat y x * g x)) := by ring
  have hdirect : ∑ x, ∑ y, π.prob x * L.mat x y * f x * g y = L.dirichlet f g := by
    unfold dirichlet Law.inner Law.expect
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hexp : ∑ x, ∑ y, π.prob x * (-L.mat x y) * (f x - f y) * (g x - g y) =
      -(∑ x, ∑ y, π.prob x * L.mat x y * f x * g x)
      + (∑ x, ∑ y, π.prob x * L.mat x y * f x * g y)
      + (∑ x, ∑ y, π.prob x * L.mat x y * f y * g x)
      - (∑ x, ∑ y, π.prob x * L.mat x y * f y * g y) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hexp, Finset.sum_eq_zero (fun x _ => hrow_f x), hcol_g, hdirect, hcross]
  ring

omit [DecidableEq α] in
theorem dirichlet_symm (L : RevGenerator π) (f g : α → ℝ) :
    L.dirichlet f g = L.dirichlet g f := by
  rw [L.dirichlet_eq_edge_sum, L.dirichlet_eq_edge_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem dirichlet_self_nonneg (L : RevGenerator π) (f : α → ℝ) :
    0 ≤ L.dirichlet f f := by
  rw [L.dirichlet_eq_edge_sum]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · have h1 : 0 ≤ π.prob x * (-L.mat x y) :=
      mul_nonneg (π.nonneg x) (neg_nonneg.mpr (L.offDiag_nonpos x y hxy))
    have h2 : 0 ≤ (f x - f y) * (f x - f y) := mul_self_nonneg _
    have : π.prob x * -L.mat x y * (f x - f y) * (f x - f y) =
        (π.prob x * -L.mat x y) * ((f x - f y) * (f x - f y)) := by ring
    rw [this]
    exact mul_nonneg h1 h2

theorem neg_dirichlet_power_nonneg (L : RevGenerator π) {r : ℝ} (hr : r < 1)
    {u : α → ℝ} (hu : ∀ x, 0 < u x) :
    0 ≤ -L.dirichlet u (fun x => (u x) ^ (r - 1)) := by
  rw [L.dirichlet_eq_edge_sum]
  have hrew : -((1 / 2) * ∑ x, ∑ y, π.prob x * (-L.mat x y) * (u x - u y) *
      ((u x) ^ (r - 1) - (u y) ^ (r - 1))) =
      (1 / 2) * ∑ x, ∑ y, π.prob x * (-L.mat x y) *
        (-(u x - u y) * ((u x) ^ (r - 1) - (u y) ^ (r - 1))) := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrew]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · refine mul_nonneg (mul_nonneg (π.nonneg x) (neg_nonneg.mpr (L.offDiag_nonpos x y hxy))) ?_
    have hr1 : r - 1 < 0 := sub_neg.mpr hr
    rcases le_total (u x) (u y) with hle | hle
    · have hpow : (u y) ^ (r - 1) ≤ (u x) ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos (hu x) hle (le_of_lt hr1)
      nlinarith
    · have hpow : (u x) ^ (r - 1) ≤ (u y) ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos (hu y) hle (le_of_lt hr1)
      nlinarith

theorem neg_dirichlet_inv_nonneg (L : RevGenerator π) {u : α → ℝ} (hu : ∀ x, 0 < u x) :
    0 ≤ -L.dirichlet u (fun x => (u x)⁻¹) := by
  have h := L.neg_dirichlet_power_nonneg (r := 0) (by norm_num) hu
  have heq : (fun x => (u x) ^ ((0 : ℝ) - 1)) = (fun x => (u x)⁻¹) := by
    ext x; rw [zero_sub, Real.rpow_neg_one]
  rwa [heq] at h

/-- Reverse hypercontractivity time `T⁻_{p,q}(L)` in `[0, ∞]`. -/
noncomputable def revHyperTime (L : RevGenerator π) (p q : ℝ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧
    ∀ f : α → ℝ, (∀ x, 0 < f x) → powerMean π p f ≤ powerMean π q (L.heatOp s f)}

theorem revHyperTime_le_ofReal (L : RevGenerator π) {p q s : ℝ} (hs : 0 ≤ s)
    (h : ∀ f : α → ℝ, (∀ x, 0 < f x) → powerMean π p f ≤ powerMean π q (L.heatOp s f)) :
    L.revHyperTime p q ≤ ENNReal.ofReal s :=
  sInf_le ⟨s, hs, rfl, h⟩

theorem ofReal_le_revHyperTime (L : RevGenerator π) {p q t : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s →
      (∀ f : α → ℝ, (∀ x, 0 < f x) → powerMean π p f ≤ powerMean π q (L.heatOp s f)) → t ≤ s) :
    ENNReal.ofReal t ≤ L.revHyperTime p q := by
  refine le_sInf ?_
  rintro x ⟨s, hs, rfl, hadm⟩
  exact ENNReal.ofReal_le_ofReal (h s hs hadm)

theorem revHyperTime_singleton [Subsingleton α] (L : RevGenerator π) (p q : ℝ) :
    L.revHyperTime p q = 0 := by
  refine le_antisymm ?_ zero_le
  have h := L.revHyperTime_le_ofReal (p := p) (q := q) (s := 0) (le_refl 0) ?_
  · simpa using h
  · intro f hf
    rw [L.heatOp_zero]
    have : Nonempty α := π.nonempty
    let x0 : α := Classical.arbitrary α
    have hfconst : f = fun _ => f x0 := by ext x; rw [Subsingleton.elim x x0]
    rw [hfconst, powerMean_const π p (hf x0), powerMean_const π q (hf x0)]

theorem revHyperTime_zero_gen_eq_top [Nontrivial α] (L : RevGenerator π)
    (hL : L.mat = 0) {p q : ℝ} (hqp : q < p) :
    L.revHyperTime p q = ⊤ := by
  unfold revHyperTime
  have hempty : {t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧
      ∀ f : α → ℝ, (∀ x, 0 < f x) → powerMean π p f ≤ powerMean π q (L.heatOp s f)} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro s _ _ hadm
    rcases exists_pair_ne α with ⟨x0, y0, hne⟩
    let f : α → ℝ := fun x => if x = x0 then 2 else 1
    have hf : ∀ x, 0 < f x := fun x => by by_cases hx : x = x0 <;> simp [f, hx]
    have hnc : ∃ x y, f x ≠ f y := ⟨x0, y0, by simp [f, Ne.symm hne]⟩
    have hker : L.heatOp s f = f := by
      simp [heatOp, heatKernel, hL, matExp_zero]
    have h1 := hadm f hf
    rw [hker] at h1
    exact not_lt_of_ge h1 (powerMean_strictMono_order π hqp hf hnc)
  rw [hempty, sInf_empty]

/-- Pointwise variational quotient for the power-entropy cost at input `u`. -/
noncomputable def powerEntropyQuotient (L : RevGenerator π) (r : ℝ) (u : α → ℝ) : ℝ≥0∞ :=
  if r = 0 then
    ENNReal.ofReal (variance π (fun x => Real.log (u x))) /
      ENNReal.ofReal (((2 : ℕ) : ℝ) * (-L.dirichlet u (fun x => (u x)⁻¹)))
  else
    ENNReal.ofReal (entropy π (fun x => (u x) ^ r)) /
      ENNReal.ofReal (r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1))))

/-- Optimal all-input power-entropy cost `B_r(L)` in `[0, ∞]`. -/
noncomputable def powerEntropyCost (L : RevGenerator π) (r : ℝ) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ u : α → ℝ, (∀ x, 0 < u x) ∧ (∃ x y, u x ≠ u y) ∧
    v = L.powerEntropyQuotient r u}

theorem powerEntropyCost_le_ofReal (L : RevGenerator π) {r B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : α → ℝ, (∀ x, 0 < u x) → (∃ x y, u x ≠ u y) →
      if r = 0 then
        variance π (fun x => Real.log (u x)) ≤
          B * (2 * (-L.dirichlet u (fun x => (u x)⁻¹)))
      else
        entropy π (fun x => (u x) ^ r) ≤
          B * (r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1))))) :
    L.powerEntropyCost r ≤ ENNReal.ofReal B := by
  refine sSup_le ?_
  rintro v ⟨u, hu, hnc, rfl⟩
  unfold powerEntropyQuotient
  simp only [Nat.cast_ofNat]
  have hspec := h u hu hnc
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte] at hspec ⊢
    have hden : 0 ≤ 2 * (-L.dirichlet u (fun x => (u x)⁻¹)) :=
      mul_nonneg (by norm_num) (L.neg_dirichlet_inv_nonneg hu)
    rcases eq_or_lt_of_le hden with hd0 | hdpos
    · have hnum_pos : 0 < variance π (fun x => Real.log (u x)) := by
        apply variance_pos π
        rcases hnc with ⟨x, y, hxy⟩
        exact ⟨x, y, fun hlog => hxy (Real.log_injOn_pos (hu x) (hu y) hlog)⟩
      rw [← hd0, mul_zero] at hspec
      linarith
    · rw [ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hdpos)))
        (Or.inl ENNReal.ofReal_ne_top)]
      rw [← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal hspec
  · simp only [hr, ↓reduceIte] at hspec ⊢
    rcases le_or_gt (r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1)))) 0 with hd0 | hdpos
    · have hnum_pos : 0 < entropy π (fun x => (u x) ^ r) := by
        apply entropy_pos π (fun x => Real.rpow_pos_of_pos (hu x) r)
        rcases hnc with ⟨x, y, hxy⟩
        refine ⟨x, y, fun hpow => hxy ?_⟩
        have := congrArg (fun z : ℝ => z ^ r⁻¹) hpow
        simpa [← Real.rpow_mul (le_of_lt (hu x)), ← Real.rpow_mul (le_of_lt (hu y)),
          mul_inv_cancel₀ hr] using this
      have hmul_nonpos : B * (r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1)))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB hd0
      linarith
    · rw [ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hdpos)))
        (Or.inl ENNReal.ofReal_ne_top)]
      rw [← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal hspec

omit [DecidableEq α] in
theorem powerEntropyQuotient_le_cost (L : RevGenerator π) (r : ℝ)
    {u : α → ℝ} (hu : ∀ x, 0 < u x) (hnc : ∃ x y, u x ≠ u y) :
    L.powerEntropyQuotient r u ≤ L.powerEntropyCost r :=
  le_sSup ⟨u, hu, hnc, rfl⟩

omit [DecidableEq α] in
theorem powerEntropyCost_singleton [Subsingleton α] (L : RevGenerator π) (r : ℝ) :
    L.powerEntropyCost r = 0 := by
  unfold powerEntropyCost
  have hempty : {v : ℝ≥0∞ | ∃ u : α → ℝ, (∀ x, 0 < u x) ∧ (∃ x y, u x ≠ u y) ∧
      v = L.powerEntropyQuotient r u} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro u _ ⟨x, y, hxy⟩ _
    exact hxy (congrArg u (Subsingleton.elim x y))
  rw [hempty, sSup_empty]
  rfl

theorem powerEntropyCost_zero_gen_eq_top [Nontrivial α] (L : RevGenerator π)
    (hL : L.mat = 0) (r : ℝ) :
    L.powerEntropyCost r = ⊤ := by
  rcases exists_pair_ne α with ⟨x0, y0, hne⟩
  let u : α → ℝ := fun x => if x = x0 then 2 else 1
  have hu : ∀ x, 0 < u x := fun x => by by_cases hx : x = x0 <;> simp [u, hx]
  have hnc : ∃ x y, u x ≠ u y := ⟨x0, y0, by simp [u, Ne.symm hne]⟩
  have hle := L.powerEntropyQuotient_le_cost r hu hnc
  have hdir : ∀ g, L.dirichlet u g = 0 := by
    intro g; simp [dirichlet, Law.inner, Law.expect, hL]
  have hq : L.powerEntropyQuotient r u = ⊤ := by
    unfold powerEntropyQuotient
    simp only [Nat.cast_ofNat]
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte, hdir, neg_zero, mul_zero, ENNReal.ofReal_zero]
      have hpos : 0 < variance π (fun x => Real.log (u x)) := by
        apply variance_pos π
        exact ⟨x0, y0, fun hlog => hne (by
          have := Real.log_injOn_pos (hu x0) (hu y0) hlog
          simp [u, Ne.symm hne] at this)⟩
      exact ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))
    · simp only [hr, ↓reduceIte, hdir, neg_zero, mul_zero, ENNReal.ofReal_zero]
      have hpos : 0 < entropy π (fun x => (u x) ^ r) := by
        apply entropy_pos π (fun x => Real.rpow_pos_of_pos (hu x) r)
        refine ⟨x0, y0, fun hpow => ?_⟩
        have := congrArg (fun z : ℝ => z ^ r⁻¹) hpow
        simp only [← Real.rpow_mul (le_of_lt (hu x0)), ← Real.rpow_mul (le_of_lt (hu y0)),
          mul_inv_cancel₀ hr, Real.rpow_one] at this
        simp [u, Ne.symm hne] at this
      exact ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))
  rw [hq] at hle
  exact top_unique hle

/-- The identity minus averaging has the generator signs, row sums and balance. -/
theorem resampling_valid (π : Law α) :
    IsRevMatrix π (Matrix.of fun x y => (if x = y then 1 else 0) - π.prob y) := by
  unfold IsRevMatrix
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp [hxy, π.nonneg y]
  · intro x
    simp [Finset.sum_sub_distrib, π.sum_one]
  · intro x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp [hxy, Ne.symm hxy]; ring

/-- Independent resampling generator `I - Π` for any finite full-support law `π`. -/
def resamplingGen (π : Law α) : RevGenerator π :=
  ⟨Matrix.of fun x y => (if x = y then 1 else 0) - π.prob y,
    (resampling_valid π).1, (resampling_valid π).2.1, (resampling_valid π).2.2⟩

theorem resamplingGen_mulVec (π : Law α) (f : α → ℝ) (x : α) :
    ((resamplingGen π).mat *ᵥ f) x = f x - π.expect f := by
  simp only [resamplingGen, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Law.expect]

theorem resamplingGen_heatOp (π : Law α) (t : ℝ) (f : α → ℝ) :
    (resamplingGen π).heatOp t f = resamplingOp π (Real.exp (-t)) f := by
  have hL2 : (resamplingGen π).mat * (resamplingGen π).mat = (resamplingGen π).mat := by
    ext x y
    simp only [resamplingGen, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ z, ((if x = z then (1 : ℝ) else 0) - π.prob z) *
            ((if z = y then (1 : ℝ) else 0) - π.prob y)
        = ∑ z, ((if x = z then (1 : ℝ) else 0) * (if z = y then 1 else 0)
            - (if x = z then (1 : ℝ) else 0) * π.prob y
            - π.prob z * (if z = y then (1 : ℝ) else 0)
            + π.prob z * π.prob y) := by
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = (if x = y then 1 else 0) - π.prob y - π.prob y + (∑ z, π.prob z) * π.prob y := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', ← Finset.sum_mul]
      _ = (if x = y then 1 else 0) - π.prob y := by rw [π.sum_one]; ring
  have hpow : ∀ n : ℕ, (resamplingGen π).mat ^ (n + 1) = (resamplingGen π).mat := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hL2]
  have hker : (resamplingGen π).heatKernel t =
      1 + (Real.exp (-t) - 1) • (resamplingGen π).mat := by
    ext x y
    rw [heatKernel, matExp_entry_eq_tsum]
    have hterm : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ * (((-t) • (resamplingGen π).mat) ^ n) x y =
        (if n = 0 then (1 : Matrix α α ℝ) x y
         else (n.factorial : ℝ)⁻¹ * (-t) ^ n * (resamplingGen π).mat x y) := by
      intro n
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, smul_pow, hpow m, Matrix.smul_apply, smul_eq_mul]
        ring
    simp_rw [hterm]
    have hsumm : Summable (fun n : ℕ =>
        if n = 0 then (1 : Matrix α α ℝ) x y
        else (n.factorial : ℝ)⁻¹ * (-t) ^ n * (resamplingGen π).mat x y) := by
      have hbase : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (-t) ^ n * (resamplingGen π).mat x y) := by
        simpa [div_eq_inv_mul, mul_comm, mul_assoc] using
          (Real.summable_pow_div_factorial (-t)).mul_right ((resamplingGen π).mat x y)
      refine hbase.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℕ)).subset ?_
      intro n hn
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
      by_contra hne
      exact hn (by simp [hne])
    rw [hsumm.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hexp_sum : Real.exp (-t) = ∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsplit : Real.exp (-t) - 1 = ∑' n : ℕ, (-t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [hexp_sum, (Real.summable_pow_div_factorial (-t)).tsum_eq_zero_add]
      simp
    rw [hsplit, ← tsum_mul_right]
    refine tsum_congr fun n => by ring
  ext x
  rw [heatOp, hker, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, resamplingGen_mulVec]
  unfold resamplingOp
  ring

end RevGenerator

end RevGenerator

end SliceRevHyper
