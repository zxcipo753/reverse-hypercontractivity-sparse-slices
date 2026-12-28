module

public import SliceRevHyper.SliceExtension

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section FiberComparison

/-- Parameterized conditional transition matrix on `D_A × D_B` with coupling parameter `α`. -/
noncomputable def paramTransMat {n k : ℕ} (A B : Slice n k) (α : ℝ) :
    Matrix (CoAlphabet A) (CoAlphabet B) ℝ :=
  let m : ℝ := ((n - k : ℕ) : ℝ)
  let c : ℝ := ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ)
  Matrix.of fun x y =>
    m⁻¹ + (α / m) *
      (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then c else 0) - 1 else 0)

/-- `paramTransMat A B α` is doubly stochastic for every `α ∈ [0, 1]` when `2k + 2 ≤ n`. -/
theorem paramTransMat_doubly_stochastic {n k : ℕ} (h2k : 2 * k + 2 ≤ n)
    (A B : Slice n k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (∀ x y, 0 ≤ paramTransMat A B α x y) ∧
    (∀ x, ∑ y : CoAlphabet B, paramTransMat A B α x y = 1) ∧
    (∀ y, ∑ x : CoAlphabet A, paramTransMat A B α x y = 1) := by
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_ge2 : (2 : ℝ) ≤ ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) := by
    exact_mod_cast common_complement_card_ge_two h2k A B
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold paramTransMat
    simp only [Matrix.of_apply]
    split_ifs with hC hxy
    · have h1 : (0 : ℝ) ≤ ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) - 1 := by linarith
      exact add_nonneg (inv_nonneg.mpr (le_of_lt hm_pos))
        (mul_nonneg (div_nonneg hα0 (le_of_lt hm_pos)) h1)
    · have : ((n - k : ℕ) : ℝ)⁻¹ + α / ((n - k : ℕ) : ℝ) * (0 - 1) =
          (1 - α) / ((n - k : ℕ) : ℝ) := by ring
      rw [this]
      exact div_nonneg (by linarith) (le_of_lt hm_pos)
    · simp [inv_nonneg.mpr (le_of_lt hm_pos)]
  · intro x
    unfold paramTransMat
    simp only [Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_coAlphabet, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (ne_of_gt hm_pos)]
    have hcorr : ∑ y : CoAlphabet B, α / ((n - k : ℕ) : ℝ) *
        (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
          (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
      rw [← Finset.mul_sum]
      by_cases hxB : x.1 ∉ B.1
      · have hzero : ∑ y : CoAlphabet B,
            (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
              (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
          have hcond : ∀ y : CoAlphabet B, (x.1 ∉ B.1 ∧ y.1 ∉ A.1) ↔ y.1 ∉ A.1 := fun _ => and_iff_right hxB
          simp_rw [hcond]
          rw [← Finset.sum_filter, Finset.sum_sub_distrib]
          have hcard_flt : (Finset.univ.filter (fun y : CoAlphabet B => y.1 ∉ A.1)).card =
              (Finset.univ \ (A.1 ∪ B.1)).card := by
            refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
            · intro y hy
              rw [Finset.mem_filter] at hy; simp [hy.2, y.2]
            · intro y₁ _ y₂ _ h; exact Subtype.ext h
            · intro z hz
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hz
              exact ⟨⟨z, hz.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, rfl⟩
          have h1 : ∑ y ∈ Finset.univ.filter (fun y : CoAlphabet B => y.1 ∉ A.1),
              (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) =
              ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) := by
            rw [Finset.sum_eq_single ⟨x.1, hxB⟩]
            · simp
            · intro y _ hne
              have : x.1 ≠ y.1 := fun h => hne (Subtype.ext h.symm)
              simp [this]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨x.1, hxB⟩ : CoAlphabet B), x.2⟩) hnot
          rw [h1, Finset.sum_const, hcard_flt, nsmul_eq_mul, mul_one, sub_self]
        rw [hzero, mul_zero]
      · simp [hxB]
    rw [hcorr, add_zero]
  · intro y
    unfold paramTransMat
    simp only [Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_coAlphabet, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (ne_of_gt hm_pos)]
    have hcorr : ∑ x : CoAlphabet A, α / ((n - k : ℕ) : ℝ) *
        (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
          (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
      rw [← Finset.mul_sum]
      by_cases hyA : y.1 ∉ A.1
      · have hzero : ∑ x : CoAlphabet A,
            (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
              (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
          have hcond : ∀ x : CoAlphabet A, (x.1 ∉ B.1 ∧ y.1 ∉ A.1) ↔ x.1 ∉ B.1 := fun _ => and_iff_left hyA
          simp_rw [hcond]
          rw [← Finset.sum_filter, Finset.sum_sub_distrib]
          have hcard_flt : (Finset.univ.filter (fun x : CoAlphabet A => x.1 ∉ B.1)).card =
              (Finset.univ \ (A.1 ∪ B.1)).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx; simp [x.2, hx.2]
            · intro x₁ _ x₂ _ h; exact Subtype.ext h
            · intro z hz
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hz
              exact ⟨⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, rfl⟩
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : CoAlphabet A => x.1 ∉ B.1),
              (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) =
              ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) := by
            rw [Finset.sum_eq_single ⟨y.1, hyA⟩]
            · simp
            · intro x _ hne
              have : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
              simp [this]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨y.1, hyA⟩ : CoAlphabet A), y.2⟩) hnot
          rw [h1, Finset.sum_const, hcard_flt, nsmul_eq_mul, mul_one, sub_self]
        rw [hzero, mul_zero]
      · simp [hyA]
    rw [hcorr, add_zero]

/-- Equation `(eq:fiber)`: fiber reverse hypercontractivity `M_q^{D_A}(T_{AB} g_B) ≥ M_p^{D_B}(g_B)`
whenever `b_{AB} ≤ ρ_*`. -/
theorem condTransMat_fiber_comparison {n k : ℕ} (h2k : 2 * k + 2 ≤ n)
    {p q t : ℝ} (hqp : q < p) (hp1 : p < 1) (ht : 0 < t)
    (A B : Slice n k) (hb : bCoeff h2k t A B ≤ rhoStar p q)
    (g : CoAlphabet B → ℝ) (hg : ∀ y, 0 < g y) :
    powerMean (coLaw B (nextRankLE h2k)) p g ≤
      powerMean (coLaw A (nextRankLE h2k)) q (condTransMat h2k t A B *ᵥ g) := by
  let ρ := rhoStar p q
  have hρ_pos : 0 < ρ := rhoStar_pos hqp hp1
  have hb0 : 0 ≤ bCoeff h2k t A B := (bCoeff_bounds h2k ht A B).1
  let α := bCoeff h2k t A B / ρ
  have hα0 : 0 ≤ α := div_nonneg hb0 (le_of_lt hρ_pos)
  have hα1 : α ≤ 1 := (div_le_one hρ_pos).mpr hb
  let V := paramTransMat A B α
  have hV := paramTransMat_doubly_stochastic h2k A B hα0 hα1
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Check T_{AB} *ᵥ g = R_ρ (V *ᵥ g)!
  have hfact : condTransMat h2k t A B *ᵥ g = resamplingOp (coLaw A (by omega)) ρ (V *ᵥ g) := by
    have hexp : (coLaw A (by omega)).expect (V *ᵥ g) =
        ((n - k : ℕ) : ℝ)⁻¹ * ∑ y : CoAlphabet B, g y := by
      unfold Law.expect coLaw Law.uniform
      simp only [card_coAlphabet, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc ∑ x : CoAlphabet A, ((n - k : ℕ) : ℝ)⁻¹ * (V x y * g y)
          = ((n - k : ℕ) : ℝ)⁻¹ * ((∑ x : CoAlphabet A, V x y) * g y) := by
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ((n - k : ℕ) : ℝ)⁻¹ * g y := by rw [hV.2.2 y, one_mul]
    ext x
    simp only [resamplingOp, hexp]
    simp only [condTransMat, V, paramTransMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hρne : ρ ≠ 0 := ne_of_gt hρ_pos
    have hmul_α : ρ * (α / ((n - k : ℕ) : ℝ)) = bCoeff h2k t A B / ((n - k : ℕ) : ℝ) := by
      dsimp only [α]; field_simp [hρne]
    calc ((n - k : ℕ) : ℝ)⁻¹ * ∑ y : CoAlphabet B, g y +
          bCoeff h2k t A B / ((n - k : ℕ) : ℝ) *
            ∑ y : CoAlphabet B, (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
              (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) * g y
        = ((n - k : ℕ) : ℝ)⁻¹ * ∑ y : CoAlphabet B, g y +
          ρ * (α / ((n - k : ℕ) : ℝ)) *
            ∑ y : CoAlphabet B, (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
              (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) * g y := by
            rw [hmul_α]
      _ = ((n - k : ℕ) : ℝ)⁻¹ * ∑ y : CoAlphabet B, g y +
          ρ * (((n - k : ℕ) : ℝ)⁻¹ * ∑ y : CoAlphabet B, g y +
            α / ((n - k : ℕ) : ℝ) *
              ∑ y : CoAlphabet B, (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) * g y -
            ((n - k : ℕ) : ℝ)⁻¹ * ∑ y : CoAlphabet B, g y) := by ring
  have hVg_pos : ∀ x : CoAlphabet A, 0 < (V *ᵥ g) x := by
    intro x
    have hex : ∃ y, 0 < V x y := by
      by_contra h; push Not at h
      have h0 : ∑ y : CoAlphabet B, V x y = 0 :=
        Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hV.1 x y)
      linarith [hV.2.1 x]
    rcases hex with ⟨y₀, hy₀⟩
    show 0 < ∑ y : CoAlphabet B, V x y * g y
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hV.1 x y) (le_of_lt (hg y)))
      ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (hg y₀)⟩
  have hstep1 : powerMean (coLaw B (by omega)) p g ≤ powerMean (coLaw A (by omega)) p (V *ᵥ g) := by
    refine powerMean_le_of_stochastic (coLaw A (by omega)) (coLaw B (by omega)) V
      hV.1 hV.2.1 ?_ (le_of_lt hp1) hg
    intro y
    unfold coLaw Law.uniform
    simp only [card_coAlphabet]
    rw [← Finset.mul_sum, hV.2.2 y, mul_one]
  have hstep2 : powerMean (coLaw A (by omega)) p (V *ᵥ g) ≤
      powerMean (coLaw A (by omega)) q (resamplingOp (coLaw A (by omega)) ρ (V *ᵥ g)) :=
    powerMean_resampling_ge (coLaw A (by omega)) hqp hp1 (le_of_lt hρ_pos) (le_refl ρ) hVg_pos
  rw [hfact]
  exact le_trans hstep1 hstep2

end FiberComparison

section SliceInduction

/-- Pushforward of `sigmaLaw (sliceLaw n k) coLaw` along `(A, x) ↦ A ∪ {x}` equals `sliceLaw n (k + 1)`
at the level of expectations and power means. -/
theorem expect_sigmaLaw_insert {n k : ℕ} (hk : k + 1 ≤ n) (h : Slice n (k + 1) → ℝ) :
    ((sliceLaw n k ((Nat.le_succ k).trans hk)).sigmaLaw (fun A => coLaw A hk)).expect
        (fun p => h (insertSlice p.1 p.2.1 p.2.2)) =
      (sliceLaw n (k + 1) hk).expect h := by
  unfold Law.expect Law.sigmaLaw sliceLaw coLaw Law.uniform
  rw [Fintype.sum_sigma]
  simp only [card_slice, card_coAlphabet]
  have hchoose : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
    have := Nat.choose_succ_right_eq n k
    linarith
  have hchoose_r : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by exact_mod_cast hchoose
  have hsum : ∑ A : Slice n k, ∑ x : CoAlphabet A, h (insertSlice A x.1 x.2) =
      ((k + 1 : ℕ) : ℝ) * ∑ S : Slice n (k + 1), h S := by
    have h1 := sum_coAlphabet_eq_sum_mem (n := n) (k := k) (fun S _ => h S)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, S.2, nsmul_eq_mul]
  have hLHS : ∑ A : Slice n k, ∑ x : CoAlphabet A,
      (Nat.choose n k : ℝ)⁻¹ * ((n - k : ℕ) : ℝ)⁻¹ * h (insertSlice A x.1 x.2) =
      ((Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ))⁻¹ *
        ∑ A : Slice n k, ∑ x : CoAlphabet A, h (insertSlice A x.1 x.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hLHS, hsum, ← Finset.mul_sum]
  have hch_ne : (Nat.choose n (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk))
  have hchk_ne : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hm_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hcoeff : ((Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ))⁻¹ * ((k + 1 : ℕ) : ℝ) =
      (Nat.choose n (k + 1) : ℝ)⁻¹ := by
    field_simp [hch_ne, hchk_ne, hm_ne, hk1_ne]
    nlinarith [hchoose_r]
  rw [← mul_assoc, hcoeff]

theorem powerMean_sigmaLaw_insert {n k : ℕ} (hk : k + 1 ≤ n) (r : ℝ) (h : Slice n (k + 1) → ℝ) :
    powerMean ((sliceLaw n k ((Nat.le_succ k).trans hk)).sigmaLaw (fun A => coLaw A hk)) r
        (fun p => h (insertSlice p.1 p.2.1 p.2.2)) =
      powerMean (sliceLaw n (k + 1) hk) r h := by
  by_cases hr : r = 0
  · simp only [powerMean, hr, ↓reduceIte]
    congr 1
    exact expect_sigmaLaw_insert hk (fun S => Real.log (h S))
  · simp only [powerMean, hr, ↓reduceIte]
    congr 1
    exact expect_sigmaLaw_insert hk (fun S => (h S) ^ r)

/-- Core inductive reverse hypercontractivity step on `Ω_{n,i}`:
if `2i ≤ n` and `b_{AB} ≤ ρ_*` at every level `< i`, then `M_q(P_{i,t} g) ≥ M_p(g)`. -/
theorem slice_heatOp_reverse_hyper_ind (n : ℕ) {p q t : ℝ} (hqp : q < p) (hp1 : p < 1)
    (ht : 0 < t) :
    ∀ i : ℕ, (h2i : 2 * i ≤ n) →
      (∀ j : ℕ, (hj : j < i) → ∀ A B : Slice n j,
        bCoeff ((Nat.mul_le_mul_left 2 (show j + 1 ≤ i from hj)).trans h2i : 2 * j + 2 ≤ n) t A B ≤ rhoStar p q) →
      ∀ g : Slice n i → ℝ, (∀ S, 0 < g S) →
        powerMean (sliceLaw n i (rankLE h2i)) p g ≤
          powerMean (sliceLaw n i (rankLE h2i)) q ((sliceGen n i (rankLE h2i)).heatOp t g) := by
  intro i
  induction i with
  | zero =>
    intro _ _ g hg
    have hsub : Subsingleton (Slice n 0) := by
      constructor; intro S T
      apply Subtype.ext
      rw [Finset.card_eq_zero.mp S.2, Finset.card_eq_zero.mp T.2]
    let S₀ : Slice n 0 := ⟨∅, Finset.card_empty⟩
    have hg_const : g = fun _ => g S₀ := by ext S; rw [Subsingleton.elim S S₀]
    rw [hg_const, (sliceGen n 0 (by omega)).heatOp_const,
      powerMean_const _ p (hg S₀), powerMean_const _ q (hg S₀)]
  | succ i ih =>
    intro h2i hb g hg
    have h2i' : 2 * i + 2 ≤ n := by omega
    have hq1 : q < 1 := lt_trans hqp hp1
    -- Define w(A, x) = E_{B|A}[(T_{AB} g_B)(x)] and G(B) = M_p^{D_B}(g_B).
    let w : (A : Slice n i) → CoAlphabet A → ℝ := fun A x =>
      ∑ B : Slice n i, (sliceGen n i (by omega)).heatKernel t A B *
        (condTransMat h2i' t A B *ᵥ fun y => g (insertSlice B y.1 y.2)) x
    let G : Slice n i → ℝ := fun B =>
      powerMean (coLaw B (by omega)) p (fun y => g (insertSlice B y.1 y.2))
    have hTg_pos : ∀ (A B : Slice n i) (x : CoAlphabet A),
        0 < (condTransMat h2i' t A B *ᵥ fun y => g (insertSlice B y.1 y.2)) x := by
      intro A B x
      have hT := condTransMat_doubly_stochastic h2i' ht A B
      have hex : ∃ y, 0 < condTransMat h2i' t A B x y := by
        by_contra h; push Not at h
        have h0 : ∑ y : CoAlphabet B, condTransMat h2i' t A B x y = 0 :=
          Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hT.1 x y)
        linarith [hT.2.1 x]
      rcases hex with ⟨y₀, hy₀⟩
      show 0 < ∑ y : CoAlphabet B, condTransMat h2i' t A B x y * g (insertSlice B y.1 y.2)
      exact Finset.sum_pos'
        (fun y _ => mul_nonneg (hT.1 x y) (le_of_lt (hg _)))
        ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (hg _)⟩
    have hw_pos : ∀ (A : Slice n i) (x : CoAlphabet A), 0 < w A x := by
      intro A x
      have hP_nn := (sliceGen n i (by omega)).heatKernel_nonneg (le_of_lt ht) A
      have hP_sum := (sliceGen n i (by omega)).heatKernel_row_sum t A
      have hex : ∃ B₀, 0 < (sliceGen n i (by omega)).heatKernel t A B₀ := by
        by_contra h; push Not at h
        have h0 : ∑ B, (sliceGen n i (by omega)).heatKernel t A B = 0 :=
          Finset.sum_eq_zero fun B _ => le_antisymm (h B) (hP_nn B)
        linarith
      rcases hex with ⟨B₀, hB₀⟩
      exact Finset.sum_pos'
        (fun B _ => mul_nonneg (hP_nn B) (le_of_lt (hTg_pos A B x)))
        ⟨B₀, Finset.mem_univ B₀, mul_pos hB₀ (hTg_pos A B₀ x)⟩
    have hG_pos : ∀ B, 0 < G B := fun B => powerMean_pos _ p (fun y => hg _)
    -- Conditional representation: P_{i+1,t} g = K *ᵥ w_flat where K averages over the i+1 marks of S.
    let wFlat : (Σ A : Slice n i, CoAlphabet A) → ℝ := fun p => w p.1 p.2
    let K : Matrix (Slice n (i + 1)) (Σ A : Slice n i, CoAlphabet A) ℝ :=
      Matrix.of fun S p => if insertSlice p.1 p.2.1 p.2.2 = S then ((i + 1 : ℕ) : ℝ)⁻¹ else 0
    have hheat_eq : (sliceGen n (i + 1) (by omega)).heatOp t g = K *ᵥ wFlat := by
      ext S
      let eS : Slice n (i + 1) → ℝ := Pi.single S (1 : ℝ)
      have hext := slice_extension_identity h2i' ht eS g
      have hLHS : (sliceLaw n (i + 1) (by omega)).inner eS
          ((sliceGen n (i + 1) (by omega)).heatOp t g) =
          (sliceLaw n (i + 1) (by omega)).prob S *
            ((sliceGen n (i + 1) (by omega)).heatOp t g) S := by
        unfold Law.inner Law.expect
        rw [Finset.sum_eq_single S]
        · simp [eS]
        · intro T _ hne; simp [eS, hne]
        · intro h; exact absurd (Finset.mem_univ S) h
      have hchoose : (i + 1) * Nat.choose n (i + 1) = (n - i) * Nat.choose n i := by
        have := Nat.choose_succ_right_eq n i; linarith
      have hchoose_r : ((i + 1 : ℕ) : ℝ) * (Nat.choose n (i + 1) : ℝ) =
          ((n - i : ℕ) : ℝ) * (Nat.choose n i : ℝ) := by exact_mod_cast hchoose
      have hRHS : (sliceLaw n i (by omega)).expect (fun A =>
          ∑ B : Slice n i, (sliceGen n i (by omega)).heatKernel t A B *
            (coLaw A (by omega)).inner (fun x => eS (insertSlice A x.1 x.2))
              (condTransMat h2i' t A B *ᵥ fun y => g (insertSlice B y.1 y.2))) =
          (sliceLaw n (i + 1) (by omega)).prob S * (K *ᵥ wFlat) S := by
        have hstep1 : (sliceLaw n i (by omega)).expect (fun A =>
            ∑ B : Slice n i, (sliceGen n i (by omega)).heatKernel t A B *
              (coLaw A (by omega)).inner (fun x => eS (insertSlice A x.1 x.2))
                (condTransMat h2i' t A B *ᵥ fun y => g (insertSlice B y.1 y.2))) =
            ((Nat.choose n i : ℝ) * ((n - i : ℕ) : ℝ))⁻¹ *
              ∑ p : (Σ A : Slice n i, CoAlphabet A), eS (insertSlice p.1 p.2.1 p.2.2) * wFlat p := by
          have hprob_i : ∀ A : Slice n i, (sliceLaw n i (by omega)).prob A = (Nat.choose n i : ℝ)⁻¹ :=
            fun _ => by simp [sliceLaw, Law.uniform]
          unfold Law.inner Law.expect coLaw Law.uniform
          simp only [hprob_i, card_coAlphabet]
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          have hinner : ∑ B : Slice n i, (sliceGen n i (by omega)).heatKernel t A B *
              ∑ x : CoAlphabet A, ((n - i : ℕ) : ℝ)⁻¹ * (eS (insertSlice A x.1 x.2) *
                (condTransMat h2i' t A B *ᵥ fun y => g (insertSlice B y.1 y.2)) x) =
              ((n - i : ℕ) : ℝ)⁻¹ * ∑ x : CoAlphabet A, eS (insertSlice A x.1 x.2) * w A x := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [w, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by ring
          rw [hinner, ← mul_assoc, ← mul_inv]
        rw [hstep1]
        have hKmul : (K *ᵥ wFlat) S =
            ((i + 1 : ℕ) : ℝ)⁻¹ * ∑ p : (Σ A : Slice n i, CoAlphabet A),
              eS (insertSlice p.1 p.2.1 p.2.2) * wFlat p := by
          simp only [Matrix.mulVec, dotProduct, K, Matrix.of_apply, eS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h : insertSlice p.1 p.2.1 p.2.2 = S
          · simp [h]
          · simp [h]
        rw [hKmul]
        have hprobS : (sliceLaw n (i + 1) (by omega)).prob S = (Nat.choose n (i + 1) : ℝ)⁻¹ := by
          simp [sliceLaw, Law.uniform]
        rw [hprobS, ← mul_assoc]
        congr 1
        have hch_ne : (Nat.choose n (i + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        have hchk_ne : (Nat.choose n i : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        have hm_ne : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hi1_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
        field_simp [hch_ne, hchk_ne, hm_ne, hi1_ne]
        nlinarith [hchoose_r]
      rw [hLHS, hRHS] at hext
      exact mul_left_cancel₀ (ne_of_gt ((sliceLaw n (i + 1) (by omega)).pos S)) hext
    -- Verify K is a stationary stochastic matrix from sigmaLaw to sliceLaw n (i+1).
    let μSig := (sliceLaw n i (by omega)).sigmaLaw (fun A => coLaw A (by omega))
    have hK_nn : ∀ S p, 0 ≤ K S p := fun S p => by
      simp only [K, Matrix.of_apply]
      split_ifs
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · exact le_refl 0
    have hK_row : ∀ S, ∑ p, K S p = 1 := by
      intro S
      simp only [K, Matrix.of_apply]
      rw [Fintype.sum_sigma]
      have h1 := sum_coAlphabet_eq_sum_mem (n := n) (k := i)
        (fun T _ => if T = S then ((i + 1 : ℕ) : ℝ)⁻¹ else 0)
      rw [h1]
      rw [Finset.sum_eq_single S]
      · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe, S.2, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))
      · intro T _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ S) h
    have hK_col : ∀ p, ∑ S, (sliceLaw n (i + 1) (by omega)).prob S * K S p = μSig.prob p := by
      intro p
      simp only [K, Matrix.of_apply]
      rw [Finset.sum_eq_single (insertSlice p.1 p.2.1 p.2.2)]
      · simp only [↓reduceIte, μSig, Law.sigmaLaw, sliceLaw, coLaw, Law.uniform,
          card_slice, card_coAlphabet]
        have hchoose : (i + 1) * Nat.choose n (i + 1) = (n - i) * Nat.choose n i := by
          have := Nat.choose_succ_right_eq n i; linarith
        have hchoose_r : ((i + 1 : ℕ) : ℝ) * (Nat.choose n (i + 1) : ℝ) =
            ((n - i : ℕ) : ℝ) * (Nat.choose n i : ℝ) := by exact_mod_cast hchoose
        have hch_ne : (Nat.choose n (i + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        have hchk_ne : (Nat.choose n i : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        have hm_ne : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hi1_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
        field_simp [hch_ne, hchk_ne, hm_ne, hi1_ne]
        nlinarith [hchoose_r]
      · intro S _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 1: Conditional averaging + nested q-means.
    have hstep1 : powerMean (sliceLaw n i (by omega)) q (fun A => powerMean (coLaw A (by omega)) q (w A)) ≤
        powerMean (sliceLaw n (i + 1) (by omega)) q ((sliceGen n (i + 1) (by omega)).heatOp t g) := by
      rw [hheat_eq]
      calc powerMean (sliceLaw n i (by omega)) q (fun A => powerMean (coLaw A (by omega)) q (w A))
          = powerMean μSig q wFlat :=
            (powerMean_nested (sliceLaw n i (by omega)) (fun A => coLaw A (by omega)) q
              (fun p => hw_pos p.1 p.2)).symm
        _ ≤ powerMean (sliceLaw n (i + 1) (by omega)) q (K *ᵥ wFlat) :=
            powerMean_le_of_stochastic (sliceLaw n (i + 1) (by omega)) μSig K
              hK_nn hK_row hK_col (le_of_lt hq1) (fun p => hw_pos p.1 p.2)
    -- Step 2: Pointwise concavity of M_q^{D_A} + fiber comparison (eq:fiber).
    have hstep2_pt : ∀ A : Slice n i,
        ((sliceGen n i (by omega)).heatOp t G) A ≤ powerMean (coLaw A (by omega)) q (w A) := by
      intro A
      have hconc := powerMean_convex_comb (coLaw A (by omega)) hq1 Finset.univ
        (fun B => (sliceGen n i (by omega)).heatKernel t A B)
        (fun B => condTransMat h2i' t A B *ᵥ fun y => g (insertSlice B y.1 y.2))
        (fun B _ => (sliceGen n i (by omega)).heatKernel_nonneg (le_of_lt ht) A B)
        ((sliceGen n i (by omega)).heatKernel_row_sum t A)
        (fun B _ x => hTg_pos A B x)
      have hfiber : ((sliceGen n i (by omega)).heatOp t G) A ≤
          ∑ B : Slice n i, (sliceGen n i (by omega)).heatKernel t A B *
            powerMean (coLaw A (by omega)) q
              (condTransMat h2i' t A B *ᵥ fun y => g (insertSlice B y.1 y.2)) := by
        simp only [RevGenerator.heatOp, RevGenerator.heatKernel, Matrix.mulVec, dotProduct]
        refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_
          ((sliceGen n i (by omega)).heatKernel_nonneg (le_of_lt ht) A B)
        exact condTransMat_fiber_comparison h2i' hqp hp1 ht A B
          (hb i (Nat.lt_succ_self i) A B) (fun y => g (insertSlice B y.1 y.2)) (fun y => hg _)
      exact le_trans hfiber hconc
    have hstep2 : powerMean (sliceLaw n i (by omega)) q ((sliceGen n i (by omega)).heatOp t G) ≤
        powerMean (sliceLaw n i (by omega)) q (fun A => powerMean (coLaw A (by omega)) q (w A)) :=
      powerMean_mono (sliceLaw n i (by omega)) q
        (fun A => (sliceGen n i (by omega)).heatOp_pos (le_of_lt ht) hG_pos A) hstep2_pt
    -- Step 3: Induction hypothesis at rank i.
    have hstep3 : powerMean (sliceLaw n i (by omega)) p G ≤
        powerMean (sliceLaw n i (by omega)) q ((sliceGen n i (by omega)).heatOp t G) :=
      ih (by omega) (fun j hj A B => hb j (Nat.lt_trans hj (Nat.lt_succ_self i)) A B) G hG_pos
    -- Step 4: Nested p-mean identity M_p^B(G) = M_p(g).
    have hstep4 : powerMean (sliceLaw n (i + 1) (by omega)) p g =
        powerMean (sliceLaw n i (by omega)) p G := by
      rw [← powerMean_sigmaLaw_insert (by omega) p g]
      exact powerMean_nested (sliceLaw n i (by omega)) (fun A => coLaw A (by omega)) p (fun p => hg _)
    rw [hstep4]
    exact le_trans hstep3 (le_trans hstep2 hstep1)

end SliceInduction

section TheoremOne

/-- Theorem 1 (`eq:finite`): finite-rank upper bound on the reverse hypercontractivity time
`T⁻_{p,q}(L_k) ≤ τ(p, q) / (1 - 2(k - 1)/n)` for every `1 ≤ k ≤ n / 2`. -/
theorem slice_time_finite_bound {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
      ENNReal.ofReal (tau p q / (1 - 2 * ((k : ℝ) - 1) / (n : ℝ))) := by
  have hρ_pos : 0 < rhoStar p q := rhoStar_pos hqp hp1
  have hρ_lt1 : rhoStar p q < 1 :=
    lt_of_le_of_lt (rhoStar_le_rhoZero hqp hp1) (rhoZero_pos_lt_one hqp hp1).2
  have hτ_pos : 0 < tau p q := by
    unfold tau; linarith [Real.log_neg hρ_pos hρ_lt1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 1 - 2 * ((k : ℝ) - 1) / (n : ℝ) := by
    have hlt : 2 * ((k : ℝ) - 1) < (n : ℝ) := by
      have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
      linarith
    rw [sub_pos, div_lt_one hn_pos]
    exact hlt
  let t : ℝ := tau p q / (1 - 2 * ((k : ℝ) - 1) / (n : ℝ))
  have ht_pos : 0 < t := div_pos hτ_pos hden_pos
  apply RevGenerator.revHyperTime_le_ofReal _ (le_of_lt ht_pos)
  intro g hg
  refine slice_heatOp_reverse_hyper_ind n hqp hp1 ht_pos k h2k ?_ g hg
  intro j hj A B
  have hb := (bCoeff_bounds (by omega : 2 * j + 2 ≤ n) ht_pos A B).2
  refine le_trans hb ?_
  have hjle : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have : j + 1 ≤ k := hj
    have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hrate : 1 - 2 * ((k : ℝ) - 1) / (n : ℝ) ≤ 1 - 2 * (j : ℝ) / (n : ℝ) := by
    have : 2 * (j : ℝ) / (n : ℝ) ≤ 2 * ((k : ℝ) - 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    linarith
  have hexp_le : -t * (1 - 2 * (j : ℝ) / (n : ℝ)) ≤ Real.log (rhoStar p q) := by
    have hmul : tau p q ≤ t * (1 - 2 * (j : ℝ) / (n : ℝ)) := by
      have hteq : tau p q = t * (1 - 2 * ((k : ℝ) - 1) / (n : ℝ)) := by
        dsimp only [t]; rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]
      rw [hteq]
      exact mul_le_mul_of_nonneg_left hrate (le_of_lt ht_pos)
    unfold tau at hmul
    linarith
  calc Real.exp (-t * (1 - 2 * (j : ℝ) / (n : ℝ)))
      ≤ Real.exp (Real.log (rhoStar p q)) := Real.exp_le_exp.mpr hexp_le
    _ = rhoStar p q := Real.exp_log hρ_pos

/-- Lifting a two-point test function along the event `{0 ∈ S}` shows that any admissible time `s`
for `L_k` is admissible for two-point resampling at mass `ε = k / n` and correlation `e^{-s}`. -/
theorem slice_twoPoint_admissible {p q s : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hadm : ∀ g : Slice n k → ℝ, (∀ S, 0 < g S) →
      powerMean (sliceLaw n k (rankLE h2k)) p g ≤
        powerMean (sliceLaw n k (rankLE h2k)) q ((sliceGen n k (rankLE h2k)).heatOp s g)) :
    let ε : ℝ := (k : ℝ) / (n : ℝ)
    have hε0 : 0 < ε := div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (hk1.trans (rankLE h2k)))
    have hε1 : ε < 1 := (div_lt_one (Nat.cast_pos.mpr (hk1.trans (rankLE h2k)))).mpr
      (Nat.cast_lt.mpr (show k < n from (add_le_add (le_refl k) hk1).trans ((two_mul k).symm.le.trans h2k)))
    ∀ f : Bool → ℝ, (∀ b, 0 < f b) →
      powerMean (Law.twoPoint ε hε0 hε1) p f ≤
        powerMean (Law.twoPoint ε hε0 hε1) q
          (resamplingOp (Law.twoPoint ε hε0 hε1) (Real.exp (-s)) f) := by
  intro ε hε0 hε1 f hf
  let i₀ : Fin n := ⟨0, by omega⟩
  have hexp_eq : ∀ h : Bool → ℝ,
      (sliceLaw n k (by omega)).expect (fun S => h (decide (i₀ ∈ S.1))) =
        (Law.twoPoint ε hε0 hε1).expect h := by
    intro h
    have hrew : (fun S : Slice n k => h (decide (i₀ ∈ S.1))) =
        fun S => (h true - h false) * coordInd n k i₀ S + h false := by
      ext S
      by_cases hi : i₀ ∈ S.1 <;> simp [coordInd, hi]
    rw [hrew, (sliceLaw n k (by omega)).expect_add, (sliceLaw n k (by omega)).expect_smul,
      (sliceLaw n k (by omega)).expect_const,
      sliceLaw_expect_indicator n k (by omega) (by omega) i₀]
    simp only [Law.expect, Law.twoPoint, Fintype.sum_bool, ε, ↓reduceIte, Bool.false_eq_true]
    ring
  have hmean_eq : ∀ (r : ℝ) (h : Bool → ℝ),
      powerMean (sliceLaw n k (by omega)) r (fun S => h (decide (i₀ ∈ S.1))) =
        powerMean (Law.twoPoint ε hε0 hε1) r h := by
    intro r h
    by_cases hr : r = 0
    · simp only [powerMean, hr, ↓reduceIte]; congr 1; exact hexp_eq (fun b => Real.log (h b))
    · simp only [powerMean, hr, ↓reduceIte]; congr 1; exact hexp_eq (fun b => (h b) ^ r)
  let g : Slice n k → ℝ := fun S => f (decide (i₀ ∈ S.1))
  have hg : ∀ S, 0 < g S := fun S => hf _
  have h1 := hadm g hg
  have hg_aff : g = fun S => (f true - f false) * coordInd n k i₀ S + f false := by
    ext S; by_cases hi : i₀ ∈ S.1 <;> simp [g, coordInd, hi]
  have hheat : (sliceGen n k (by omega)).heatOp s g =
      fun S => resamplingOp (Law.twoPoint ε hε0 hε1) (Real.exp (-s)) f (decide (i₀ ∈ S.1)) := by
    rw [hg_aff, sliceGen_indicator_heatOp n k (by omega) (by omega) i₀]
    ext S
    simp only [resamplingOp, Law.expect, Law.twoPoint, Fintype.sum_bool, ε, ↓reduceIte, Bool.false_eq_true]
    by_cases hi : i₀ ∈ S.1 <;> simp [coordInd, hi] <;> ring
  rw [hheat, hmean_eq p f, hmean_eq q] at h1
  exact h1

/-- Theorem 1 (conjugate part): when `(1 - p)(1 - q) = 1`, `τ(p, q) = -log(1 - p)` and
`T⁻_{p,q}(L_k) ≥ τ(p, q)` at every rank `1 ≤ k ≤ n / 2`. -/
theorem slice_time_conjugate {p q : ℝ} (hqp : q < p) (hp1 : p < 1) (hconj : IsConjugate p q)
    {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    tau p q = -Real.log (1 - p) ∧
      ENNReal.ofReal (tau p q) ≤ (sliceGen n k (rankLE h2k)).revHyperTime p q := by
  have hρ_eq : rhoStar p q = rhoZero p q := (rhoStar_eq_rhoZero_iff_conjugate hqp hp1).mpr hconj
  have hρ0_eq : rhoZero p q = 1 - p := by
    unfold rhoZero
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hqp hp1)
    have hdiv : (1 - p) / (1 - q) = (1 - p) ^ 2 := by
      have hc : (1 - p) * (1 - q) = 1 := hconj
      field_simp [ne_of_gt h1q]
      nlinarith
    rw [hdiv, Real.sqrt_sq (le_of_lt h1p)]
  have hτ_eq : tau p q = -Real.log (1 - p) := by
    unfold tau; rw [hρ_eq, hρ0_eq]
  refine ⟨hτ_eq, ?_⟩
  apply RevGenerator.ofReal_le_revHyperTime
  intro s hs hadm
  have h2pt := slice_twoPoint_admissible hk1 h2k hadm
  have hε0 : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hε1 : (k : ℝ) / (n : ℝ) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : k < n)
  have hexp_le : Real.exp (-s) ≤ rhoZero p q :=
    rare_event_le_rhoZero hqp hp1 hε0 hε1 (le_of_lt (Real.exp_pos _))
      (Real.exp_le_one_iff.mpr (by linarith)) h2pt
  rw [← hρ_eq] at hexp_le
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  unfold tau
  linarith

/-- Theorem 1 (`eq:limit`): as `k / n → 0` with `1 ≤ k ≤ n / 2`,
`T⁻_{p,q}(L_k) = τ(p, q) + O_{p,q}(k / n)`. -/
theorem slice_time_asymptotic {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    ∃ δ > 0, ∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      (k : ℝ) / (n : ℝ) ≤ δ →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≠ ⊤ ∧
      |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤
        C * ((k : ℝ) / (n : ℝ)) := by
  have hρ_pos : 0 < rhoStar p q := rhoStar_pos hqp hp1
  have hρ_lt1 : rhoStar p q < 1 :=
    lt_of_le_of_lt (rhoStar_le_rhoZero hqp hp1) (rhoZero_pos_lt_one hqp hp1).2
  have hτ_pos : 0 < tau p q := by unfold tau; linarith [Real.log_neg hρ_pos hρ_lt1]
  rcases rare_event_upper hqp hp1 with ⟨C_rare, hCrare_pos, ε₀, ⟨hε0_pos, _⟩, hrare⟩
  let δ : ℝ := min (ε₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  let C : ℝ := max (4 * tau p q) (C_rare / rhoStar p q)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨δ, hδ_pos, C, hC_pos, fun n k hk1 h2k hsmall => ?_⟩
  let ε : ℝ := (k : ℝ) / (n : ℝ)
  have hε0 : 0 < ε := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hε_lt_ε0 : ε < ε₀ := lt_of_le_of_lt (le_trans hsmall (min_le_left _ _)) (by linarith)
  have hε_le_qtr : ε ≤ 1 / 4 := le_trans hsmall (min_le_right _ _)
  have hε1 : ε < 1 := lt_of_le_of_lt hε_le_qtr (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let T := (sliceGen n k (by omega)).revHyperTime p q
  -- Upper bound from eq:finite:
  have hfin := slice_time_finite_bound hqp hp1 hk1 h2k
  have hT_ne_top : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin
  have hden_ge_half : (1 / 2 : ℝ) ≤ 1 - 2 * ((k : ℝ) - 1) / (n : ℝ) := by
    have : 2 * ((k : ℝ) - 1) / (n : ℝ) ≤ 2 * ε := by
      dsimp only [ε]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    linarith
  have hden_pos : 0 < 1 - 2 * ((k : ℝ) - 1) / (n : ℝ) := by linarith
  have hT_ub : T.toReal ≤ tau p q / (1 - 2 * ((k : ℝ) - 1) / (n : ℝ)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    rwa [ENNReal.toReal_ofReal (le_of_lt (div_pos hτ_pos hden_pos))] at h1
  have hub_err : T.toReal - tau p q ≤ C * ε := by
    set u : ℝ := 2 * ((k : ℝ) - 1) / (n : ℝ)
    have hdiff : tau p q / (1 - u) - tau p q = tau p q * u / (1 - u) := by
      field_simp [ne_of_gt hden_pos]; ring
    have hnum_le : u ≤ 2 * ε := by
      dsimp only [u, ε]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    have hfrac_le : tau p q * u / (1 - u) ≤ 4 * tau p q * ε := by
      rw [div_le_iff₀ hden_pos]
      calc tau p q * u ≤ tau p q * (2 * ε) := mul_le_mul_of_nonneg_left hnum_le (le_of_lt hτ_pos)
        _ = 4 * tau p q * ε * (1 / 2) := by ring
        _ ≤ 4 * tau p q * ε * (1 - u) := mul_le_mul_of_nonneg_left hden_ge_half (by positivity)
    have hC_ge : 4 * tau p q ≤ C := le_max_left _ _
    have hC_mul : 4 * tau p q * ε ≤ C * ε := mul_le_mul_of_nonneg_right hC_ge (le_of_lt hε0)
    linarith
  -- Lower bound from slice_twoPoint_admissible + rare_event_upper:
  have hT_ge : ENNReal.ofReal (-Real.log (rhoStar p q + C_rare * ε)) ≤ T := by
    apply RevGenerator.ofReal_le_revHyperTime
    intro s hs hadm
    have h2pt := slice_twoPoint_admissible hk1 h2k hadm
    have hexp_le := hrare ε hε0 hε1 hε_lt_ε0 (Real.exp (-s))
      ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩ h2pt
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    linarith
  have hT_lb : -Real.log (rhoStar p q + C_rare * ε) ≤ T.toReal := by
    have hmono := ENNReal.toReal_mono hT_ne_top hT_ge
    by_cases hnn : 0 ≤ -Real.log (rhoStar p q + C_rare * ε)
    · rwa [ENNReal.toReal_ofReal hnn] at hmono
    · push Not at hnn; linarith [ENNReal.toReal_nonneg (a := T)]
  have hlog_ub : Real.log (rhoStar p q + C_rare * ε) - Real.log (rhoStar p q) ≤
      (C_rare / rhoStar p q) * ε := by
    have hpos : 0 < rhoStar p q + C_rare * ε := by positivity
    rw [← Real.log_div (ne_of_gt hpos) (ne_of_gt hρ_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hρ_pos)
    have h2 : (rhoStar p q + C_rare * ε) / rhoStar p q - 1 = (C_rare / rhoStar p q) * ε := by
      field_simp [ne_of_gt hρ_pos]; ring
    linarith
  have hlb_err : tau p q - T.toReal ≤ C * ε := by
    have hC_ge : C_rare / rhoStar p q ≤ C := le_max_right _ _
    have hmul : (C_rare / rhoStar p q) * ε ≤ C * ε := mul_le_mul_of_nonneg_right hC_ge (le_of_lt hε0)
    unfold tau
    linarith
  exact ⟨hT_ne_top, abs_le.mpr ⟨by linarith, hub_err⟩⟩

/-- Theorem 1 (nonconjugate rank-one part): for nonconjugate `q < p < 1`,
`τ(p, q) - T⁻_{p,q}(L_1) = Θ_{p,q}(1 / n)` for all `n ≥ 2`. -/
theorem slice_time_nonconjugate_rank_one {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    (hnc : ¬ IsConjugate p q) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
      let T := (sliceGen n 1 ((Nat.le_succ 1).trans hn)).revHyperTime p q
      T ≠ ⊤ ∧ c₁ / (n : ℝ) ≤ tau p q - T.toReal ∧ tau p q - T.toReal ≤ c₂ / (n : ℝ) := by
  rcases rank_one_time_gap hqp hp1 hnc with ⟨c₁, hc1, c₂, hc2, hgap⟩
  refine ⟨c₁, hc1, c₂, hc2, fun n hn => ?_⟩
  have h := hgap n hn
  have heq := sliceGen_rank_one_time_eq (n := n) (by omega) p q
  simpa only [heq] using h

/-- Theorem 1 (optimality of `O(k/n)`): for nonconjugate `q < p < 1`, the error in `(eq:limit)`
cannot be replaced uniformly by `o(k / n)`. -/
theorem slice_time_not_little_o {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    (hnc : ¬ IsConjugate p q) :
    ¬ (∀ c > 0, ∃ δ > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
        (k : ℝ) / (n : ℝ) ≤ δ →
        |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤
          c * ((k : ℝ) / (n : ℝ))) := by
  rcases slice_time_nonconjugate_rank_one hqp hp1 hnc with ⟨c₁, hc1, _, _, hgap⟩
  intro hlo
  rcases hlo (c₁ / 2) (by linarith) with ⟨δ, hδ, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  let n : ℕ := max 2 m
  have hn2 : 2 ≤ n := le_max_left 2 m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmall : (1 : ℝ) / (n : ℝ) ≤ δ := by
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_right 2 m)
    rw [div_le_iff₀ hn_pos]
    have h2 := mul_lt_mul_of_pos_left h1 hδ
    rw [mul_div_cancel₀ _ (ne_of_gt hδ)] at h2
    exact le_of_lt h2
  have h1 := hbound n 1 (le_refl 1) hn2 (by simpa using hsmall)
  have h2 := (hgap n hn2).2.1
  have habs : tau p q - ((sliceGen n 1 (by omega)).revHyperTime p q).toReal ≤ (c₁ / 2) * (1 / (n : ℝ)) := by
    have := (abs_le.mp h1).1
    simpa using (show tau p q - ((sliceGen n 1 (by omega)).revHyperTime p q).toReal ≤
      (c₁ / 2) * (1 / (n : ℝ)) by linarith)
  have hmul : c₁ / (n : ℝ) ≤ (c₁ / 2) / (n : ℝ) := by
    calc c₁ / (n : ℝ) ≤ tau p q - ((sliceGen n 1 (by omega)).revHyperTime p q).toReal := h2
      _ ≤ (c₁ / 2) * (1 / (n : ℝ)) := habs
      _ = (c₁ / 2) / (n : ℝ) := by ring
  have := (div_le_div_iff_of_pos_right hn_pos).mp hmul
  linarith

end TheoremOne

end SliceRevHyper
