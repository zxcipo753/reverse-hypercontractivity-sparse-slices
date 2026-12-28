module

public import SliceRevHyper.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace SliceRevHyper

section LocalMinHelpers

/-- If `f` vanishes with its first derivative at `x₀` and `f ≥ 0` on a neighborhood of `x₀`,
then its second derivative at `x₀` is nonnegative. -/
theorem deriv2_nonneg_of_local_min {f f' : ℝ → ℝ} {x₀ d₂ : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf0 : f x₀ = 0) (hf'0 : f' x₀ = 0)
    (hf_nonneg : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), 0 ≤ f x)
    (hf_deriv : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), HasDerivAt f (f' x) x)
    (hf'_deriv : HasDerivAt f' d₂ x₀) :
    0 ≤ d₂ := by
  by_contra hd2
  push Not at hd2
  have htend := hf'_deriv.tendsto_slope_zero_right
  have hev := (tendsto_order.mp htend).2 (d₂ / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨η, hη, hball⟩
  let h : ℝ := min (δ / 2) (η / 2)
  have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
  have hsub : Set.Icc x₀ (x₀ + h) ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, min_le_left (δ / 2) (η / 2)]⟩
  have hmvt : ∃ c ∈ Set.Ioo x₀ (x₀ + h), deriv f c = (f (x₀ + h) - f x₀) / ((x₀ + h) - x₀) := by
    apply exists_deriv_eq_slope f (by linarith : x₀ < x₀ + h)
    · intro x hx; exact (hf_deriv x (hsub hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf_deriv x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)).differentiableAt.differentiableWithinAt
  rcases hmvt with ⟨c, ⟨hxc, hch⟩, hslope⟩
  have hc_mem : c ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := hsub ⟨le_of_lt hxc, le_of_lt hch⟩
  rw [(hf_deriv c hc_mem).deriv, hf0, sub_zero, add_sub_cancel_left] at hslope
  have hcx_pos : 0 < c - x₀ := sub_pos.mpr hxc
  have hcx_ball : dist (c - x₀) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hcx_pos]
    have : c - x₀ < h := by linarith
    exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (by linarith))
  have hlt := hball hcx_ball hcx_pos
  simp only [smul_eq_mul, add_sub_cancel, hf'0, sub_zero] at hlt
  have hf'_neg : f' c < 0 := by
    have : (c - x₀)⁻¹ * f' c < 0 := lt_trans hlt (by linarith)
    nlinarith [inv_pos.mpr hcx_pos]
  have hf_neg : f (x₀ + h) < 0 := by
    have := mul_neg_of_neg_of_pos hf'_neg hh_pos
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hh_pos)] at this
    exact this
  have hf_ge : 0 ≤ f (x₀ + h) := hf_nonneg (x₀ + h) (hsub ⟨le_of_lt (by linarith), le_refl _⟩)
  linarith

/-- If `f`, `f'`, `f''` all vanish at `x₀` and `f ≥ 0` on a neighborhood of `x₀`,
then its third derivative at `x₀` vanishes. -/
theorem deriv3_eq_zero_of_local_min {f f' f'' : ℝ → ℝ} {x₀ d₃ : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf0 : f x₀ = 0) (hf'0 : f' x₀ = 0) (hf''0 : f'' x₀ = 0)
    (hf_nonneg : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), 0 ≤ f x)
    (hf_deriv : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), HasDerivAt f' (f'' x) x)
    (hf''_deriv : HasDerivAt f'' d₃ x₀) :
    d₃ = 0 := by
  -- Helper: if d₃ < 0, then f(x₀ + h) < 0 for small h > 0.
  have hge : 0 ≤ d₃ := by
    by_contra hlt
    push Not at hlt
    have htend := hf''_deriv.tendsto_slope_zero_right
    have hev := (tendsto_order.mp htend).2 (d₃ / 2) (by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨η, hη, hball⟩
    let h : ℝ := min (δ / 2) (η / 2)
    have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
    have hsub : Set.Icc x₀ (x₀ + h) ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2, min_le_left (δ / 2) (η / 2)]⟩
    have hmvt1 : ∃ c₁ ∈ Set.Ioo x₀ (x₀ + h), deriv f c₁ = (f (x₀ + h) - f x₀) / ((x₀ + h) - x₀) := by
      apply exists_deriv_eq_slope f (by linarith)
      · intro x hx; exact (hf_deriv x (hsub hx)).continuousAt.continuousWithinAt
      · intro x hx; exact (hf_deriv x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)).differentiableAt.differentiableWithinAt
    rcases hmvt1 with ⟨c₁, ⟨hc1l, hc1r⟩, hs1⟩
    rw [(hf_deriv c₁ (hsub ⟨le_of_lt hc1l, le_of_lt hc1r⟩)).deriv, hf0, sub_zero,
      add_sub_cancel_left] at hs1
    have hmvt2 : ∃ c₂ ∈ Set.Ioo x₀ c₁, deriv f' c₂ = (f' c₁ - f' x₀) / (c₁ - x₀) := by
      apply exists_deriv_eq_slope f' hc1l
      · intro x hx; exact (hf'_deriv x (hsub ⟨hx.1, le_trans hx.2 (le_of_lt hc1r)⟩)).continuousAt.continuousWithinAt
      · intro x hx; exact (hf'_deriv x (hsub ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 hc1r)⟩)).differentiableAt.differentiableWithinAt
    rcases hmvt2 with ⟨c₂, ⟨hc2l, hc2r⟩, hs2⟩
    rw [(hf'_deriv c₂ (hsub ⟨le_of_lt hc2l, le_of_lt (lt_trans hc2r hc1r)⟩)).deriv, hf'0, sub_zero] at hs2
    have hc2_pos : 0 < c₂ - x₀ := sub_pos.mpr hc2l
    have hc2_ball : dist (c₂ - x₀) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc2_pos]
      have : c₂ - x₀ < h := by linarith
      exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (by linarith))
    have hspec := hball hc2_ball hc2_pos
    simp only [smul_eq_mul, add_sub_cancel, hf''0, sub_zero] at hspec
    have hf''_neg : f'' c₂ < 0 := by
      have : (c₂ - x₀)⁻¹ * f'' c₂ < 0 := lt_trans hspec (by linarith)
      nlinarith [inv_pos.mpr hc2_pos]
    have hf'_neg : f' c₁ < 0 := by
      have := mul_neg_of_neg_of_pos hf''_neg (sub_pos.mpr hc1l)
      rwa [hs2, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hc1l))] at this
    have hf_neg : f (x₀ + h) < 0 := by
      have := mul_neg_of_neg_of_pos hf'_neg hh_pos
      rwa [hs1, div_mul_cancel₀ _ (ne_of_gt hh_pos)] at this
    linarith [hf_nonneg (x₀ + h) (hsub ⟨le_of_lt (by linarith), le_refl _⟩)]
  -- Symmetrically, if d₃ > 0, then f(x₀ - h) < 0 for small h > 0.
  have hle : d₃ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have htend := hf''_deriv.tendsto_slope_zero_left
    have hev := (tendsto_order.mp htend).1 (d₃ / 2) (by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨η, hη, hball⟩
    let h : ℝ := min (δ / 2) (η / 2)
    have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
    have hsub : Set.Icc (x₀ - h) x₀ ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun x hx =>
      ⟨by linarith [hx.1, min_le_left (δ / 2) (η / 2)], by linarith [hx.2]⟩
    have hmvt1 : ∃ c₁ ∈ Set.Ioo (x₀ - h) x₀, deriv f c₁ = (f x₀ - f (x₀ - h)) / (x₀ - (x₀ - h)) := by
      apply exists_deriv_eq_slope f (by linarith)
      · intro x hx; exact (hf_deriv x (hsub hx)).continuousAt.continuousWithinAt
      · intro x hx; exact (hf_deriv x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)).differentiableAt.differentiableWithinAt
    rcases hmvt1 with ⟨c₁, ⟨hc1l, hc1r⟩, hs1⟩
    rw [(hf_deriv c₁ (hsub ⟨le_of_lt hc1l, le_of_lt hc1r⟩)).deriv, hf0, zero_sub,
      sub_sub_cancel] at hs1
    have hmvt2 : ∃ c₂ ∈ Set.Ioo c₁ x₀, deriv f' c₂ = (f' x₀ - f' c₁) / (x₀ - c₁) := by
      apply exists_deriv_eq_slope f' hc1r
      · intro x hx; exact (hf'_deriv x (hsub ⟨le_trans (le_of_lt hc1l) hx.1, hx.2⟩)).continuousAt.continuousWithinAt
      · intro x hx; exact (hf'_deriv x (hsub ⟨le_of_lt (lt_trans hc1l hx.1), le_of_lt hx.2⟩)).differentiableAt.differentiableWithinAt
    rcases hmvt2 with ⟨c₂, ⟨hc2l, hc2r⟩, hs2⟩
    rw [(hf'_deriv c₂ (hsub ⟨le_of_lt (lt_trans hc1l hc2l), le_of_lt hc2r⟩)).deriv, hf'0, zero_sub] at hs2
    have hc2_neg : c₂ - x₀ < 0 := sub_neg.mpr hc2r
    have hc2_ball : dist (c₂ - x₀) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hc2_neg]
      have : -(c₂ - x₀) < h := by linarith
      exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (by linarith))
    have hspec := hball hc2_ball hc2_neg
    simp only [smul_eq_mul, add_sub_cancel, hf''0, sub_zero] at hspec
    have hf''_neg : f'' c₂ < 0 := by
      have : 0 < (c₂ - x₀)⁻¹ * f'' c₂ := lt_trans (by linarith) hspec
      have hinv : (c₂ - x₀)⁻¹ < 0 := inv_lt_zero.mpr hc2_neg
      nlinarith
    have hf'_pos : 0 < f' c₁ := by
      have := mul_neg_of_neg_of_pos hf''_neg (sub_pos.mpr hc1r)
      rw [hs2, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hc1r))] at this
      linarith
    have hf_neg : f (x₀ - h) < 0 := by
      have := mul_pos hf'_pos hh_pos
      rw [hs1, div_mul_cancel₀ _ (ne_of_gt hh_pos)] at this
      linarith
    linarith [hf_nonneg (x₀ - h) (hsub ⟨le_refl _, le_of_lt (by linarith)⟩)]
  exact le_antisymm hle hge

end LocalMinHelpers

section ScalarLemma

/-- Derivatives of `Δ_ρ(x)` on `(0, ∞)` for `ρ ∈ [0, 1]`. -/
theorem hasDerivAt_deltaRho {p q ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : 0 < x) :
    HasDerivAt (deltaRho p q ρ)
      ((1 - x ^ (p - 1)) - ρ * (1 - (1 + ρ * (x - 1)) ^ (q - 1))) x := by
  have hy : 0 < 1 + ρ * (x - 1) := by
    have : 1 + ρ * (x - 1) = (1 - ρ) + ρ * x := by ring
    rw [this]
    rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
    · linarith
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hρ1) (mul_pos hρ0' hx)
  have hlin : HasDerivAt (fun y : ℝ => 1 + ρ * (y - 1)) ρ x := by
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (h1.const_mul ρ)
  have hcomp : HasDerivAt (fun y : ℝ => psiR q (1 + ρ * (y - 1)))
      ((1 - (1 + ρ * (x - 1)) ^ (q - 1)) * ρ) x := by
    simpa only [Function.comp_def] using (hasDerivAt_psiR q hy).comp x hlin
  have hsub := (hasDerivAt_psiR p hx).fun_sub hcomp
  have hsimp : (1 - x ^ (p - 1)) - (1 - (1 + ρ * (x - 1)) ^ (q - 1)) * ρ =
      (1 - x ^ (p - 1)) - ρ * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) := by ring
  rwa [hsimp] at hsub

theorem hasDerivAt_deltaRho_deriv {p q ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (1 - y ^ (p - 1)) - ρ * (1 - (1 + ρ * (y - 1)) ^ (q - 1)))
      ((1 - p) * x ^ (p - 2) - ρ ^ 2 * (1 - q) * (1 + ρ * (x - 1)) ^ (q - 2)) x := by
  have hy : 0 < 1 + ρ * (x - 1) := by
    have : 1 + ρ * (x - 1) = (1 - ρ) + ρ * x := by ring
    rw [this]
    rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
    · linarith
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hρ1) (mul_pos hρ0' hx)
  have hlin : HasDerivAt (fun y : ℝ => 1 + ρ * (y - 1)) ρ x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (((hasDerivAt_id x).sub_const 1).const_mul ρ)
  have hcomp : HasDerivAt (fun y : ℝ => 1 - (1 + ρ * (y - 1)) ^ (q - 1))
      (((1 - q) * (1 + ρ * (x - 1)) ^ (q - 2)) * ρ) x := by
    simpa only [Function.comp_def] using (hasDerivAt_psiR_deriv q hy).comp x hlin
  have hsub := (hasDerivAt_psiR_deriv p hx).fun_sub (hcomp.const_mul ρ)
  have hsimp : (1 - p) * x ^ (p - 2) - ρ * ((1 - q) * (1 + ρ * (x - 1)) ^ (q - 2) * ρ) =
      (1 - p) * x ^ (p - 2) - ρ ^ 2 * (1 - q) * (1 + ρ * (x - 1)) ^ (q - 2) := by ring
  rwa [hsimp] at hsub

theorem hasDerivAt_deltaRho_deriv2 {p q ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (1 - p) * y ^ (p - 2) - ρ ^ 2 * (1 - q) * (1 + ρ * (y - 1)) ^ (q - 2))
      ((1 - p) * (p - 2) * x ^ (p - 3) - ρ ^ 3 * (1 - q) * (q - 2) * (1 + ρ * (x - 1)) ^ (q - 3)) x := by
  have hy : 0 < 1 + ρ * (x - 1) := by
    have : 1 + ρ * (x - 1) = (1 - ρ) + ρ * x := by ring
    rw [this]
    rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
    · linarith
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hρ1) (mul_pos hρ0' hx)
  have h1 : HasDerivAt (fun y : ℝ => (1 - p) * y ^ (p - 2))
      ((1 - p) * ((p - 2) * x ^ (p - 2 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul (1 - p)
  have hlin : HasDerivAt (fun y : ℝ => 1 + ρ * (y - 1)) ρ x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (((hasDerivAt_id x).sub_const 1).const_mul ρ)
  have h2 : HasDerivAt (fun y : ℝ => (1 + ρ * (y - 1)) ^ (q - 2))
      (ρ * (q - 2) * (1 + ρ * (x - 1)) ^ (q - 2 - 1)) x :=
    hlin.rpow_const (Or.inl (ne_of_gt hy))
  have hsub := h1.fun_sub (h2.const_mul (ρ ^ 2 * (1 - q)))
  have hp3 : p - 2 - 1 = p - 3 := by ring
  have hq3 : q - 2 - 1 = q - 3 := by ring
  have hsimp : (1 - p) * ((p - 2) * x ^ (p - 2 - 1)) -
      ρ ^ 2 * (1 - q) * (ρ * (q - 2) * (1 + ρ * (x - 1)) ^ (q - 2 - 1)) =
      (1 - p) * (p - 2) * x ^ (p - 3) -
        ρ ^ 3 * (1 - q) * (q - 2) * (1 + ρ * (x - 1)) ^ (q - 3) := by
    rw [hp3, hq3]; ring
  rwa [hsimp] at hsub

theorem rhoZero_pos_lt_one {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    0 < rhoZero p q ∧ rhoZero p q < 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hqp hp1)
  have hlt : (1 - p) / (1 - q) < 1 := (div_lt_one h1q).mpr (by linarith)
  have hpos : 0 < (1 - p) / (1 - q) := div_pos h1p h1q
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  rw [rhoZero, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1), one_pow]
  exact hlt

theorem zero_mem_feasibleSet {p q : ℝ} (hp1 : p < 1) :
    (0 : ℝ) ∈ feasibleSet p q := by
  refine ⟨⟨le_refl 0, by norm_num⟩, fun x hx => ?_⟩
  simp [deltaRho, psiR_one, psiR_nonneg hp1 hx]

theorem feasibleSet_downward {p q ρ₁ ρ₂ : ℝ} (hq1 : q < 1)
    (h2 : ρ₂ ∈ feasibleSet p q) (h0 : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) :
    ρ₁ ∈ feasibleSet p q := by
  refine ⟨⟨h0, le_trans hle h2.1.2⟩, fun x hx => ?_⟩
  rcases eq_or_lt_of_le h2.1.1 with hρ2 | hρ2pos
  · have hρ1 : ρ₁ = 0 := le_antisymm (by linarith) h0
    subst hρ1
    have h2' := h2.2 x hx
    rw [← hρ2] at h2'
    exact h2'
  · let t : ℝ := ρ₁ / ρ₂
    have ht0 : 0 ≤ t := div_nonneg h0 (le_of_lt hρ2pos)
    have ht1 : t ≤ 1 := (div_le_one hρ2pos).mpr hle
    have hlin : 1 + ρ₁ * (x - 1) = (1 - t) * 1 + t * (1 + ρ₂ * (x - 1)) := by
      have : t * ρ₂ = ρ₁ := div_mul_cancel₀ ρ₁ (ne_of_gt hρ2pos)
      calc 1 + ρ₁ * (x - 1) = 1 + (t * ρ₂) * (x - 1) := by rw [this]
        _ = (1 - t) * 1 + t * (1 + ρ₂ * (x - 1)) := by ring
    have hy2 : 0 < 1 + ρ₂ * (x - 1) := by
      have : 1 + ρ₂ * (x - 1) = (1 - ρ₂) + ρ₂ * x := by ring
      rw [this]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h2.1.2) (mul_pos hρ2pos hx)
    have hconv := (convexOn_psiR hq1).2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hy2
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, psiR_one, mul_zero, zero_add] at hconv
    rw [← hlin] at hconv
    have hpsi_le : psiR q (1 + ρ₁ * (x - 1)) ≤ psiR q (1 + ρ₂ * (x - 1)) :=
      le_trans hconv (mul_le_of_le_one_left (psiR_nonneg hq1 hy2) ht1)
    have h2x := h2.2 x hx
    unfold deltaRho at h2x ⊢
    linarith

theorem feasibleSet_isClosed (p q : ℝ) : IsClosed (feasibleSet p q) := by
  have heq : feasibleSet p q =
      Set.Icc (0 : ℝ) 1 ∩ ⋂ x : Set.Ioi (0 : ℝ), {ρ : ℝ | 0 ≤ deltaRho p q ρ x.1} := by
    ext ρ
    simp [feasibleSet]
  -- More directly: use sequential / filter closure with continuity on [0, 1]
  rw [← closure_subset_iff_isClosed]
  intro ρ hρ
  rw [mem_closure_iff_seq_limit] at hρ
  rcases hρ with ⟨u, hu_mem, hu_tend⟩
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hu_tend fun n => (hu_mem n).1.1
  have hρ1 : ρ ≤ 1 := le_of_tendsto' hu_tend fun n => (hu_mem n).1.2
  refine ⟨⟨hρ0, hρ1⟩, fun x hx => ?_⟩
  have hy : 0 < 1 + ρ * (x - 1) := by
    have : 1 + ρ * (x - 1) = (1 - ρ) + ρ * x := by ring
    rw [this]
    rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
    · linarith
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hρ1) (mul_pos hρ0' hx)
  have hcont : ContinuousAt (fun r : ℝ => deltaRho p q r x) ρ := by
    unfold deltaRho
    refine continuousAt_const.sub ?_
    have hlin : ContinuousAt (fun r : ℝ => 1 + r * (x - 1)) ρ :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact ContinuousAt.comp (g := psiR q) (f := fun r => 1 + r * (x - 1))
      (hasDerivAt_psiR q hy).continuousAt hlin
  exact ge_of_tendsto' (hcont.tendsto.comp hu_tend) fun n => (hu_mem n).2 x hx

theorem rhoStar_mem_feasibleSet {p q : ℝ} (hp1 : p < 1) :
    rhoStar p q ∈ feasibleSet p q := by
  have hne : (feasibleSet p q).Nonempty := ⟨0, zero_mem_feasibleSet hp1⟩
  have hbdd : BddAbove (feasibleSet p q) := ⟨1, fun _ h => h.1.2⟩
  exact (feasibleSet_isClosed p q).csSup_mem hne hbdd

theorem mem_feasibleSet_iff {p q ρ : ℝ} (hqp : q < p) (hp1 : p < 1) :
    ρ ∈ feasibleSet p q ↔ 0 ≤ ρ ∧ ρ ≤ rhoStar p q := by
  constructor
  · intro h
    refine ⟨h.1.1, le_csSup ⟨1, fun _ h' => h'.1.2⟩ h⟩
  · rintro ⟨h0, hle⟩
    exact feasibleSet_downward (lt_trans hqp hp1) (rhoStar_mem_feasibleSet hp1) h0 hle

/-- Quadratic lower bound for `Ψ_r(x)` on `[a, b] ⊆ (0, ∞)` containing `1`. -/
theorem psiR_ge_sq_on_Icc {r a b : ℝ} (hr : r < 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) :
    ∀ x ∈ Set.Icc a b, ((1 - r) * b ^ (r - 2) / 2) * (x - 1) ^ 2 ≤ psiR r x := by
  let c : ℝ := (1 - r) * b ^ (r - 2)
  have hc_le : ∀ y ∈ Set.Icc a b, c ≤ (1 - r) * y ^ (r - 2) := by
    intro y hy
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (sub_pos.mpr hr))
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hy.1) hy.2 (by linarith)
  let g : ℝ → ℝ := fun x => psiR r x - (c / 2) * (x - 1) ^ 2
  have hg1 : g 1 = 0 := by simp [g, psiR_one]
  have hg' : ∀ y ∈ Set.Icc a b, HasDerivAt g ((1 - y ^ (r - 1)) - c * (y - 1)) y := by
    intro y hy
    have h1 := hasDerivAt_psiR r (lt_of_lt_of_le ha hy.1)
    have h2 : HasDerivAt (fun z : ℝ => (c / 2) * (z - 1) ^ 2) (c * (y - 1)) y := by
      have hd := (((hasDerivAt_id y).sub_const 1).fun_pow 2).const_mul (c / 2)
      have hsimp : c / 2 * (2 * (y - 1) ^ (2 - 1) * 1) = c * (y - 1) := by ring
      simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
    exact h1.fun_sub h2
  have hg'' : ∀ y ∈ Set.Icc a b,
      HasDerivAt (fun z : ℝ => (1 - z ^ (r - 1)) - c * (z - 1))
        ((1 - r) * y ^ (r - 2) - c) y := by
    intro y hy
    have h1 := hasDerivAt_psiR_deriv r (lt_of_lt_of_le ha hy.1)
    have h2 : HasDerivAt (fun z : ℝ => c * (z - 1)) c y := by
      simpa using ((hasDerivAt_id y).sub_const 1).const_mul c
    exact h1.fun_sub h2
  have hg'_mono : MonotoneOn (fun z : ℝ => (1 - z ^ (r - 1)) - c * (z - 1)) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro y hy; exact (hg'' y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hg'' y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy' : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      rw [(hg'' y hy').deriv]
      linarith [hc_le y hy']
  intro x hx
  have h1mem : (1 : ℝ) ∈ Set.Icc a b := ⟨ha1, hb1⟩
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hmvt : ∃ ξ ∈ Set.Ioo x 1, deriv g ξ = (g 1 - g x) / (1 - x) := by
      apply exists_deriv_eq_slope g hlt
      · intro y hy; exact (hg' y ⟨le_trans hx.1 hy.1, le_trans hy.2 hb1⟩).continuousAt.continuousWithinAt
      · intro y hy; exact (hg' y ⟨le_trans hx.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hb1⟩).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨ξ, ⟨hxξ, hξ1⟩, hslope⟩
    have hξmem : ξ ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hxξ), le_trans (le_of_lt hξ1) hb1⟩
    rw [(hg' ξ hξmem).deriv, hg1, zero_sub] at hslope
    have hderiv_le : (1 - ξ ^ (r - 1)) - c * (ξ - 1) ≤ 0 := by
      have h := hg'_mono hξmem h1mem (le_of_lt hξ1)
      simpa using h
    have hden : 0 < 1 - x := sub_pos.mpr hlt
    have := mul_nonpos_of_nonpos_of_nonneg hderiv_le (le_of_lt hden)
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
    unfold g at this; linarith
  · simp [psiR_one]
  · have hmvt : ∃ ξ ∈ Set.Ioo 1 x, deriv g ξ = (g x - g 1) / (x - 1) := by
      apply exists_deriv_eq_slope g hgt
      · intro y hy; exact (hg' y ⟨le_trans ha1 hy.1, le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt
      · intro y hy; exact (hg' y ⟨le_trans ha1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hx.2⟩).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨ξ, ⟨h1ξ, hξx⟩, hslope⟩
    have hξmem : ξ ∈ Set.Icc a b := ⟨le_trans ha1 (le_of_lt h1ξ), le_trans (le_of_lt hξx) hx.2⟩
    rw [(hg' ξ hξmem).deriv, hg1, sub_zero] at hslope
    have hderiv_ge : 0 ≤ (1 - ξ ^ (r - 1)) - c * (ξ - 1) := by
      have h := hg'_mono h1mem hξmem (le_of_lt h1ξ)
      simpa using h
    have hden : 0 < x - 1 := sub_pos.mpr hgt
    have := mul_nonneg hderiv_ge (le_of_lt hden)
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
    unfold g at this; linarith

/-- Quadratic upper bound for `Ψ_r(x)` on `[a, b] ⊆ (0, ∞)` containing `1`. -/
theorem psiR_le_sq_on_Icc {r a b : ℝ} (hr : r < 1) (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) :
    ∀ x ∈ Set.Icc a b, psiR r x ≤ ((1 - r) * a ^ (r - 2) / 2) * (x - 1) ^ 2 := by
  let C : ℝ := (1 - r) * a ^ (r - 2)
  have hC_ge : ∀ y ∈ Set.Icc a b, (1 - r) * y ^ (r - 2) ≤ C := by
    intro y hy
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (sub_pos.mpr hr))
    exact Real.rpow_le_rpow_of_nonpos ha hy.1 (by linarith)
  let g : ℝ → ℝ := fun x => (C / 2) * (x - 1) ^ 2 - psiR r x
  have hg1 : g 1 = 0 := by simp [g, psiR_one]
  have hg' : ∀ y ∈ Set.Icc a b, HasDerivAt g (C * (y - 1) - (1 - y ^ (r - 1))) y := by
    intro y hy
    have h1 := hasDerivAt_psiR r (lt_of_lt_of_le ha hy.1)
    have h2 : HasDerivAt (fun z : ℝ => (C / 2) * (z - 1) ^ 2) (C * (y - 1)) y := by
      have hd := (((hasDerivAt_id y).sub_const 1).fun_pow 2).const_mul (C / 2)
      have hsimp : C / 2 * (2 * (y - 1) ^ (2 - 1) * 1) = C * (y - 1) := by ring
      simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
    exact h2.fun_sub h1
  have hg'' : ∀ y ∈ Set.Icc a b,
      HasDerivAt (fun z : ℝ => C * (z - 1) - (1 - z ^ (r - 1)))
        (C - (1 - r) * y ^ (r - 2)) y := by
    intro y hy
    have h1 := hasDerivAt_psiR_deriv r (lt_of_lt_of_le ha hy.1)
    have h2 : HasDerivAt (fun z : ℝ => C * (z - 1)) C y := by
      simpa using ((hasDerivAt_id y).sub_const 1).const_mul C
    exact h2.fun_sub h1
  have hg'_mono : MonotoneOn (fun z : ℝ => C * (z - 1) - (1 - z ^ (r - 1))) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro y hy; exact (hg'' y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hg'' y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy' : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      rw [(hg'' y hy').deriv]
      linarith [hC_ge y hy']
  intro x hx
  have h1mem : (1 : ℝ) ∈ Set.Icc a b := ⟨ha1, hb1⟩
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hmvt : ∃ ξ ∈ Set.Ioo x 1, deriv g ξ = (g 1 - g x) / (1 - x) := by
      apply exists_deriv_eq_slope g hlt
      · intro y hy; exact (hg' y ⟨le_trans hx.1 hy.1, le_trans hy.2 hb1⟩).continuousAt.continuousWithinAt
      · intro y hy; exact (hg' y ⟨le_trans hx.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hb1⟩).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨ξ, ⟨hxξ, hξ1⟩, hslope⟩
    have hξmem : ξ ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hxξ), le_trans (le_of_lt hξ1) hb1⟩
    rw [(hg' ξ hξmem).deriv, hg1, zero_sub] at hslope
    have hderiv_le : C * (ξ - 1) - (1 - ξ ^ (r - 1)) ≤ 0 := by
      have h := hg'_mono hξmem h1mem (le_of_lt hξ1)
      simpa using h
    have hden : 0 < 1 - x := sub_pos.mpr hlt
    have := mul_nonpos_of_nonpos_of_nonneg hderiv_le (le_of_lt hden)
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
    unfold g at this; linarith
  · simp [psiR_one]
  · have hmvt : ∃ ξ ∈ Set.Ioo 1 x, deriv g ξ = (g x - g 1) / (x - 1) := by
      apply exists_deriv_eq_slope g hgt
      · intro y hy; exact (hg' y ⟨le_trans ha1 hy.1, le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt
      · intro y hy; exact (hg' y ⟨le_trans ha1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) hx.2⟩).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨ξ, ⟨h1ξ, hξx⟩, hslope⟩
    have hξmem : ξ ∈ Set.Icc a b := ⟨le_trans ha1 (le_of_lt h1ξ), le_trans (le_of_lt hξx) hx.2⟩
    rw [(hg' ξ hξmem).deriv, hg1, sub_zero] at hslope
    have hderiv_ge : 0 ≤ C * (ξ - 1) - (1 - ξ ^ (r - 1)) := by
      have h := hg'_mono h1mem hξmem (le_of_lt h1ξ)
      simpa using h
    have hden : 0 < x - 1 := sub_pos.mpr hgt
    have := mul_nonneg hderiv_ge (le_of_lt hden)
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
    unfold g at this; linarith

/-- `Ψ_r` is antitone on `(0, 1]`. -/
theorem psiR_antitone_Ioc {r : ℝ} (hr : r < 1) :
    AntitoneOn (psiR r) (Set.Ioc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
  · intro x hx; exact (hasDerivAt_psiR r hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_psiR r hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_psiR r hx.1).deriv]
    have hpow : 1 ≤ x ^ (r - 1) := by
      simpa using Real.rpow_le_rpow_of_nonpos hx.1 (le_of_lt hx.2) (le_of_lt (sub_neg.mpr hr))
    linarith

/-- Linear lower bound for `Ψ_r(x)` for `x ≥ 2`. -/
theorem psiR_linear_lower {r : ℝ} (hr : r < 1) :
    ∃ c > 0, ∀ x : ℝ, 2 ≤ x → c * (x - 1) ≤ psiR r x := by
  have h2pos : 0 < psiR r 2 := psiR_pos hr (by norm_num) (by norm_num)
  have hd2pos : 0 < 1 - (2 : ℝ) ^ (r - 1) := by
    have : (2 : ℝ) ^ (r - 1) < (1 : ℝ) ^ (r - 1) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (sub_neg.mpr hr)
    simpa using sub_pos.mpr this
  let c : ℝ := min (psiR r 2) (1 - (2 : ℝ) ^ (r - 1))
  refine ⟨c, lt_min h2pos hd2pos, fun x hx => ?_⟩
  have hge : psiR r 2 + (1 - (2 : ℝ) ^ (r - 1)) * (x - 2) ≤ psiR r x := by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · linarith
    · have hmvt : ∃ ξ ∈ Set.Ioo 2 x, deriv (psiR r) ξ = (psiR r x - psiR r 2) / (x - 2) := by
        apply exists_deriv_eq_slope (psiR r) hgt
        · intro y hy; exact (hasDerivAt_psiR r (by linarith [hy.1])).continuousAt.continuousWithinAt
        · intro y hy; exact (hasDerivAt_psiR r (by linarith [hy.1])).differentiableAt.differentiableWithinAt
      rcases hmvt with ⟨ξ, ⟨h2ξ, _⟩, hslope⟩
      rw [(hasDerivAt_psiR r (by linarith)).deriv] at hslope
      have hpow : ξ ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (le_of_lt h2ξ) (le_of_lt (sub_neg.mpr hr))
      have hd : 1 - (2 : ℝ) ^ (r - 1) ≤ 1 - ξ ^ (r - 1) := by linarith
      have := mul_le_mul_of_nonneg_right hd (le_of_lt (sub_pos.mpr hgt))
      rw [hslope, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hgt))] at this
      linarith
  have hc1 : c ≤ psiR r 2 := min_le_left _ _
  have hc2 : c ≤ 1 - (2 : ℝ) ^ (r - 1) := min_le_right _ _
  have hx2 : 0 ≤ x - 2 := by linarith
  calc c * (x - 1) = c + c * (x - 2) := by ring
    _ ≤ psiR r 2 + (1 - (2 : ℝ) ^ (r - 1)) * (x - 2) :=
        add_le_add hc1 (mul_le_mul_of_nonneg_right hc2 hx2)
    _ ≤ psiR r x := hge

theorem rhoStar_pos {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    0 < rhoStar p q := by
  have hq1 : q < 1 := lt_trans hqp hp1
  -- Show ∃ C ≥ 1, ∀ x > 0, psiR q (1 + (x - 1)/2) ≤ C * psiR p x.
  have hhalf_p : 0 < psiR p (1 / 2) := psiR_pos hp1 (by norm_num) (by norm_num)
  have hC1 : ∃ C₁ > 0, ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → psiR q (1 + (1 / 2) * (x - 1)) ≤ C₁ * psiR p x := by
    refine ⟨(psiR q (1 / 2) + 1) / psiR p (1 / 2),
      div_pos (by linarith [psiR_nonneg hq1 (by norm_num : (0 : ℝ) < 1 / 2)]) hhalf_p, ?_⟩
    intro x hx hx2
    have harg : 1 / 2 ≤ 1 + (1 / 2) * (x - 1) ∧ 1 + (1 / 2) * (x - 1) ≤ 1 := by constructor <;> linarith
    have hq_le : psiR q (1 + (1 / 2) * (x - 1)) ≤ psiR q (1 / 2) :=
      psiR_antitone_Ioc hq1 ⟨by norm_num, by norm_num⟩ ⟨by linarith, harg.2⟩ harg.1
    have hp_ge : psiR p (1 / 2) ≤ psiR p x :=
      psiR_antitone_Ioc hp1 ⟨hx, by linarith⟩ ⟨by norm_num, by norm_num⟩ hx2
    calc psiR q (1 + (1 / 2) * (x - 1))
        ≤ psiR q (1 / 2) + 1 := by linarith
      _ = ((psiR q (1 / 2) + 1) / psiR p (1 / 2)) * psiR p (1 / 2) := by
          field_simp [ne_of_gt hhalf_p]
      _ ≤ ((psiR q (1 / 2) + 1) / psiR p (1 / 2)) * psiR p x :=
          mul_le_mul_of_nonneg_left hp_ge
            (le_of_lt (div_pos (by linarith [psiR_nonneg hq1 (by norm_num : (0 : ℝ) < 1 / 2)]) hhalf_p))
  have hC2 : ∃ C₂ > 0, ∀ x : ℝ, 2 ≤ x → psiR q (1 + (1 / 2) * (x - 1)) ≤ C₂ * psiR p x := by
    rcases psiR_linear_lower hp1 with ⟨c, hc, hlin⟩
    refine ⟨(1 / 2) / c, div_pos (by norm_num) hc, fun x hx => ?_⟩
    have hy : 1 < 1 + (1 / 2) * (x - 1) := by linarith
    have hF_nonneg : 0 ≤ powerF q (1 + (1 / 2) * (x - 1)) := by
      have h := powerF_strictMono q (by norm_num : (0 : ℝ) < 1) (lt_trans (by norm_num) hy) hy
      rw [powerF_one] at h; exact le_of_lt h
    have hq_le : psiR q (1 + (1 / 2) * (x - 1)) ≤ (1 / 2) * (x - 1) := by
      unfold psiR; linarith
    calc psiR q (1 + (1 / 2) * (x - 1))
        ≤ (1 / 2) * (x - 1) := hq_le
      _ = ((1 / 2) / c) * (c * (x - 1)) := by field_simp [ne_of_gt hc]
      _ ≤ ((1 / 2) / c) * psiR p x := mul_le_mul_of_nonneg_left (hlin x hx) (le_of_lt (div_pos (by norm_num) hc))
  have hC3 : ∃ C₃ > 0, ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2,
      psiR q (1 + (1 / 2) * (x - 1)) ≤ C₃ * psiR p x := by
    let c_p : ℝ := (1 - p) * (2 : ℝ) ^ (p - 2) / 2
    let C_q : ℝ := (1 - q) * (1 / 2 : ℝ) ^ (q - 2) / 2
    have hcp : 0 < c_p := by positivity
    have hCq : 0 < C_q := by positivity
    refine ⟨C_q / c_p, div_pos hCq hcp, fun x hx => ?_⟩
    have hp_ge := psiR_ge_sq_on_Icc hp1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num) x hx
    have harg : 1 + (1 / 2) * (x - 1) ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hq_le := psiR_le_sq_on_Icc hq1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num) _ harg
    have hsq : ((1 + (1 / 2) * (x - 1)) - 1) ^ 2 ≤ (x - 1) ^ 2 := by
      have : ((1 + (1 / 2) * (x - 1)) - 1) ^ 2 = (1 / 4) * (x - 1) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (x - 1)]
    calc psiR q (1 + (1 / 2) * (x - 1))
        ≤ C_q * ((1 + (1 / 2) * (x - 1)) - 1) ^ 2 := hq_le
      _ ≤ C_q * (x - 1) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hCq)
      _ = (C_q / c_p) * (c_p * (x - 1) ^ 2) := by field_simp [ne_of_gt hcp]
      _ ≤ (C_q / c_p) * psiR p x := mul_le_mul_of_nonneg_left hp_ge (le_of_lt (div_pos hCq hcp))
  rcases hC1 with ⟨C₁, hC1p, h1⟩
  rcases hC2 with ⟨C₂, hC2p, h2⟩
  rcases hC3 with ⟨C₃, hC3p, h3⟩
  let C : ℝ := max 1 (max C₁ (max C₂ C₃))
  have hC1_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2_le : C₂ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC3_le : C₃ ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hbound : ∀ x > 0, psiR q (1 + (1 / 2) * (x - 1)) ≤ C * psiR p x := by
    intro x hx
    by_cases hlow : x ≤ 1 / 2
    · exact le_trans (h1 x hx hlow) (mul_le_mul_of_nonneg_right hC1_le (psiR_nonneg hp1 hx))
    · by_cases hhi : 2 ≤ x
      · exact le_trans (h2 x hhi) (mul_le_mul_of_nonneg_right hC2_le (psiR_nonneg hp1 hx))
      · push Not at hlow hhi
        exact le_trans (h3 x ⟨le_of_lt hlow, le_of_lt hhi⟩)
          (mul_le_mul_of_nonneg_right hC3_le (psiR_nonneg hp1 hx))
  let ρ : ℝ := (2 * C)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (by linarith)
  have hρ_le_half : ρ ≤ 1 / 2 := by
    rw [show ρ = 1 / (2 * C) by simp [ρ]]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρ_mem : ρ ∈ feasibleSet p q := by
    refine ⟨⟨le_of_lt hρ_pos, by linarith⟩, fun x hx => ?_⟩
    let t : ℝ := 2 * ρ
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have hlin : 1 + ρ * (x - 1) = (1 - t) * 1 + t * (1 + (1 / 2) * (x - 1)) := by
      simp only [t]; ring
    have hy : 0 < 1 + (1 / 2) * (x - 1) := by linarith
    have hconv := (convexOn_psiR hq1).2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hy
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, psiR_one, mul_zero, zero_add] at hconv
    rw [← hlin] at hconv
    have htC : t * C = 1 := by
      simp only [t, ρ]
      field_simp [ne_of_gt hC_pos]
    unfold deltaRho
    have hle : psiR q (1 + ρ * (x - 1)) ≤ psiR p x := by
      calc psiR q (1 + ρ * (x - 1))
          ≤ t * psiR q (1 + (1 / 2) * (x - 1)) := hconv
        _ ≤ t * (C * psiR p x) := mul_le_mul_of_nonneg_left (hbound x hx) ht0
        _ = (t * C) * psiR p x := by ring
        _ = psiR p x := by rw [htC, one_mul]
    linarith
  exact lt_of_lt_of_le hρ_pos (le_csSup ⟨1, fun _ h => h.1.2⟩ hρ_mem)

theorem rhoStar_le_rhoZero {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    rhoStar p q ≤ rhoZero p q := by
  have hmem := rhoStar_mem_feasibleSet (q := q) hp1
  have hρ0 : 0 ≤ rhoStar p q := hmem.1.1
  have hρ1 : rhoStar p q ≤ 1 := hmem.1.2
  have hd2 : 0 ≤ (1 - p) * (1 : ℝ) ^ (p - 2) - (rhoStar p q) ^ 2 * (1 - q) *
      (1 + rhoStar p q * (1 - 1)) ^ (q - 2) :=
    deriv2_nonneg_of_local_min (f := deltaRho p q (rhoStar p q)) (x₀ := 1) (δ := 1 / 2)
      (by norm_num) (by simp [deltaRho, psiR_one]) (by simp)
      (fun x hx => hmem.2 x (by linarith [hx.1]))
      (fun x hx => hasDerivAt_deltaRho hρ0 hρ1 (by linarith [hx.1]))
      (hasDerivAt_deltaRho_deriv hρ0 hρ1 (by norm_num))
  simp only [sub_self, mul_zero, add_zero, Real.one_rpow, mul_one] at hd2
  have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hqp hp1)
  have hsq : (rhoStar p q) ^ 2 ≤ (1 - p) / (1 - q) :=
    (le_div_iff₀ h1q).mpr (by linarith)
  rw [rhoZero, Real.le_sqrt hρ0 (le_of_lt (div_pos (sub_pos.mpr hp1) h1q))]
  exact hsq

/-- Equation `(eq:resample)`: uniform resampling inequality for all `0 ≤ ρ ≤ ρ_*`. -/
theorem powerMean_resampling_ge {α : Type*} [Fintype α] (π : Law α)
    {p q ρ : ℝ} (hqp : q < p) (hp1 : p < 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ rhoStar p q)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    powerMean π p f ≤ powerMean π q (resamplingOp π ρ f) := by
  have hfeas : ρ ∈ feasibleSet p q := (mem_feasibleSet_iff hqp hp1).mpr ⟨hρ0, hρ⟩
  have hm_pos : 0 < π.expect f := π.expect_pos' hf
  let g : α → ℝ := fun x => (π.expect f)⁻¹ * f x
  have hg_pos : ∀ x, 0 < g x := fun x => mul_pos (inv_pos.mpr hm_pos) (hf x)
  have hg_mean : π.expect g = 1 := by
    rw [π.expect_smul, inv_mul_cancel₀ (ne_of_gt hm_pos)]
  have hRg_eq : ∀ x, resamplingOp π ρ g x = 1 + ρ * (g x - 1) := by
    intro x; simp [resamplingOp, hg_mean]
  have hRg_pos : ∀ x, 0 < resamplingOp π ρ g x :=
    resamplingOp_pos π hρ0 hfeas.1.2 hg_pos
  have havg : π.expect (fun x => powerF p (g x)) ≤ π.expect (fun x => powerF q (resamplingOp π ρ g x)) := by
    have hdiff : 0 ≤ π.expect (fun x => deltaRho p q ρ (g x)) :=
      π.expect_nonneg fun x => hfeas.2 (g x) (hg_pos x)
    have hexpand : π.expect (fun x => deltaRho p q ρ (g x)) =
        π.expect (fun x => powerF q (resamplingOp π ρ g x)) - π.expect (fun x => powerF p (g x)) := by
      have hpt : (fun x => deltaRho p q ρ (g x)) =
          fun x => (1 - ρ) * (g x - 1) + (powerF q (resamplingOp π ρ g x) - powerF p (g x)) := by
        ext x; simp only [deltaRho, psiR, hRg_eq]; ring
      rw [hpt, π.expect_add, π.expect_smul, π.expect_sub, hg_mean, π.expect_const, sub_self,
        mul_zero, zero_add, π.expect_sub]
    linarith
  have hFq_ge : powerF q (powerMean π p g) ≤ powerF q (powerMean π q (resamplingOp π ρ g)) := by
    calc powerF q (powerMean π p g)
        ≤ powerF p (powerMean π p g) := powerF_mono_order (powerMean_pos π p hg_pos) (le_of_lt hqp)
      _ = π.expect (fun x => powerF p (g x)) := powerF_powerMean π p hg_pos
      _ ≤ π.expect (fun x => powerF q (resamplingOp π ρ g x)) := havg
      _ = powerF q (powerMean π q (resamplingOp π ρ g)) := (powerF_powerMean π q hRg_pos).symm
  have hMg : powerMean π p g ≤ powerMean π q (resamplingOp π ρ g) := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hFq_ge
      (powerF_strictMono q (powerMean_pos π q hRg_pos) (powerMean_pos π p hg_pos) hlt)
  have hRscale : resamplingOp π ρ g = fun x => (π.expect f)⁻¹ * resamplingOp π ρ f x := by
    ext x
    simp only [resamplingOp, g, π.expect_smul]
    ring
  rw [hRscale, powerMean_smul π p (inv_pos.mpr hm_pos) hf,
    powerMean_smul π q (inv_pos.mpr hm_pos) (resamplingOp_pos π hρ0 hfeas.1.2 hf)] at hMg
  have := mul_le_mul_of_nonneg_left hMg (le_of_lt hm_pos)
  simpa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_pos)] using this

theorem rhoStar_eq_rhoZero_iff_conjugate {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    rhoStar p q = rhoZero p q ↔ IsConjugate p q := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hqp hp1)
  have hρ0_bounds := rhoZero_pos_lt_one hqp hp1
  constructor
  · intro heq
    have hmem : rhoZero p q ∈ feasibleSet p q := heq ▸ rhoStar_mem_feasibleSet hp1
    have hsq : (rhoZero p q) ^ 2 = (1 - p) / (1 - q) :=
      Real.sq_sqrt (le_of_lt (div_pos h1p h1q))
    have hd2_zero : (1 - p) * (1 : ℝ) ^ (p - 2) - (rhoZero p q) ^ 2 * (1 - q) *
        (1 + rhoZero p q * (1 - 1)) ^ (q - 2) = 0 := by
      simp only [sub_self, mul_zero, add_zero, Real.one_rpow, mul_one, hsq]
      field_simp [ne_of_gt h1q]
      ring
    have hd3 := deriv3_eq_zero_of_local_min (f := deltaRho p q (rhoZero p q)) (x₀ := 1)
      (δ := 1 / 2) (by norm_num)
      (by simp [deltaRho, psiR_one])
      (by simp)
      hd2_zero
      (fun x hx => hmem.2 x (by linarith [hx.1]))
      (fun x hx => hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (by linarith [hx.1]))
      (fun x hx => hasDerivAt_deltaRho_deriv (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (by linarith [hx.1]))
      (hasDerivAt_deltaRho_deriv2 (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (by norm_num))
    simp only [sub_self, mul_zero, add_zero, Real.one_rpow, mul_one] at hd3
    have hcube : (rhoZero p q) ^ 3 * (1 - q) = (1 - p) * rhoZero p q := by
      calc (rhoZero p q) ^ 3 * (1 - q) = (rhoZero p q) ^ 2 * (1 - q) * rhoZero p q := by ring
        _ = (1 - p) / (1 - q) * (1 - q) * rhoZero p q := by rw [hsq]
        _ = (1 - p) * rhoZero p q := by field_simp [ne_of_gt h1q]
    have hfac : (p - 2) - rhoZero p q * (q - 2) = 0 := by
      have h0 : (1 - p) * ((p - 2) - rhoZero p q * (q - 2)) = 0 := by
        calc (1 - p) * ((p - 2) - rhoZero p q * (q - 2))
            = (1 - p) * (p - 2) - ((1 - p) * rhoZero p q) * (q - 2) := by ring
          _ = (1 - p) * (p - 2) - (rhoZero p q) ^ 3 * (1 - q) * (q - 2) := by rw [← hcube]
          _ = 0 := hd3
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt h1p)
    -- Let a = √(1 - p), b = √(1 - q), so ρ₀ = a / b, p - 2 = -(1 + a^2), q - 2 = -(1 + b^2).
    let a : ℝ := Real.sqrt (1 - p)
    let b : ℝ := Real.sqrt (1 - q)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr h1p
    have hb_pos : 0 < b := Real.sqrt_pos.mpr h1q
    have ha2 : a ^ 2 = 1 - p := Real.sq_sqrt (le_of_lt h1p)
    have hb2 : b ^ 2 = 1 - q := Real.sq_sqrt (le_of_lt h1q)
    have hρ0_ab : rhoZero p q = a / b := by
      rw [rhoZero, Real.sqrt_div (le_of_lt h1p)]
    have hprod : (b - a) * (1 - a * b) = 0 := by
      have hmul : b * ((p - 2) - (a / b) * (q - 2)) = 0 := by
        rw [← hρ0_ab, hfac, mul_zero]
      have hrew : b * ((p - 2) - (a / b) * (q - 2)) = (a - b) * (1 - a * b) := by
        have hp2 : p - 2 = -(1 + a ^ 2) := by linarith
        have hq2 : q - 2 = -(1 + b ^ 2) := by linarith
        rw [hp2, hq2]
        field_simp [ne_of_gt hb_pos]
        ring
      rw [hrew] at hmul
      linarith
    have hab_lt : a < b := Real.sqrt_lt_sqrt (le_of_lt h1p) (by linarith)
    have hab1 : a * b = 1 := by
      have h1 : 1 - a * b = 0 := (mul_eq_zero.mp hprod).resolve_left (by linarith)
      linarith
    unfold IsConjugate
    calc (1 - p) * (1 - q) = a ^ 2 * b ^ 2 := by rw [ha2, hb2]
      _ = (a * b) ^ 2 := by ring
      _ = 1 := by rw [hab1]; norm_num
  · intro hconj
    refine le_antisymm (rhoStar_le_rhoZero hqp hp1) ?_
    have hρ0_eq : rhoZero p q = 1 - p := by
      have hdiv : (1 - p) / (1 - q) = (1 - p) ^ 2 := by
        have hq' : 1 - q = (1 - p)⁻¹ := eq_inv_of_mul_eq_one_right hconj
        rw [hq', div_inv_eq_mul, sq]
      rw [rhoZero, hdiv, Real.sqrt_sq (le_of_lt h1p)]
    have hρ0_ratio : rhoZero p q = (2 - p) / (2 - q) := by
      rw [hρ0_eq]
      have h2q : 2 - q ≠ 0 := by linarith
      field_simp [h2q]
      unfold IsConjugate at hconj
      nlinarith
    have hρ0_mem : rhoZero p q ∈ feasibleSet p q := by
      refine ⟨⟨le_of_lt hρ0_bounds.1, le_of_lt hρ0_bounds.2⟩, ?_⟩
      -- Show Δ_{ρ₀}''(x) ≥ 0 on (0, ∞), hence Δ_{ρ₀} ≥ 0!
      have hd2_nonneg : ∀ x > 0,
          0 ≤ (1 - p) * x ^ (p - 2) - (rhoZero p q) ^ 2 * (1 - q) *
            (1 + rhoZero p q * (x - 1)) ^ (q - 2) := by
        intro x hx
        have hsq : (rhoZero p q) ^ 2 * (1 - q) = 1 - p := by
          rw [rhoZero, Real.sq_sqrt (le_of_lt (div_pos h1p h1q))]
          field_simp [ne_of_gt h1q]
        rw [hsq]
        have hy : 0 < 1 + rhoZero p q * (x - 1) := by
          have : 1 + rhoZero p q * (x - 1) = (1 - rhoZero p q) + rhoZero p q * x := by ring
          rw [this]
          exact add_pos (sub_pos.mpr hρ0_bounds.2) (mul_pos hρ0_bounds.1 hx)
        -- By Young's inequality: x^(ρ₀) ≤ (1 - ρ₀) * 1 + ρ₀ * x = 1 + ρ₀(x - 1).
        have hyoung : x ^ (rhoZero p q) ≤ 1 + rhoZero p q * (x - 1) := by
          have h := Real.geom_mean_le_arith_mean2_weighted (le_of_lt (sub_pos.mpr hρ0_bounds.2))
            (le_of_lt hρ0_bounds.1) (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hx) (by ring)
          simp only [Real.one_rpow, one_mul, mul_one] at h
          linarith
        have hq2 : q - 2 < 0 := by linarith
        have hpow_le : (1 + rhoZero p q * (x - 1)) ^ (q - 2) ≤ (x ^ (rhoZero p q)) ^ (q - 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx _) hyoung (le_of_lt hq2)
        have hexp : (x ^ (rhoZero p q)) ^ (q - 2) = x ^ (p - 2) := by
          rw [← Real.rpow_mul (le_of_lt hx)]
          congr 1
          rw [hρ0_ratio]
          have h2q : 2 - q ≠ 0 := by linarith
          field_simp [h2q]
          ring
        rw [hexp] at hpow_le
        nlinarith
      have hconv : ConvexOn ℝ (Set.Ioi 0) (deltaRho p q (rhoZero p q)) := by
        apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
        · intro x hx
          exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hx).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ioi] at hx
          exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hx).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioi] at hx
          have hev : deriv (deltaRho p q (rhoZero p q)) =ᶠ[nhds x]
              fun y => (1 - y ^ (p - 1)) - rhoZero p q * (1 - (1 + rhoZero p q * (y - 1)) ^ (q - 1)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
            exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hy).deriv
          exact ((hasDerivAt_deltaRho_deriv (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioi] at hx
          have hev : deriv (deltaRho p q (rhoZero p q)) =ᶠ[nhds x]
              fun y => (1 - y ^ (p - 1)) - rhoZero p q * (1 - (1 + rhoZero p q * (y - 1)) ^ (q - 1)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
            exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hy).deriv
          change 0 ≤ deriv (deriv (deltaRho p q (rhoZero p q))) x
          rw [hev.deriv_eq, (hasDerivAt_deltaRho_deriv (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hx).deriv]
          exact hd2_nonneg x hx
      -- Now Δ(1) = Δ'(1) = 0 and convexity give Δ(x) ≥ 0 for all x > 0.
      have hderiv_mono : MonotoneOn (deriv (deltaRho p q (rhoZero p q))) (Set.Ioi 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        · intro x hx
          have hev : deriv (deltaRho p q (rhoZero p q)) =ᶠ[nhds x]
              fun y => (1 - y ^ (p - 1)) - rhoZero p q * (1 - (1 + rhoZero p q * (y - 1)) ^ (q - 1)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
            exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hy).deriv
          exact ((hasDerivAt_deltaRho_deriv (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hx).congr_of_eventuallyEq hev).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ioi] at hx
          have hev : deriv (deltaRho p q (rhoZero p q)) =ᶠ[nhds x]
              fun y => (1 - y ^ (p - 1)) - rhoZero p q * (1 - (1 + rhoZero p q * (y - 1)) ^ (q - 1)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
            exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hy).deriv
          exact ((hasDerivAt_deltaRho_deriv (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioi] at hx
          have hev : deriv (deltaRho p q (rhoZero p q)) =ᶠ[nhds x]
              fun y => (1 - y ^ (p - 1)) - rhoZero p q * (1 - (1 + rhoZero p q * (y - 1)) ^ (q - 1)) := by
            filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
            exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hy).deriv
          rw [hev.deriv_eq, (hasDerivAt_deltaRho_deriv (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) hx).deriv]
          exact hd2_nonneg x hx
      have _ := hconv
      have hd1 : deriv (deltaRho p q (rhoZero p q)) 1 = 0 := by
        rw [(hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (by norm_num)).deriv]
        simp
      intro x hx
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · have hmvt : ∃ ξ ∈ Set.Ioo x 1, deriv (deltaRho p q (rhoZero p q)) ξ =
            (deltaRho p q (rhoZero p q) 1 - deltaRho p q (rhoZero p q) x) / (1 - x) := by
          apply exists_deriv_eq_slope _ hlt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (lt_trans hx hy.1)).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨hxξ, hξ1⟩, hslope⟩
        have hle := hderiv_mono (lt_trans hx hxξ) (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (le_of_lt hξ1)
        rw [hd1] at hle
        have hden : 0 < 1 - x := sub_pos.mpr hlt
        have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        simp only [deltaRho, psiR_one, sub_self, mul_zero, add_zero, zero_sub] at this
        unfold deltaRho; linarith
      · simp [deltaRho, psiR_one]
      · have hmvt : ∃ ξ ∈ Set.Ioo 1 x, deriv (deltaRho p q (rhoZero p q)) ξ =
            (deltaRho p q (rhoZero p q) x - deltaRho p q (rhoZero p q) 1) / (x - 1) := by
          apply exists_deriv_eq_slope _ hgt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (by linarith [hy.1])).continuousAt.continuousWithinAt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ0_bounds.1) (le_of_lt hρ0_bounds.2) (by linarith [hy.1])).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨h1ξ, _⟩, hslope⟩
        have hge := hderiv_mono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (lt_trans (by norm_num : (0 : ℝ) < 1) h1ξ) (le_of_lt h1ξ)
        rw [hd1] at hge
        have hden : 0 < x - 1 := sub_pos.mpr hgt
        have := mul_nonneg hge (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        simp only [deltaRho, psiR_one, sub_self, mul_zero, add_zero, sub_zero] at this
        exact this
    exact le_csSup ⟨1, fun _ h => h.1.2⟩ hρ0_mem

/-- Helper: a strictly convex function on `(0, ∞)` has at most two zeros. -/
private lemma at_most_two_zeros_of_strictConvex {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ (Set.Ioi 0) g)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) : False := by
  let t : ℝ := (b - a) / (c - a)
  have hca : 0 < c - a := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hca
  have ht1 : t < 1 := (div_lt_one hca).mpr (by linarith)
  have hcomb : (1 - t) * a + t * c = b := by
    simp only [t]; field_simp [ne_of_gt hca]; ring
  have hlt := hg.2 ha (lt_trans ha (lt_trans hab hbc)) (ne_of_lt (lt_trans hab hbc))
    (sub_pos.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb, ga, gc, gb, mul_zero, add_zero] at hlt
  exact lt_irrefl 0 hlt

/-- For `ρ ∈ (0, 1)`, `Δ_ρ''` has at most two zeros on `(0, ∞)`. -/
private lemma deltaRho_deriv2_at_most_two_zeros {p q ρ : ℝ}
    (hqp : q < p) (hp1 : p < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hza : (1 - p) * a ^ (p - 2) - ρ ^ 2 * (1 - q) * (1 + ρ * (a - 1)) ^ (q - 2) = 0)
    (hzb : (1 - p) * b ^ (p - 2) - ρ ^ 2 * (1 - q) * (1 + ρ * (b - 1)) ^ (q - 2) = 0)
    (hzc : (1 - p) * c ^ (p - 2) - ρ ^ 2 * (1 - q) * (1 + ρ * (c - 1)) ^ (q - 2) = 0) :
    False := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hqp hp1)
  have h2q : 0 < 2 - q := by linarith
  have h2p : 0 < 2 - p := by linarith
  let α : ℝ := (2 - p) / (2 - q)
  have hα0 : 0 < α := div_pos h2p h2q
  have hα1 : α < 1 := (div_lt_one h2q).mpr (by linarith)
  let K : ℝ := (ρ ^ 2 * (1 - q) / (1 - p)) ^ (2 - q)⁻¹
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos (mul_pos (sq_pos_of_pos hρ0) h1q) h1p) _
  let g : ℝ → ℝ := fun x => 1 - ρ + ρ * x - K * x ^ α
  have hzero : ∀ x > 0,
      (1 - p) * x ^ (p - 2) - ρ ^ 2 * (1 - q) * (1 + ρ * (x - 1)) ^ (q - 2) = 0 → g x = 0 := by
    intro x hx hz
    have hy : 0 < 1 + ρ * (x - 1) := by
      have : 1 + ρ * (x - 1) = (1 - ρ) + ρ * x := by ring
      rw [this]; exact add_pos (sub_pos.mpr hρ1) (mul_pos hρ0 hx)
    have heq1 : (1 + ρ * (x - 1)) ^ (2 - q) = (ρ ^ 2 * (1 - q) / (1 - p)) * x ^ (2 - p) := by
      have h1 : (1 - p) * x ^ (p - 2) = ρ ^ 2 * (1 - q) * (1 + ρ * (x - 1)) ^ (q - 2) := by linarith
      have hxp : x ^ (p - 2) = (x ^ (2 - p))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hx)]; congr 1; ring
      have hyq : (1 + ρ * (x - 1)) ^ (q - 2) = ((1 + ρ * (x - 1)) ^ (2 - q))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hy)]; congr 1; ring
      rw [hxp, hyq] at h1
      have hxp_ne : x ^ (2 - p) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
      have hyq_ne : (1 + ρ * (x - 1)) ^ (2 - q) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy _)
      field_simp [ne_of_gt h1p, hxp_ne, hyq_ne] at h1 ⊢
      linarith
    have heq2 : 1 + ρ * (x - 1) = K * x ^ α := by
      have := congrArg (fun z : ℝ => z ^ (2 - q)⁻¹) heq1
      rw [← Real.rpow_mul (le_of_lt hy), mul_inv_cancel₀ (ne_of_gt h2q), Real.rpow_one] at this
      rw [this, Real.mul_rpow (le_of_lt (div_pos (mul_pos (sq_pos_of_pos hρ0) h1q) h1p))
        (le_of_lt (Real.rpow_pos_of_pos hx _)), ← Real.rpow_mul (le_of_lt hx)]
      simp only [K, α, div_eq_mul_inv]
    unfold g
    linarith
  have hg_conv : StrictConvexOn ℝ (Set.Ioi 0) g := by
    apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    · intro x hx
      have h1 : ContinuousAt (fun y : ℝ => 1 - ρ + ρ * y) x :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have h2 : ContinuousAt (fun y : ℝ => K * y ^ α) x :=
        continuousAt_const.mul (Real.continuousAt_rpow_const x α (Or.inl (ne_of_gt hx)))
      exact (h1.sub h2).continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hd1 : ∀ y > 0, HasDerivAt g (ρ - K * α * y ^ (α - 1)) y := by
        intro y hy
        have hlin : HasDerivAt (fun z : ℝ => 1 - ρ + ρ * z) ρ y := by
          simpa using (hasDerivAt_const y (1 - ρ)).fun_add ((hasDerivAt_id y).const_mul ρ)
        have hpow : HasDerivAt (fun z : ℝ => K * z ^ α) (K * (α * y ^ (α - 1))) y :=
          (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).const_mul K
        have hsub := hlin.fun_sub hpow
        have hsimp : ρ - K * (α * y ^ (α - 1)) = ρ - K * α * y ^ (α - 1) := by ring
        rwa [hsimp] at hsub
      have hev : deriv g =ᶠ[nhds x] fun y => ρ - K * α * y ^ (α - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact (hd1 y hy).deriv
      have hd2 : HasDerivAt (fun y : ℝ => ρ - K * α * y ^ (α - 1))
          (K * α * (1 - α) * x ^ (α - 2)) x := by
        have hp := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (ne_of_gt hx))).const_mul (K * α)
        have hsub := (hasDerivAt_const x ρ).fun_sub hp
        have hsimp : 0 - K * α * ((α - 1) * x ^ (α - 1 - 1)) = K * α * (1 - α) * x ^ (α - 2) := by
          have : α - 1 - 1 = α - 2 := by ring
          rw [this]; ring
        rwa [hsimp] at hsub
      change 0 < deriv (deriv g) x
      rw [hev.deriv_eq, hd2.deriv]
      exact mul_pos (mul_pos (mul_pos hK hα0) (sub_pos.mpr hα1)) (Real.rpow_pos_of_pos hx _)
  exact at_most_two_zeros_of_strictConvex hg_conv ha hab hbc
    (hzero a ha hza) (hzero b (lt_trans ha hab) hzb) (hzero c (lt_trans ha (lt_trans hab hbc)) hzc)

/-- Lemma 3 (nonconjugate contact point): when `(1 - p)(1 - q) ≠ 1`, there is a unique
`x_* ∈ (0, ∞) \ {1}` with `Δ_{ρ_*}(x_*) = 0`, and `Δ_{ρ_*}''(x_*) > 0`. -/
theorem exists_unique_contact {p q : ℝ} (hqp : q < p) (hp1 : p < 1) (hnc : ¬ IsConjugate p q) :
    ∃ xstar : ℝ, (0 < xstar ∧ xstar ≠ 1 ∧ deltaRho p q (rhoStar p q) xstar = 0 ∧
      0 < (1 - p) * xstar ^ (p - 2) -
        (rhoStar p q) ^ 2 * (1 - q) * (1 + rhoStar p q * (xstar - 1)) ^ (q - 2)) ∧
      ∀ y : ℝ, 0 < y ∧ y ≠ 1 ∧ deltaRho p q (rhoStar p q) y = 0 → y = xstar := by
  have hq1 : q < 1 := lt_trans hqp hp1
  have hρ_pos : 0 < rhoStar p q := rhoStar_pos hqp hp1
  have hρ0_bounds := rhoZero_pos_lt_one hqp hp1
  have hρ_lt_ρ0 : rhoStar p q < rhoZero p q :=
    lt_of_le_of_ne (rhoStar_le_rhoZero hqp hp1) (fun h => hnc ((rhoStar_eq_rhoZero_iff_conjugate hqp hp1).mp h))
  have hρ_lt1 : rhoStar p q < 1 := lt_trans hρ_lt_ρ0 hρ0_bounds.2
  have hfeas := rhoStar_mem_feasibleSet (q := q) hp1
  -- Pick ρ₁ strictly between ρ_* and ρ₀.
  let ρ₁ : ℝ := (rhoStar p q + rhoZero p q) / 2
  have hρ1_gt : rhoStar p q < ρ₁ := by simp only [ρ₁]; linarith
  have hρ1_lt_ρ0 : ρ₁ < rhoZero p q := by simp only [ρ₁]; linarith
  have hρ1_lt1 : ρ₁ < 1 := lt_trans hρ1_lt_ρ0 hρ0_bounds.2
  have hρ1_pos : 0 < ρ₁ := lt_trans hρ_pos hρ1_gt
  -- Step 1: Exclude a neighborhood of 1 for all ρ ∈ [ρ_*, ρ₁].
  have hnear1 : ∃ η > 0, η < 1 / 2 ∧
      ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, ∀ x ∈ Set.Icc (1 - η) (1 + η), 0 ≤ deltaRho p q ρ x := by
    have hgap : 0 < (1 - p) - ρ₁ ^ 2 * (1 - q) := by
      have hsq : ρ₁ ^ 2 < (1 - p) / (1 - q) := by
        have h1 : ρ₁ ^ 2 < (rhoZero p q) ^ 2 := by nlinarith
        rwa [rhoZero, Real.sq_sqrt (le_of_lt (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)))] at h1
      have := (lt_div_iff₀ (sub_pos.mpr hq1)).mp hsq
      linarith
    have hcont : ContinuousAt (fun x : ℝ => (1 - p) * x ^ (p - 2) -
        ρ₁ ^ 2 * (1 - q) * (1 + ρ₁ * (x - 1)) ^ (q - 2)) 1 := by
      have h1 : ContinuousAt (fun x : ℝ => (1 - p) * x ^ (p - 2)) 1 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl (by norm_num)))
      have hlin : ContinuousAt (fun x : ℝ => 1 + ρ₁ * (x - 1)) 1 :=
        continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
      have h2 : ContinuousAt (fun x : ℝ => (1 + ρ₁ * (x - 1)) ^ (q - 2)) 1 :=
        ContinuousAt.comp (g := fun y : ℝ => y ^ (q - 2)) (f := fun x : ℝ => 1 + ρ₁ * (x - 1))
          (Real.continuousAt_rpow_const (1 + ρ₁ * (1 - 1)) (q - 2) (Or.inl (by norm_num))) hlin
      exact h1.sub (continuousAt_const.mul h2)
    have hval1 : (1 - p) * (1 : ℝ) ^ (p - 2) - ρ₁ ^ 2 * (1 - q) * (1 + ρ₁ * (1 - 1)) ^ (q - 2) > 0 := by
      simpa using hgap
    have hev := (Metric.continuousAt_iff.mp hcont) ((1 - p - ρ₁ ^ 2 * (1 - q)) / 2) (by linarith)
    rcases hev with ⟨δ, hδ, hball⟩
    let η : ℝ := min (δ / 2) (1 / 4)
    refine ⟨η, lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    intro ρ hρ x hx
    -- Suffices to show deltaRho p q ρ₁ x ≥ 0 (since ρ ≤ ρ₁ implies Δ_ρ ≥ Δ_{ρ₁} by convexity of Ψ_q).
    have hge_ρ1 : deltaRho p q ρ₁ x ≤ deltaRho p q ρ x := by
      let t : ℝ := ρ / ρ₁
      have ht0 : 0 ≤ t := div_nonneg (le_trans (le_of_lt hρ_pos) hρ.1) (le_of_lt hρ1_pos)
      have ht1 : t ≤ 1 := (div_le_one hρ1_pos).mpr hρ.2
      have hlin : 1 + ρ * (x - 1) = (1 - t) * 1 + t * (1 + ρ₁ * (x - 1)) := by
        have : t * ρ₁ = ρ := div_mul_cancel₀ ρ (ne_of_gt hρ1_pos)
        calc 1 + ρ * (x - 1) = 1 + (t * ρ₁) * (x - 1) := by rw [this]
          _ = (1 - t) * 1 + t * (1 + ρ₁ * (x - 1)) := by ring
      have hxpos : 0 < x := by linarith [hx.1, min_le_right (δ / 2) (1 / 4 : ℝ)]
      have hy : 0 < 1 + ρ₁ * (x - 1) := by
        have : 1 + ρ₁ * (x - 1) = (1 - ρ₁) + ρ₁ * x := by ring
        rw [this]; exact add_pos (sub_pos.mpr hρ1_lt1) (mul_pos hρ1_pos hxpos)
      have hconv := (convexOn_psiR hq1).2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hy
        (sub_nonneg.mpr ht1) ht0 (by ring)
      simp only [smul_eq_mul, psiR_one, mul_zero, zero_add] at hconv
      rw [← hlin] at hconv
      have := le_trans hconv (mul_le_of_le_one_left (psiR_nonneg hq1 hy) ht1)
      unfold deltaRho; linarith
    -- Show deltaRho p q ρ₁ x ≥ 0 using Δ_{ρ₁}'' > 0 on [1 - η, 1 + η].
    have hd2_pos : ∀ y ∈ Set.Icc (1 - η) (1 + η),
        0 ≤ (1 - p) * y ^ (p - 2) - ρ₁ ^ 2 * (1 - q) * (1 + ρ₁ * (y - 1)) ^ (q - 2) := by
      intro y hy
      have hdist : dist y 1 < δ := by
        rw [Real.dist_eq, abs_lt]
        have hη_le : η ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hy.1, hy.2]
      have hspec := hball hdist
      rw [Real.dist_eq, abs_lt] at hspec
      simp only [sub_self, mul_zero, add_zero, Real.one_rpow, mul_one] at hspec
      linarith [hspec.1]
    have hd_mono : MonotoneOn (deriv (deltaRho p q ρ₁)) (Set.Icc (1 - η) (1 + η)) := by
      have hsub : ∀ y ∈ Set.Icc (1 - η) (1 + η), 0 < y := fun y hy => by
        linarith [hy.1, min_le_right (δ / 2) (1 / 4 : ℝ)]
      apply monotoneOn_of_deriv_nonneg (convex_Icc (1 - η) (1 + η))
      · intro y hy
        have hev : deriv (deltaRho p q ρ₁) =ᶠ[nhds y]
            fun z => (1 - z ^ (p - 1)) - ρ₁ * (1 - (1 + ρ₁ * (z - 1)) ^ (q - 1)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (hsub y hy)] with z hz
          exact (hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) hz).deriv
        exact ((hasDerivAt_deltaRho_deriv (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (hsub y hy)).congr_of_eventuallyEq hev).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy' : y ∈ Set.Icc (1 - η) (1 + η) := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have hev : deriv (deltaRho p q ρ₁) =ᶠ[nhds y]
            fun z => (1 - z ^ (p - 1)) - ρ₁ * (1 - (1 + ρ₁ * (z - 1)) ^ (q - 1)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (hsub y hy')] with z hz
          exact (hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) hz).deriv
        exact ((hasDerivAt_deltaRho_deriv (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (hsub y hy')).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy' : y ∈ Set.Icc (1 - η) (1 + η) := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        have hev : deriv (deltaRho p q ρ₁) =ᶠ[nhds y]
            fun z => (1 - z ^ (p - 1)) - ρ₁ * (1 - (1 + ρ₁ * (z - 1)) ^ (q - 1)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (hsub y hy')] with z hz
          exact (hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) hz).deriv
        rw [hev.deriv_eq, (hasDerivAt_deltaRho_deriv (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (hsub y hy')).deriv]
        exact hd2_pos y hy'
    have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
    have h1mem : (1 : ℝ) ∈ Set.Icc (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
    have hd1 : deriv (deltaRho p q ρ₁) 1 = 0 := by
      rw [(hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (by norm_num)).deriv]; simp
    have hΔ1_nonneg : 0 ≤ deltaRho p q ρ₁ x := by
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · have hmvt : ∃ ξ ∈ Set.Ioo x 1, deriv (deltaRho p q ρ₁) ξ =
            (deltaRho p q ρ₁ 1 - deltaRho p q ρ₁ x) / (1 - x) := by
          apply exists_deriv_eq_slope _ hlt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (by linarith [hx.1, hy.1, min_le_right (δ / 2) (1 / 4 : ℝ)])).continuousAt.continuousWithinAt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (by linarith [hx.1, hy.1, min_le_right (δ / 2) (1 / 4 : ℝ)])).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨hxξ, hξ1⟩, hslope⟩
        have hξmem : ξ ∈ Set.Icc (1 - η) (1 + η) := ⟨by linarith [hx.1], by linarith⟩
        have hle := hd_mono hξmem h1mem (le_of_lt hξ1)
        rw [hd1] at hle
        have hden : 0 < 1 - x := sub_pos.mpr hlt
        have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        simp only [deltaRho, psiR_one, sub_self, mul_zero, add_zero, zero_sub] at this
        unfold deltaRho; linarith
      · simp [deltaRho, psiR_one]
      · have hmvt : ∃ ξ ∈ Set.Ioo 1 x, deriv (deltaRho p q ρ₁) ξ =
            (deltaRho p q ρ₁ x - deltaRho p q ρ₁ 1) / (x - 1) := by
          apply exists_deriv_eq_slope _ hgt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (by linarith [hy.1])).continuousAt.continuousWithinAt
          · intro y hy; exact (hasDerivAt_deltaRho (le_of_lt hρ1_pos) (le_of_lt hρ1_lt1) (by linarith [hy.1])).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨h1ξ, hξx⟩, hslope⟩
        have hξmem : ξ ∈ Set.Icc (1 - η) (1 + η) := ⟨by linarith, by linarith [hx.2]⟩
        have hge := hd_mono h1mem hξmem (le_of_lt h1ξ)
        rw [hd1] at hge
        have hden : 0 < x - 1 := sub_pos.mpr hgt
        have := mul_nonneg hge (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        simp only [deltaRho, psiR_one, sub_self, mul_zero, add_zero, sub_zero] at this
        exact this
    linarith
  -- Step 2: Exclude large x for all ρ ∈ [ρ_*, ρ₁].
  have hlarge : ∃ M > 2, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, ∀ x ≥ M, 0 ≤ deltaRho p q ρ x := by
    -- For x ≥ 2, Ψ_q(1 + ρ(x-1)) ≤ ρ(x-1) ≤ ρ₁(x-1) while Ψ_p(x) = x - 1 - F_p(x) ≥ (1 - ε)(x - 1) for large x!
    let ε : ℝ := (1 - ρ₁) / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    -- Choose M > 2 so that F_p(x) ≤ ε * (x - 1) for all x ≥ M!
    have hM_ex : ∃ M > 2, ∀ x ≥ M, powerF p x ≤ ε * (x - 1) := by
      -- Since p < 1, choose x₀ > 2 so that x₀^(p - 1) ≤ ε / 2; then for x ≥ x₀, F_p(x) ≤ F_p(x₀) + (ε/2)(x - x₀).
      let x₀ : ℝ := max 2 ((ε / 2) ^ (p - 1)⁻¹ + 1)
      have hx0_gt2 : 2 ≤ x₀ := le_max_left _ _
      have hx0_pos : 0 < x₀ := by linarith
      have hx0_pow : x₀ ^ (p - 1) ≤ ε / 2 := by
        have h1 : (ε / 2) ^ (p - 1)⁻¹ < x₀ := by
          have := le_max_right 2 ((ε / 2) ^ (p - 1)⁻¹ + 1)
          linarith
        have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _) (le_of_lt h1)
          (le_of_lt (sub_neg.mpr hp1))
        rwa [← Real.rpow_mul (by linarith), inv_mul_cancel₀ (ne_of_lt (sub_neg.mpr hp1)),
          Real.rpow_one] at hpow
      let M : ℝ := max (x₀ + 1) (2 * (|powerF p x₀| + 1) / ε + x₀ + 2)
      refine ⟨M, by linarith [le_max_left (x₀ + 1) (2 * (|powerF p x₀| + 1) / ε + x₀ + 2)], fun x hx => ?_⟩
      have hx_ge_x0 : x₀ < x := by
        have := le_max_left (x₀ + 1) (2 * (|powerF p x₀| + 1) / ε + x₀ + 2)
        linarith
      have hmvt : ∃ ξ ∈ Set.Ioo x₀ x, deriv (powerF p) ξ = (powerF p x - powerF p x₀) / (x - x₀) := by
        apply exists_deriv_eq_slope (powerF p) hx_ge_x0
        · intro y hy; exact (hasDerivAt_powerF p (lt_of_lt_of_le hx0_pos hy.1)).continuousAt.continuousWithinAt
        · intro y hy; exact (hasDerivAt_powerF p (lt_trans hx0_pos hy.1)).differentiableAt.differentiableWithinAt
      rcases hmvt with ⟨ξ, ⟨hξl, _⟩, hslope⟩
      rw [(hasDerivAt_powerF p (lt_trans hx0_pos hξl)).deriv] at hslope
      have hξpow : ξ ^ (p - 1) ≤ ε / 2 :=
        le_trans (Real.rpow_le_rpow_of_nonpos hx0_pos (le_of_lt hξl) (le_of_lt (sub_neg.mpr hp1))) hx0_pow
      have hFx_le : powerF p x ≤ powerF p x₀ + (ε / 2) * (x - x₀) := by
        have := mul_le_mul_of_nonneg_right hξpow (le_of_lt (sub_pos.mpr hx_ge_x0))
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hx_ge_x0))] at this
        linarith
      have hM2 : 2 * (|powerF p x₀| + 1) / ε + x₀ + 2 ≤ x :=
        le_trans (le_max_right _ _) hx
      have h1 : powerF p x₀ ≤ (ε / 2) * (x - 1) := by
        have hpos : |powerF p x₀| + 1 ≤ (ε / 2) * (x - 1) := by
          have hmul : (ε / 2) * (2 * (|powerF p x₀| + 1) / ε) = |powerF p x₀| + 1 := by
            field_simp [ne_of_gt hε]
          have hx1 : 2 * (|powerF p x₀| + 1) / ε ≤ x - 1 := by linarith
          calc |powerF p x₀| + 1 = (ε / 2) * (2 * (|powerF p x₀| + 1) / ε) := hmul.symm
            _ ≤ (ε / 2) * (x - 1) := mul_le_mul_of_nonneg_left hx1 (by linarith)
        linarith [le_abs_self (powerF p x₀)]
      have h2 : (ε / 2) * (x - x₀) ≤ (ε / 2) * (x - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    rcases hM_ex with ⟨M, hM2, hFbound⟩
    refine ⟨M, hM2, fun ρ hρ x hx => ?_⟩
    have hx1 : 1 < x := by linarith
    have hy : 1 < 1 + ρ * (x - 1) := by
      have : 0 < ρ := lt_of_lt_of_le hρ_pos hρ.1
      nlinarith
    have hFq_nonneg : 0 ≤ powerF q (1 + ρ * (x - 1)) := by
      have h := powerF_strictMono q (by norm_num : (0 : ℝ) < 1) (lt_trans (by norm_num) hy) hy
      rw [powerF_one] at h; exact le_of_lt h
    have hq_le : psiR q (1 + ρ * (x - 1)) ≤ ρ₁ * (x - 1) := by
      unfold psiR
      have : ρ * (x - 1) ≤ ρ₁ * (x - 1) := mul_le_mul_of_nonneg_right hρ.2 (by linarith)
      linarith
    have hp_ge : (1 - ε) * (x - 1) ≤ psiR p x := by
      unfold psiR
      linarith [hFbound x hx]
    unfold deltaRho
    have : ρ₁ ≤ 1 - ε := by simp only [ε]; linarith
    nlinarith
  -- Step 3: Exclude a neighborhood of 0 for all ρ ∈ [ρ_*, ρ₂] for some ρ₂ ∈ (ρ_*, ρ₁].
  have hnear0 : ∃ ρ₂ ∈ Set.Ioo (rhoStar p q) ρ₁, ∃ δ > 0, δ < 1 / 2 ∧
      ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₂, ∀ x ∈ Set.Ioo 0 δ, 0 ≤ deltaRho p q ρ x := by
    -- For all ρ ∈ [ρ_*, ρ₁] and x ∈ (0, 1), 1 + ρ(x-1) ≥ 1 - ρ₁ > 0, so Ψ_q(1 + ρ(x-1)) ≤ Ψ_q(1 - ρ₁).
    have h1mρ1 : 0 < 1 - ρ₁ := sub_pos.mpr hρ1_lt1
    by_cases hp0 : p ≤ 0
    · -- When p ≤ 0, Ψ_p(x) → +∞ as x ↓ 0, so Ψ_p(x) ≥ Ψ_q(1 - ρ₁) for small x!
      let ρ₂ : ℝ := (rhoStar p q + ρ₁) / 2
      have hρ2_mem : ρ₂ ∈ Set.Ioo (rhoStar p q) ρ₁ := ⟨by simp only [ρ₂]; linarith, by simp only [ρ₂]; linarith⟩
      let B : ℝ := psiR q (1 - ρ₁) + 2
      have hB : 0 < B := by linarith [psiR_nonneg hq1 h1mρ1]
      let δ : ℝ := min (1 / 4) (Real.exp (-B))
      refine ⟨ρ₂, hρ2_mem, δ, lt_min (by norm_num) (Real.exp_pos _),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun ρ hρ x hx => ?_⟩
      have hlog : Real.log x < -B := by
        have hxlt : x < Real.exp (-B) := lt_of_lt_of_le hx.2 (min_le_right _ _)
        calc Real.log x < Real.log (Real.exp (-B)) := Real.log_lt_log hx.1 hxlt
          _ = -B := Real.log_exp (-B)
      have hFp_le : powerF p x ≤ Real.log x := by
        have h := powerF_mono_order hx.1 hp0
        simpa [powerF] using h
      have hpsip : B - 1 ≤ psiR p x := by
        unfold psiR; linarith [hx.1]
      have harg : 1 - ρ₁ ≤ 1 + ρ * (x - 1) ∧ 1 + ρ * (x - 1) ≤ 1 := by
        have hx1 : x - 1 < 0 := by linarith [hx.2, min_le_left (1 / 4 : ℝ) (Real.exp (-B))]
        have hρ_le : ρ ≤ ρ₁ := le_trans hρ.2 (le_of_lt hρ2_mem.2)
        have hρ_nn : 0 ≤ ρ := le_trans (le_of_lt hρ_pos) hρ.1
        constructor <;> nlinarith [hx.1]
      have hpsiq : psiR q (1 + ρ * (x - 1)) ≤ psiR q (1 - ρ₁) :=
        psiR_antitone_Ioc hq1 ⟨h1mρ1, by linarith⟩ ⟨by linarith, harg.2⟩ harg.1
      unfold deltaRho; linarith
    · -- When 0 < p < 1, Ψ_p(x) → (1 - p)/p as x ↓ 0, with right derivative -∞!
      -- Show (1 - p)/p > Ψ_q(1 - ρ_*): if ≤, then for small x > 0, Ψ_p(x) - Ψ_q(1 - ρ_* + ρ_* x) < 0!
      push Not at hp0
      have hlimit_val : ∀ x > 0, psiR p x = (1 - p) / p + x - x ^ p / p := by
        intro x _
        simp only [psiR, powerF, ne_of_gt hp0, ↓reduceIte]
        field_simp [ne_of_gt hp0]
        ring
      have hstrict0 : psiR q (1 - rhoStar p q) < (1 - p) / p := by
        -- First show ≤ by taking x ↓ 0 in Δ_{ρ_*}(x) ≥ 0.
        have hle0 : psiR q (1 - rhoStar p q) ≤ (1 - p) / p := by
          by_contra hgt
          push Not at hgt
          let gap : ℝ := psiR q (1 - rhoStar p q) - (1 - p) / p
          have hgap : 0 < gap := by linarith
          -- As x ↓ 0, x - x^p / p → 0 and Ψ_q(1 - ρ_* + ρ_* x) → Ψ_q(1 - ρ_*).
          have hcont_q : ContinuousAt (fun x : ℝ => psiR q (1 + rhoStar p q * (x - 1))) 0 := by
            have hy0 : 0 < 1 + rhoStar p q * (0 - 1) := by linarith
            have hlin : ContinuousAt (fun x : ℝ => 1 + rhoStar p q * (x - 1)) 0 := by fun_prop
            exact ContinuousAt.comp (g := psiR q) (f := fun x => 1 + rhoStar p q * (x - 1))
              (hasDerivAt_psiR q hy0).continuousAt hlin
          have hev_q := (Metric.continuousAt_iff.mp hcont_q) (gap / 3) (by linarith)
          rcases hev_q with ⟨δ₁, hδ₁, hb₁⟩
          let x : ℝ := min (δ₁ / 2) (gap / 3)
          have hx_pos : 0 < x := lt_min (by linarith) (by linarith)
          have hx_dist : dist x 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hq_close := hb₁ hx_dist
          rw [Real.dist_eq, abs_lt] at hq_close
          have h1 : 1 + rhoStar p q * (0 - 1) = 1 - rhoStar p q := by ring
          rw [h1] at hq_close
          have hpsip_le : psiR p x ≤ (1 - p) / p + x := by
            rw [hlimit_val x hx_pos]
            have : 0 ≤ x ^ p / p := div_nonneg (le_of_lt (Real.rpow_pos_of_pos hx_pos p)) (le_of_lt hp0)
            linarith
          have hx_le : x ≤ gap / 3 := min_le_right _ _
          have hneg : deltaRho p q (rhoStar p q) x < 0 := by
            unfold deltaRho; linarith [hq_close.1]
          linarith [hfeas.2 x hx_pos]
        -- Now exclude equality: if Ψ_q(1 - ρ_*) = (1 - p)/p, then for small x > 0,
        -- Ψ_q(1 - ρ_* + ρ_* x) ≥ Ψ_q(1 - ρ_*) - C x while Ψ_p(x) = (1 - p)/p + x - x^p / p < (1 - p)/p - C x!
        rcases lt_or_eq_of_le hle0 with hlt | heq
        · exact hlt
        · exfalso
          -- For x ∈ (0, 1/2], by MVT on Ψ_q between 1 - ρ_* and 1 - ρ_* + ρ_* x:
          let C : ℝ := rhoStar p q * ((1 - rhoStar p q) ^ (q - 1) - 1) + 1
          have hC_pos : 0 < C := by
            have hpow : 1 < (1 - rhoStar p q) ^ (q - 1) := by
              simpa using Real.rpow_lt_rpow_of_neg (sub_pos.mpr hρ_lt1) (by linarith : 1 - rhoStar p q < 1)
                (sub_neg.mpr hq1)
            nlinarith
          -- Choose x ∈ (0, 1/2) so small that x^p / p > (C + 1) * x, i.e., x^(p - 1) > p * (C + 1).
          let x : ℝ := min (1 / 2) (((p * (C + 1) + 1) ^ (p - 1)⁻¹) / 2)
          have hbase_pos : 0 < p * (C + 1) + 1 := by nlinarith
          have hx_pos : 0 < x := lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hbase_pos _) (by norm_num))
          have hx_lt : x < (p * (C + 1) + 1) ^ (p - 1)⁻¹ :=
            lt_of_le_of_lt (min_le_right _ _) (half_lt_self (Real.rpow_pos_of_pos hbase_pos _))
          have hxp_gt : p * (C + 1) + 1 < x ^ (p - 1) := by
            have hpow := Real.rpow_lt_rpow_of_neg hx_pos hx_lt (sub_neg.mpr hp1)
            rwa [← Real.rpow_mul (le_of_lt hbase_pos), inv_mul_cancel₀ (ne_of_lt (sub_neg.mpr hp1)),
              Real.rpow_one] at hpow
          have hxp_bound : (C + 1) * x < x ^ p / p := by
            have hmul := mul_lt_mul_of_pos_right hxp_gt hx_pos
            have hpow_eq : x ^ (p - 1) * x = x ^ p := by
              rw [← Real.rpow_add_one (ne_of_gt hx_pos)]; congr 1; ring
            rw [hpow_eq] at hmul
            rw [lt_div_iff₀ hp0]
            nlinarith
          -- Lower bound Ψ_q(1 - ρ_* + ρ_* x) ≥ Ψ_q(1 - ρ_*) - C * x using derivative bound.
          have hq_lower : psiR q (1 - rhoStar p q) - C * x ≤ psiR q (1 + rhoStar p q * (x - 1)) := by
            have h1 : 1 - rhoStar p q < 1 + rhoStar p q * (x - 1) := by nlinarith
            have hmvt : ∃ ξ ∈ Set.Ioo (1 - rhoStar p q) (1 + rhoStar p q * (x - 1)),
                deriv (psiR q) ξ =
                  (psiR q (1 + rhoStar p q * (x - 1)) - psiR q (1 - rhoStar p q)) /
                    ((1 + rhoStar p q * (x - 1)) - (1 - rhoStar p q)) := by
              apply exists_deriv_eq_slope (psiR q) h1
              · intro y hy; exact (hasDerivAt_psiR q (lt_of_lt_of_le (sub_pos.mpr hρ_lt1) hy.1)).continuousAt.continuousWithinAt
              · intro y hy; exact (hasDerivAt_psiR q (lt_trans (sub_pos.mpr hρ_lt1) hy.1)).differentiableAt.differentiableWithinAt
            rcases hmvt with ⟨ξ, ⟨hξl, _⟩, hslope⟩
            rw [(hasDerivAt_psiR q (lt_trans (sub_pos.mpr hρ_lt1) hξl)).deriv] at hslope
            have hξpow : ξ ^ (q - 1) ≤ (1 - rhoStar p q) ^ (q - 1) :=
              Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hρ_lt1) (le_of_lt hξl) (le_of_lt (sub_neg.mpr hq1))
            have hden : (1 + rhoStar p q * (x - 1)) - (1 - rhoStar p q) = rhoStar p q * x := by ring
            rw [hden] at hslope
            have hd_ge : -( (1 - rhoStar p q) ^ (q - 1) - 1 ) ≤ 1 - ξ ^ (q - 1) := by linarith
            have hmul := mul_le_mul_of_nonneg_right hd_ge (le_of_lt (mul_pos hρ_pos hx_pos))
            rw [hslope, div_mul_cancel₀ _ (ne_of_gt (mul_pos hρ_pos hx_pos))] at hmul
            nlinarith
          have hneg : deltaRho p q (rhoStar p q) x < 0 := by
            unfold deltaRho
            rw [hlimit_val x hx_pos]
            linarith
          linarith [hfeas.2 x hx_pos]
      -- Now by continuity of ρ ↦ Ψ_q(1 - ρ) at ρ_*, pick ρ₂ ∈ (ρ_*, ρ₁) with Ψ_q(1 - ρ₂) < (1 - p)/p!
      let margin : ℝ := (1 - p) / p - psiR q (1 - rhoStar p q)
      have hmargin : 0 < margin := by linarith
      have hcont_ρ : ContinuousAt (fun r : ℝ => psiR q (1 - r)) (rhoStar p q) :=
        (hasDerivAt_psiR q (sub_pos.mpr hρ_lt1)).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)
      rcases (Metric.continuousAt_iff.mp hcont_ρ) (margin / 2) (by linarith) with ⟨γ, hγ, hbγ⟩
      let ρ₂ : ℝ := min ((rhoStar p q + ρ₁) / 2) (rhoStar p q + γ / 2)
      have hρ2_gt : rhoStar p q < ρ₂ := lt_min (by linarith) (by linarith)
      have hρ2_lt : ρ₂ < ρ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hρ2_dist : dist ρ₂ (rhoStar p q) < γ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hρ2_gt)]
        exact lt_of_le_of_lt (sub_le_sub_right (min_le_right _ _) _) (by linarith)
      have hq_ρ2 : psiR q (1 - ρ₂) < (1 - p) / p - margin / 2 := by
        have h := hbγ hρ2_dist
        rw [Real.dist_eq, abs_lt] at h
        linarith [h.2]
      -- Choose δ ∈ (0, 1/2) so small that x^p / p ≤ margin / 2 for all x ∈ (0, δ)!
      let δ : ℝ := min (1 / 4) ((p * (margin / 2)) ^ p⁻¹)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      refine ⟨ρ₂, ⟨hρ2_gt, hρ2_lt⟩, δ, hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
        fun ρ hρ x hx => ?_⟩
      have hxp_le : x ^ p / p ≤ margin / 2 := by
        have h1 : x ≤ (p * (margin / 2)) ^ p⁻¹ := le_trans (le_of_lt hx.2) (min_le_right _ _)
        have h2 := Real.rpow_le_rpow (le_of_lt hx.1) h1 (le_of_lt hp0)
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hp0), Real.rpow_one] at h2
        exact (div_le_iff₀ hp0).mpr (by linarith)
      have hpsip_ge : (1 - p) / p - margin / 2 ≤ psiR p x := by
        rw [hlimit_val x hx.1]; linarith [hx.1]
      have harg : 1 - ρ₂ ≤ 1 + ρ * (x - 1) ∧ 1 + ρ * (x - 1) ≤ 1 := by
        have hx1 : x - 1 < 0 := by linarith [hx.2, min_le_left (1 / 4 : ℝ) ((p * (margin / 2)) ^ p⁻¹)]
        have hρ_nn : 0 ≤ ρ := le_trans (le_of_lt hρ_pos) hρ.1
        constructor <;> nlinarith [hρ.2, hx.1]
      have hpsiq_le : psiR q (1 + ρ * (x - 1)) ≤ psiR q (1 - ρ₂) :=
        psiR_antitone_Ioc hq1 ⟨by linarith, by linarith⟩ ⟨by linarith, harg.2⟩ harg.1
      unfold deltaRho; linarith
  -- Step 4: Extract contact point x_* ∈ K := [δ, 1 - η] ∪ [1 + η, M] by compactness!
  rcases hnear1 with ⟨η, hη_pos, hη_lt, hnear1_ok⟩
  rcases hlarge with ⟨M, hM2, hlarge_ok⟩
  rcases hnear0 with ⟨ρ₂, ⟨hρ2_gt, hρ2_lt⟩, δ, hδ_pos, hδ_lt, hnear0_ok⟩
  let K : Set ℝ := Set.Icc δ (1 - η) ∪ Set.Icc (1 + η) M
  have hK_compact : IsCompact K := isCompact_Icc.union isCompact_Icc
  -- For each n : ℕ, choose ρ_n ∈ (ρ_*, ρ₂] converging to ρ_* and a violating point x_n ∈ K!
  let ρseq : ℕ → ℝ := fun n => rhoStar p q + (ρ₂ - rhoStar p q) / ((n : ℝ) + 1)
  have hρseq_mem : ∀ n, ρseq n ∈ Set.Icc (rhoStar p q) ρ₂ := by
    intro n
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (ρ₂ - rhoStar p q) / ((n : ℝ) + 1) ≤ ρ₂ - rhoStar p q :=
      div_le_self (by linarith) hn
    have hdiv0 : 0 < (ρ₂ - rhoStar p q) / ((n : ℝ) + 1) :=
      div_pos (by linarith) (by linarith)
    exact ⟨by simp only [ρseq]; linarith, by simp only [ρseq]; linarith⟩
  have hρseq_gt : ∀ n, rhoStar p q < ρseq n := fun n => by
    have : 0 < (ρ₂ - rhoStar p q) / ((n : ℝ) + 1) :=
      div_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [ρseq]; linarith
  have hviol : ∀ n, ∃ x ∈ K, deltaRho p q (ρseq n) x < 0 := by
    intro n
    have hnot : ρseq n ∉ feasibleSet p q := by
      intro hm
      have hle := ((mem_feasibleSet_iff hqp hp1).mp hm).2
      linarith [hρseq_gt n]
    have hρn_Icc : ρseq n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_of_lt hρ_pos) (hρseq_mem n).1,
        le_trans (hρseq_mem n).2 (le_trans (le_of_lt hρ2_lt) (le_of_lt hρ1_lt1))⟩
    have hex : ∃ x > 0, deltaRho p q (ρseq n) x < 0 := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hρn_Icc, hall⟩
    rcases hex with ⟨x, hxpos, hxneg⟩
    refine ⟨x, ?_, hxneg⟩
    have hρn_ρ1 : ρseq n ∈ Set.Icc (rhoStar p q) ρ₁ :=
      ⟨(hρseq_mem n).1, le_trans (hρseq_mem n).2 (le_of_lt hρ2_lt)⟩
    have hx_ge_δ : δ ≤ x := by
      by_contra hlt; push Not at hlt
      linarith [hnear0_ok (ρseq n) (hρseq_mem n) x ⟨hxpos, hlt⟩]
    have hx_le_M : x ≤ M := by
      by_contra hgt; push Not at hgt
      linarith [hlarge_ok (ρseq n) hρn_ρ1 x (le_of_lt hgt)]
    have hx_not_near1 : x < 1 - η ∨ 1 + η < x := by
      by_contra hmid; push Not at hmid
      linarith [hnear1_ok (ρseq n) hρn_ρ1 x hmid]
    rcases hx_not_near1 with hleft | hright
    · exact Or.inl ⟨hx_ge_δ, le_of_lt hleft⟩
    · exact Or.inr ⟨le_of_lt hright, hx_le_M⟩
  choose xseq hxseq_K hxseq_neg using hviol
  rcases hK_compact.tendsto_subseq hxseq_K with ⟨xstar, hxstar_K, φ, hφ_mono, hxφ_tend⟩
  have hρseq_tend : Filter.Tendsto ρseq Filter.atTop (nhds (rhoStar p q)) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (ρ₂ - rhoStar p q) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (ρ₂ - rhoStar p q)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
    simpa [ρseq] using tendsto_const_nhds.add hinv
  have hρφ_tend : Filter.Tendsto (ρseq ∘ φ) Filter.atTop (nhds (rhoStar p q)) :=
    hρseq_tend.comp hφ_mono.tendsto_atTop
  have hxstar_pos : 0 < xstar := by
    rcases hxstar_K with h | h <;> linarith [h.1]
  have hxstar_ne1 : xstar ≠ 1 := by
    rcases hxstar_K with h | h <;> linarith [h.1, h.2]
  have hcont_joint : ContinuousAt (fun z : ℝ × ℝ => deltaRho p q z.1 z.2) (rhoStar p q, xstar) := by
    unfold deltaRho
    have h1 : ContinuousAt (fun z : ℝ × ℝ => psiR p z.2) (rhoStar p q, xstar) :=
      ContinuousAt.comp (g := psiR p) (f := Prod.snd) (hasDerivAt_psiR p hxstar_pos).continuousAt continuousAt_snd
    have hy : 0 < 1 + rhoStar p q * (xstar - 1) := by
      have : 1 + rhoStar p q * (xstar - 1) = (1 - rhoStar p q) + rhoStar p q * xstar := by ring
      rw [this]; exact add_pos (sub_pos.mpr hρ_lt1) (mul_pos hρ_pos hxstar_pos)
    have harg : ContinuousAt (fun z : ℝ × ℝ => 1 + z.1 * (z.2 - 1)) (rhoStar p q, xstar) := by
      fun_prop
    exact h1.sub (ContinuousAt.comp (g := psiR q) (f := fun z : ℝ × ℝ => 1 + z.1 * (z.2 - 1))
      (hasDerivAt_psiR q hy).continuousAt harg)
  have hΔ_le : deltaRho p q (rhoStar p q) xstar ≤ 0 :=
    le_of_tendsto' (hcont_joint.tendsto.comp (hρφ_tend.prodMk_nhds hxφ_tend))
      fun n => le_of_lt (hxseq_neg (φ n))
  have hΔ_zero : deltaRho p q (rhoStar p q) xstar = 0 :=
    le_antisymm hΔ_le (hfeas.2 xstar hxstar_pos)
  -- Step 5: Rolle's theorem gives 2 zeros of Δ'' strictly between 1 and x_*,
  -- which proves Δ''(x_*) > 0 AND uniqueness of x_*!
  let f : ℝ → ℝ := deltaRho p q (rhoStar p q)
  let f' : ℝ → ℝ := fun x => (1 - x ^ (p - 1)) - rhoStar p q * (1 - (1 + rhoStar p q * (x - 1)) ^ (q - 1))
  let f'' : ℝ → ℝ := fun x => (1 - p) * x ^ (p - 2) -
      (rhoStar p q) ^ 2 * (1 - q) * (1 + rhoStar p q * (x - 1)) ^ (q - 2)
  have hf_d : ∀ x > 0, HasDerivAt f (f' x) x := fun x hx =>
    hasDerivAt_deltaRho (le_of_lt hρ_pos) (le_of_lt hρ_lt1) hx
  have hf'_d : ∀ x > 0, HasDerivAt f' (f'' x) x := fun x hx =>
    hasDerivAt_deltaRho_deriv (le_of_lt hρ_pos) (le_of_lt hρ_lt1) hx
  have hstat : ∀ z > 0, f z = 0 → f' z = 0 := by
    intro z hz hfz
    have hmin : IsLocalMin f z := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
      rw [hfz]; exact hfeas.2 y hy
    exact (hmin.hasDerivAt_eq_zero (hf_d z hz))
  -- Rolle between any two distinct positive zeros u < v of f gives two distinct zeros of f'' in (u, v)!
  have hrolle2 : ∀ u v : ℝ, 0 < u → u < v → f u = 0 → f v = 0 →
      ∃ w₁ w₂, u < w₁ ∧ w₁ < w₂ ∧ w₂ < v ∧ f'' w₁ = 0 ∧ f'' w₂ = 0 := by
    intro u v hu huv hfu hfv
    have hmvt0 : ∃ y ∈ Set.Ioo u v, deriv f y = 0 :=
      exists_deriv_eq_zero huv
        (fun x hx => (hf_d x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt)
        (by rw [hfu, hfv])
    rcases hmvt0 with ⟨y, ⟨huy, hyv⟩, hdy⟩
    rw [(hf_d y (lt_trans hu huy)).deriv] at hdy
    have hfu' : f' u = 0 := hstat u hu hfu
    have hfv' : f' v = 0 := hstat v (lt_trans hu huv) hfv
    have hmvt1 : ∃ w₁ ∈ Set.Ioo u y, deriv f' w₁ = 0 :=
      exists_deriv_eq_zero huy
        (fun x hx => (hf'_d x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt)
        (by rw [hfu', hdy])
    have hmvt2 : ∃ w₂ ∈ Set.Ioo y v, deriv f' w₂ = 0 :=
      exists_deriv_eq_zero hyv
        (fun x hx => (hf'_d x (lt_of_lt_of_le (lt_trans hu huy) hx.1)).continuousAt.continuousWithinAt)
        (by rw [hdy, hfv'])
    rcases hmvt1 with ⟨w₁, ⟨huw1, hw1y⟩, hdw1⟩
    rcases hmvt2 with ⟨w₂, ⟨hyw2, hw2v⟩, hdw2⟩
    rw [(hf'_d w₁ (lt_trans hu huw1)).deriv] at hdw1
    rw [(hf'_d w₂ (lt_trans hu (lt_trans huy hyw2))).deriv] at hdw2
    exact ⟨w₁, w₂, huw1, lt_trans hw1y hyw2, hw2v, hdw1, hdw2⟩
  have hf1 : f 1 = 0 := by simp [f, deltaRho, psiR_one]
  -- Prove f''(xstar) > 0:
  have hf''_pos : 0 < f'' xstar := by
    have hnn : 0 ≤ f'' xstar := by
      refine deriv2_nonneg_of_local_min (δ := xstar / 2) (by linarith) hΔ_zero
        (hstat xstar hxstar_pos hΔ_zero)
        (fun x hx => hfeas.2 x (by linarith [hx.1]))
        (fun x hx => hf_d x (by linarith [hx.1]))
        (hf'_d xstar hxstar_pos)
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    rcases lt_or_gt_of_ne hxstar_ne1 with hlt | hgt
    · rcases hrolle2 xstar 1 hxstar_pos hlt hΔ_zero hf1 with ⟨w₁, w₂, hxw1, hw12, _, hz1, hz2⟩
      exact deltaRho_deriv2_at_most_two_zeros hqp hp1 hρ_pos hρ_lt1 hxstar_pos hxw1 hw12
        hzero.symm hz1 hz2
    · rcases hrolle2 1 xstar (by norm_num) hgt hf1 hΔ_zero with ⟨w₁, w₂, h1w1, hw12, hw2x, hz1, hz2⟩
      exact deltaRho_deriv2_at_most_two_zeros hqp hp1 hρ_pos hρ_lt1 (lt_trans (by norm_num) h1w1)
        hw12 hw2x hz1 hz2 hzero.symm
  -- Assemble existence + uniqueness!
  refine ⟨xstar, ⟨hxstar_pos, hxstar_ne1, hΔ_zero, hf''_pos⟩, ?_⟩
  rintro y ⟨hy_pos, hy_ne1, hfy⟩
  by_contra hy_ne
  -- Now {1, xstar, y} are three distinct positive zeros of f! Sort them as a < b < c.
  have htriple : ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧ f a = 0 ∧ f b = 0 ∧ f c = 0 := by
    rcases lt_or_gt_of_ne hxstar_ne1 with hx1 | hx1
    · rcases lt_or_gt_of_ne hy_ne with hyx | hyx
      · exact ⟨y, xstar, 1, hy_pos, hyx, hx1, hfy, hΔ_zero, hf1⟩
      · rcases lt_or_gt_of_ne hy_ne1 with hy1 | hy1
        · exact ⟨xstar, y, 1, hxstar_pos, hyx, hy1, hΔ_zero, hfy, hf1⟩
        · exact ⟨xstar, 1, y, hxstar_pos, hx1, hy1, hΔ_zero, hf1, hfy⟩
    · rcases lt_or_gt_of_ne hy_ne1 with hy1 | hy1
      · exact ⟨y, 1, xstar, hy_pos, hy1, hx1, hfy, hf1, hΔ_zero⟩
      · rcases lt_or_gt_of_ne hy_ne with hyx | hyx
        · exact ⟨1, y, xstar, by norm_num, hy1, hyx, hf1, hfy, hΔ_zero⟩
        · exact ⟨1, xstar, y, by norm_num, hx1, hyx, hf1, hΔ_zero, hfy⟩
  rcases htriple with ⟨a, b, c, ha, hab, hbc, hfa, hfb, hfc⟩
  rcases hrolle2 a b ha hab hfa hfb with ⟨w₁, w₂, haw1, hw12, hw2b, hz1, hz2⟩
  rcases hrolle2 b c (lt_trans ha hab) hbc hfb hfc with ⟨w₃, _, hbw3, _, _, hz3, _⟩
  exact deltaRho_deriv2_at_most_two_zeros hqp hp1 hρ_pos hρ_lt1
    (lt_trans ha haw1) hw12 (lt_trans hw2b hbw3) hz1 hz2 hz3

end ScalarLemma

end SliceRevHyper
