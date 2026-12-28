module

public import SliceRevHyper.Markov

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section PowerMeanDerivatives

variable {α : Type*} [Fintype α]

/-- Derivative of `s ↦ c ^ s` for `c > 0`. -/
private lemma hasDerivAt_pos_const_rpow {c : ℝ} (hc : 0 < c) (r : ℝ) :
    HasDerivAt (fun s : ℝ => c ^ s) (c ^ r * Real.log c) r := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (Real.log c * s))
      (Real.exp (Real.log c * r) * Real.log c) r := by
    have hd : HasDerivAt (fun s : ℝ => Real.log c * s) (Real.log c) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.log c)
    simpa [mul_comm] using hd.exp
  have heq : (fun s : ℝ => c ^ s) = fun s => Real.exp (Real.log c * s) := by
    ext s; exact Real.rpow_def_of_pos hc s
  rw [heq, Real.rpow_def_of_pos hc r]
  exact h1

/-- Equation `(eq:deriv)` (first identity, `r ≠ 0`):
`∂_r log M_r(u) = Ent_π(u^r) / (r^2 * π(u^r))`. -/
theorem hasDerivAt_log_powerMean_order_ne_zero (π : Law α) {u : α → ℝ} (hu : ∀ x, 0 < u x)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => Real.log (powerMean π s u))
      (entropy π (fun x => (u x) ^ r) / (r ^ 2 * π.expect (fun x => (u x) ^ r))) r := by
  let φ : ℝ → ℝ := fun s => π.expect (fun x => (u x) ^ s)
  have hφ_pos : ∀ s, 0 < φ s := fun s => π.expect_pos' fun x => Real.rpow_pos_of_pos (hu x) s
  have hφ_d : HasDerivAt φ (π.expect (fun x => (u x) ^ r * Real.log (u x))) r := by
    unfold φ Law.expect
    have hterm : ∀ x ∈ (Finset.univ : Finset α),
        HasDerivAt (fun s => π.prob x * (u x) ^ s) (π.prob x * ((u x) ^ r * Real.log (u x))) r := by
      intro x _
      exact (hasDerivAt_pos_const_rpow (hu x) r).const_mul (π.prob x)
    exact HasDerivAt.fun_sum hterm
  have hlogφ_d : HasDerivAt (fun s => Real.log (φ s))
      (π.expect (fun x => (u x) ^ r * Real.log (u x)) / φ r) r :=
    hφ_d.log (ne_of_gt (hφ_pos r))
  have hinv_d : HasDerivAt (fun s : ℝ => s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have hmul_d : HasDerivAt (fun s => s⁻¹ * Real.log (φ s))
      (-(r ^ 2)⁻¹ * Real.log (φ r) + r⁻¹ * (π.expect (fun x => (u x) ^ r * Real.log (u x)) / φ r)) r :=
    hinv_d.fun_mul hlogφ_d
  have hev : (fun s => Real.log (powerMean π s u)) =ᶠ[nhds r] (fun s => s⁻¹ * Real.log (φ s)) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    simp only [powerMean, hs, ↓reduceIte, φ]
    rw [Real.log_rpow (hφ_pos s), mul_comm]
  have hval : -(r ^ 2)⁻¹ * Real.log (φ r) +
      r⁻¹ * (π.expect (fun x => (u x) ^ r * Real.log (u x)) / φ r) =
      entropy π (fun x => (u x) ^ r) / (r ^ 2 * φ r) := by
    have hent : entropy π (fun x => (u x) ^ r) =
        r * π.expect (fun x => (u x) ^ r * Real.log (u x)) - φ r * Real.log (φ r) := by
      unfold entropy
      have hlogr : π.expect (fun x => (u x) ^ r * Real.log ((u x) ^ r)) =
          r * π.expect (fun x => (u x) ^ r * Real.log (u x)) := by
        have hfun : (fun x => (u x) ^ r * Real.log ((u x) ^ r)) =
            fun x => r * ((u x) ^ r * Real.log (u x)) := by
          ext x; rw [Real.log_rpow (hu x)]; ring
        rw [hfun, π.expect_smul]
      rw [hlogr]
    rw [hent]
    have hφne : φ r ≠ 0 := ne_of_gt (hφ_pos r)
    field_simp [hr, hφne]; ring
  rw [hval] at hmul_d
  exact hmul_d.congr_of_eventuallyEq hev

/-- Equation `(eq:deriv)` (first identity, `r = 0`):
`∂_r|_{r=0} log M_r(u) = Var_π(log u) / 2`. -/
theorem hasDerivAt_log_powerMean_order_zero (π : Law α) {u : α → ℝ} (hu : ∀ x, 0 < u x) :
    HasDerivAt (fun s => Real.log (powerMean π s u))
      (variance π (fun x => Real.log (u x)) / 2) 0 := by
  let φ : ℝ → ℝ := fun s => π.expect (fun x => (u x) ^ s)
  let φ' : ℝ → ℝ := fun s => π.expect (fun x => (u x) ^ s * Real.log (u x))
  let φ'' : ℝ → ℝ := fun s => π.expect (fun x => (u x) ^ s * (Real.log (u x)) ^ 2)
  let L : ℝ → ℝ := fun s => Real.log (φ s)
  let L' : ℝ → ℝ := fun s => φ' s / φ s
  have hφ_pos : ∀ s, 0 < φ s := fun s => π.expect_pos' fun x => Real.rpow_pos_of_pos (hu x) s
  have hφ0 : φ 0 = 1 := by simp [φ, Law.expect_const]
  have hφ'0 : φ' 0 = π.expect (fun x => Real.log (u x)) := by simp [φ']
  have hφ''0 : φ'' 0 = π.expect (fun x => (Real.log (u x)) ^ 2) := by simp [φ'']
  have hL0 : L 0 = 0 := by simp [L, hφ0]
  have hL'0 : L' 0 = π.expect (fun x => Real.log (u x)) := by simp [L', hφ0, hφ'0]
  have hφ_d : ∀ s, HasDerivAt φ (φ' s) s := fun s => by
    unfold φ φ' Law.expect
    exact HasDerivAt.fun_sum fun x _ => (hasDerivAt_pos_const_rpow (hu x) s).const_mul (π.prob x)
  have hφ'_d : ∀ s, HasDerivAt φ' (φ'' s) s := fun s => by
    unfold φ' φ'' Law.expect
    refine HasDerivAt.fun_sum fun x _ => ?_
    have h1 := ((hasDerivAt_pos_const_rpow (hu x) s).mul_const (Real.log (u x))).const_mul (π.prob x)
    have hsimp : π.prob x * ((u x) ^ s * Real.log (u x) * Real.log (u x)) =
        π.prob x * ((u x) ^ s * (Real.log (u x)) ^ 2) := by ring
    rwa [hsimp] at h1
  have hL_d : ∀ s, HasDerivAt L (L' s) s := fun s => (hφ_d s).log (ne_of_gt (hφ_pos s))
  have hL'_d0 : HasDerivAt L' (variance π (fun x => Real.log (u x))) 0 := by
    have hq := (hφ'_d 0).fun_div (hφ_d 0) (ne_of_gt (hφ_pos 0))
    have hvar : (φ'' 0 * φ 0 - φ' 0 * φ' 0) / (φ 0) ^ 2 = variance π (fun x => Real.log (u x)) := by
      rw [hφ0, hφ'0, hφ''0]
      unfold variance
      set m := π.expect (fun x => Real.log (u x))
      have hexp : (fun x => (Real.log (u x) - m) ^ 2) =
          fun x => (Real.log (u x)) ^ 2 - (2 * m) * Real.log (u x) + m ^ 2 := by ext x; ring
      rw [hexp, π.expect_add, π.expect_sub, π.expect_smul, π.expect_const]
      ring
    rwa [hvar] at hq
  -- Use slope characterization at 0!
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_eq : ∀ s : ℝ, s ≠ 0 →
      s⁻¹ • (Real.log (powerMean π s u) - Real.log (powerMean π 0 u)) =
      (L s - s * L' 0) / s ^ 2 := by
    intro s hs
    simp only [powerMean, hs, ↓reduceIte, Real.log_exp, smul_eq_mul, L, L', hφ0, hφ'0, div_one]
    rw [Real.log_rpow (hφ_pos s)]
    field_simp [hs]
  -- Show (L s - s * L' 0) / s^2 - Var/2 → 0 as s → 0 using 1D MVT!
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL'_slope := hasDerivAt_iff_tendsto_slope_zero.mp hL'_d0
  rw [Metric.tendsto_nhds] at hL'_slope
  have hev_slope := hL'_slope ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope
  rcases hev_slope with ⟨δ, hδ, hball⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun s hs_ball hs_ne => ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_ne
  rw [zero_add, hslope_eq s hs_ne, Real.dist_eq]
  let h : ℝ → ℝ := fun w => L w - w * L' 0 - (variance π (fun x => Real.log (u x)) / 2) * w ^ 2
  have hh0 : h 0 = 0 := by simp [h, hL0]
  have hh_d : ∀ w, HasDerivAt h (L' w - L' 0 - variance π (fun x => Real.log (u x)) * w) w := by
    intro w
    have h1 := (hL_d w).fun_sub ((hasDerivAt_id w).mul_const (L' 0))
    have h2 : HasDerivAt (fun z : ℝ => (variance π (fun x => Real.log (u x)) / 2) * z ^ 2)
        (variance π (fun x => Real.log (u x)) * w) w := by
      have hd := ((hasDerivAt_id w).fun_pow 2).const_mul (variance π (fun x => Real.log (u x)) / 2)
      have hsimp : variance π (fun x => Real.log (u x)) / 2 * (2 * w ^ (2 - 1) * 1) =
          variance π (fun x => Real.log (u x)) * w := by ring
      simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
    simpa [id_eq, one_mul] using h1.fun_sub h2
  have hquot : (L s - s * L' 0) / s ^ 2 - variance π (fun x => Real.log (u x)) / 2 = h s / s ^ 2 := by
    dsimp only [h]; field_simp [hs_ne]
  rw [hquot]
  have hmvt : ∃ c, c ≠ 0 ∧ |c| < |s| ∧ (h s - h 0) / (s - 0) = deriv h c := by
    rcases lt_or_gt_of_ne hs_ne with hneg | hpos
    · have hex := exists_deriv_eq_slope h hneg
        (fun w _ => (hh_d w).continuousAt.continuousWithinAt)
        (fun w _ => (hh_d w).differentiableAt.differentiableWithinAt)
      rcases hex with ⟨c, ⟨hc1, hc2⟩, hslope⟩
      have hrew : (h 0 - h s) / (0 - s) = (h s - h 0) / (s - 0) := by field_simp [hs_ne]; ring
      refine ⟨c, ne_of_lt hc2, ?_, by linarith⟩
      rw [abs_of_neg hc2, abs_of_neg hneg]; linarith
    · have hex := exists_deriv_eq_slope h hpos
        (fun w _ => (hh_d w).continuousAt.continuousWithinAt)
        (fun w _ => (hh_d w).differentiableAt.differentiableWithinAt)
      rcases hex with ⟨c, ⟨hc1, hc2⟩, hslope⟩
      refine ⟨c, ne_of_gt hc1, ?_, hslope.symm⟩
      rw [abs_of_pos hc1, abs_of_pos hpos]; exact hc2
  rcases hmvt with ⟨c, hc_ne, hc_lt, hc_eq⟩
  rw [hh0, sub_zero, sub_zero, (hh_d c).deriv] at hc_eq
  have hhs : h s / s ^ 2 = (c / s) * ((L' c - L' 0) / c - variance π (fun x => Real.log (u x))) := by
    have hhs_eq : h s = s * (L' c - L' 0 - variance π (fun x => Real.log (u x)) * c) := by
      rw [← hc_eq, mul_div_cancel₀ _ hs_ne]
    rw [hhs_eq]; field_simp [hs_ne, hc_ne]
  rw [hhs, abs_mul]
  have hc_ball : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero] at hs_ball ⊢
    exact lt_trans hc_lt hs_ball
  have hstep := hball hc_ball (by simpa using hc_ne)
  rw [Real.dist_eq, smul_eq_mul, zero_add] at hstep
  have hstep' : |(L' c - L' 0) / c - variance π (fun x => Real.log (u x))| < ε := by
    have : c⁻¹ * (L' c - L' 0) = (L' c - L' 0) / c := by ring
    rwa [← this]
  have hcs_le : |c / s| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr hs_ne)]
    exact le_of_lt hc_lt
  calc |c / s| * |(L' c - L' 0) / c - variance π (fun x => Real.log (u x))|
      ≤ 1 * |(L' c - L' 0) / c - variance π (fun x => Real.log (u x))| :=
        mul_le_mul_of_nonneg_right hcs_le (abs_nonneg _)
    _ = |(L' c - L' 0) / c - variance π (fun x => Real.log (u x))| := one_mul _
    _ < ε := hstep'

/-- Continuity of `r ↦ log M_r(u)` on `ℝ` for every positive `u`. -/
theorem continuous_log_powerMean_order (π : Law α) {u : α → ℝ} (hu : ∀ x, 0 < u x) :
    Continuous (fun r => Real.log (powerMean π r u)) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr; exact (hasDerivAt_log_powerMean_order_zero π hu).continuousAt
  · exact (hasDerivAt_log_powerMean_order_ne_zero π hu hr).continuousAt

/-- Joint continuity of `(r, u) ↦ log M_r(u)` at `(0, u₀)` for positive `u₀`. -/
theorem continuousAt_log_powerMean_zero (π : Law α) {u₀ : α → ℝ} (hu₀ : ∀ x, 0 < u₀ x) :
    ContinuousAt (fun p : ℝ × (α → ℝ) => Real.log (powerMean π p.1 p.2)) (0, u₀) := by
  -- Use monotonicity in r or direct MVT bound:
  -- For any positive u and r ≠ 0, log M_r(u) = (log φ_u(r) - log φ_u(0)) / r = (log φ_u)'(c) for some c between 0 and r!
  -- And (log φ_u)'(c) = (∑ π_x u_x^c log u_x) / (∑ π_x u_x^c) → ∑ π_x log u₀_x = log M_0(u₀) uniformly!
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Let g(c, u) = (∑ π_x u_x^c log u_x) / (∑ π_x u_x^c), which is continuous at (0, u₀)!
  let g : ℝ × (α → ℝ) → ℝ := fun p =>
    π.expect (fun x => (p.2 x) ^ p.1 * Real.log (p.2 x)) /
      π.expect (fun x => (p.2 x) ^ p.1)
  have hg_cont : ContinuousAt g (0, u₀) := by
    have hnum : ContinuousAt (fun p : ℝ × (α → ℝ) => π.expect (fun x => (p.2 x) ^ p.1 * Real.log (p.2 x))) (0, u₀) := by
      unfold Law.expect
      exact tendsto_finsetSum Finset.univ fun x _ => by
        have hx : ContinuousAt (fun p : ℝ × (α → ℝ) => p.2 x) (0, u₀) :=
          (continuous_apply x).continuousAt.comp continuous_snd.continuousAt
        have h1 : ContinuousAt (fun p : ℝ × (α → ℝ) => (p.2 x) ^ p.1) (0, u₀) :=
          hx.rpow continuous_fst.continuousAt (Or.inl (ne_of_gt (hu₀ x)))
        have h2 : ContinuousAt (fun p : ℝ × (α → ℝ) => Real.log (p.2 x)) (0, u₀) :=
          hx.log (ne_of_gt (hu₀ x))
        exact (h1.mul h2).const_mul (π.prob x)
    have hden : ContinuousAt (fun p : ℝ × (α → ℝ) => π.expect (fun x => (p.2 x) ^ p.1)) (0, u₀) := by
      unfold Law.expect
      exact tendsto_finsetSum Finset.univ fun x _ => by
        have hx : ContinuousAt (fun p : ℝ × (α → ℝ) => p.2 x) (0, u₀) :=
          (continuous_apply x).continuousAt.comp continuous_snd.continuousAt
        exact (hx.rpow continuous_fst.continuousAt (Or.inl (ne_of_gt (hu₀ x)))).const_mul (π.prob x)
    have hden0 : π.expect (fun x => (u₀ x) ^ (0 : ℝ)) ≠ 0 := by simp [Law.expect_const]
    exact hnum.div hden hden0
  have hg0 : g (0, u₀) = Real.log (powerMean π 0 u₀) := by
    simp [g, powerMean, Law.expect_const]
  rcases Metric.continuousAt_iff.mp hg_cont ε hε with ⟨δ₁, hδ1, hg_ball⟩
  -- Also require u x > 0 in the ball around u₀!
  have hm_pos : 0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u₀ := by
    rw [Finset.lt_inf'_iff]; intro x _; exact hu₀ x
  let δ : ℝ := min δ₁ (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u₀ / 2)
  have hδ_pos : 0 < δ := lt_min hδ1 (by linarith)
  refine ⟨δ, hδ_pos, fun ⟨r, u⟩ hdist => ?_⟩
  have hr_dist : |r| < δ := by
    rw [Prod.dist_eq] at hdist
    have h1 := lt_of_le_of_lt (le_max_left _ _) hdist
    simpa [Real.dist_eq] using h1
  have hu_dist : dist u u₀ < δ := by
    rw [Prod.dist_eq] at hdist
    exact lt_of_le_of_lt (le_max_right _ _) hdist
  have hu_pos : ∀ x, 0 < u x := by
    intro x
    have h1 : |u x - u₀ x| < δ := by
      have := dist_le_pi_dist u u₀ x
      rw [Real.dist_eq] at this
      exact lt_of_le_of_lt this hu_dist
    have h2 : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u₀ ≤ u₀ x :=
      Finset.inf'_le u₀ (Finset.mem_univ x)
    have h3 : δ ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u₀ / 2 := min_le_right _ _
    linarith [(abs_lt.mp h1).1]
  by_cases hr0 : r = 0
  · subst hr0
    have hval : Real.log (powerMean π 0 u) = g (0, u) := by simp [g, powerMean, Law.expect_const]
    rw [hval, ← hg0]
    exact hg_ball (lt_of_lt_of_le hdist (min_le_left _ _))
  · -- By 1D MVT on s ↦ log(π.expect (u^s)) between 0 and r, ∃ c with |c| ≤ |r| and log M_r(u) = g (c, u)!
    let L : ℝ → ℝ := fun s => Real.log (π.expect (fun x => (u x) ^ s))
    have hL0 : L 0 = 0 := by simp [L, Law.expect_const]
    have hL_d : ∀ s, HasDerivAt L (g (s, u)) s := by
      intro s
      have hφ_pos : 0 < π.expect (fun x => (u x) ^ s) :=
        π.expect_pos' fun x => Real.rpow_pos_of_pos (hu_pos x) s
      have hφ_d : HasDerivAt (fun w => π.expect (fun x => (u x) ^ w))
          (π.expect (fun x => (u x) ^ s * Real.log (u x))) s := by
        unfold Law.expect
        exact HasDerivAt.fun_sum fun x _ =>
          (hasDerivAt_pos_const_rpow (hu_pos x) s).const_mul (π.prob x)
      exact hφ_d.log (ne_of_gt hφ_pos)
    have hmvt : ∃ c, |c| ≤ |r| ∧ Real.log (powerMean π r u) = g (c, u) := by
      have hlogM : Real.log (powerMean π r u) = (L r - L 0) / (r - 0) := by
        have hpos : 0 < π.expect (fun x => (u x) ^ r) :=
          π.expect_pos' fun x => Real.rpow_pos_of_pos (hu_pos x) r
        simp only [powerMean, hr0, ↓reduceIte, hL0, sub_zero, L]
        rw [Real.log_rpow hpos]; ring
      rw [hlogM]
      rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · rcases exists_deriv_eq_slope L hneg
          (fun w _ => (hL_d w).continuousAt.continuousWithinAt)
          (fun w _ => (hL_d w).differentiableAt.differentiableWithinAt) with ⟨c, ⟨hc1, hc2⟩, hslope⟩
        refine ⟨c, ?_, ?_⟩
        · rw [abs_of_neg hc2, abs_of_neg hneg]; linarith
        · rw [← (hL_d c).deriv, hslope]; field_simp [hr0]; ring
      · rcases exists_deriv_eq_slope L hpos
          (fun w _ => (hL_d w).continuousAt.continuousWithinAt)
          (fun w _ => (hL_d w).differentiableAt.differentiableWithinAt) with ⟨c, ⟨hc1, hc2⟩, hslope⟩
        refine ⟨c, ?_, ?_⟩
        · rw [abs_of_pos hc1, abs_of_pos hpos]; exact le_of_lt hc2
        · rw [← (hL_d c).deriv, hslope]
    rcases hmvt with ⟨c, hc_le, hceq⟩
    rw [hceq, ← hg0]
    apply hg_ball
    rw [Prod.dist_eq]
    refine max_lt ?_ (lt_of_lt_of_le hu_dist (min_le_left _ _))
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hc_le (lt_of_lt_of_le hr_dist (min_le_left _ _))

/-- Equation `(eq:deriv)` (second identity, `r ≠ 0`):
`∂_t log M_r(e^{-t L} f) = -E_L(u, u^{r-1}) / π(u^r)` for `u = e^{-t L} f`. -/
theorem hasDerivAt_log_powerMean_time_ne_zero [DecidableEq α] {π : Law α} (L : RevGenerator π)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ≠ 0) :
    let u := L.heatOp t f
    HasDerivAt (fun s => Real.log (powerMean π r (L.heatOp s f)))
      ((-L.dirichlet u (fun x => (u x) ^ (r - 1))) / π.expect (fun x => (u x) ^ r)) t := by
  intro u
  have hu : ∀ x, 0 < u x := L.heatOp_pos ht hf
  have hheat_d : ∀ x, HasDerivAt (fun s => L.heatOp s f x) (-(L.mat *ᵥ u) x) t := fun x =>
    hasDerivAt_matExp_neg_smul_mulVec L.mat f t x
  have hsum_d : HasDerivAt (fun s => π.expect (fun x => (L.heatOp s f x) ^ r))
      (r * (-L.dirichlet u (fun x => (u x) ^ (r - 1)))) t := by
    unfold Law.expect
    have hterm : ∀ x ∈ (Finset.univ : Finset α),
        HasDerivAt (fun s => π.prob x * (L.heatOp s f x) ^ r)
          (π.prob x * (-(L.mat *ᵥ u) x * r * (u x) ^ (r - 1))) t := fun x _ =>
      ((hheat_d x).rpow_const (p := r) (Or.inl (ne_of_gt (hu x)))).const_mul (π.prob x)
    have hs := HasDerivAt.fun_sum hterm
    have hval : ∑ x : α, π.prob x * (-(L.mat *ᵥ u) x * r * (u x) ^ (r - 1)) =
        r * (-L.dirichlet u (fun x => (u x) ^ (r - 1))) := by
      rw [L.dirichlet_symm u (fun x => (u x) ^ (r - 1))]
      unfold RevGenerator.dirichlet Law.inner Law.expect
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rwa [hval] at hs
  have hφ_pos : 0 < π.expect (fun x => (u x) ^ r) :=
    π.expect_pos' fun x => Real.rpow_pos_of_pos (hu x) r
  have hlog_d := (hsum_d.log (ne_of_gt hφ_pos)).const_mul r⁻¹
  have hval : r⁻¹ * (r * (-L.dirichlet u (fun x => (u x) ^ (r - 1))) / π.expect (fun x => (u x) ^ r)) =
      (-L.dirichlet u (fun x => (u x) ^ (r - 1))) / π.expect (fun x => (u x) ^ r) := by
    field_simp [hr]
  rw [hval] at hlog_d
  have hcont_heat : Continuous (fun s => L.heatOp s f) := by
    rw [continuous_pi_iff]
    intro x
    rw [continuous_iff_continuousAt]
    intro s
    exact (hasDerivAt_matExp_neg_smul_mulVec L.mat f s x).continuousAt
  have hev : (fun s => Real.log (powerMean π r (L.heatOp s f))) =ᶠ[nhds t]
      (fun s => r⁻¹ * Real.log (π.expect (fun x => (L.heatOp s f x) ^ r))) := by
    have hopen : IsOpen {s : ℝ | ∀ x, 0 < L.heatOp s f x} := by
      have : {s : ℝ | ∀ x, 0 < L.heatOp s f x} = ⋂ x : α, (fun s => L.heatOp s f x) ⁻¹' Set.Ioi 0 := by
        ext s; simp
      rw [this]
      exact isOpen_iInter_of_finite fun x => isOpen_Ioi.preimage ((continuous_apply x).comp hcont_heat)
    filter_upwards [hopen.mem_nhds hu] with s hs
    have hpos_s : 0 < π.expect (fun x => (L.heatOp s f x) ^ r) :=
      π.expect_pos' fun x => Real.rpow_pos_of_pos (hs x) r
    simp only [powerMean, hr, ↓reduceIte]
    rw [Real.log_rpow hpos_s, mul_comm]
  exact hlog_d.congr_of_eventuallyEq hev

/-- Equation `(eq:deriv)` (second identity, `r = 0`):
`∂_t log M_0(e^{-t L} f) = -E_L(u, 1/u)` for `u = e^{-t L} f`. -/
theorem hasDerivAt_log_powerMean_time_zero [DecidableEq α] {π : Law α} (L : RevGenerator π)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) {t : ℝ} (ht : 0 ≤ t) :
    let u := L.heatOp t f
    HasDerivAt (fun s => Real.log (powerMean π 0 (L.heatOp s f)))
      (-L.dirichlet u (fun x => (u x)⁻¹)) t := by
  intro u
  have hu : ∀ x, 0 < u x := L.heatOp_pos ht hf
  have hheat_d : ∀ x, HasDerivAt (fun s => L.heatOp s f x) (-(L.mat *ᵥ u) x) t := fun x =>
    hasDerivAt_matExp_neg_smul_mulVec L.mat f t x
  have hsum_d : HasDerivAt (fun s => π.expect (fun x => Real.log (L.heatOp s f x)))
      (-L.dirichlet u (fun x => (u x)⁻¹)) t := by
    unfold Law.expect
    have hterm : ∀ x ∈ (Finset.univ : Finset α),
        HasDerivAt (fun s => π.prob x * Real.log (L.heatOp s f x))
          (π.prob x * (-(L.mat *ᵥ u) x / u x)) t := fun x _ =>
      ((hheat_d x).log (ne_of_gt (hu x))).const_mul (π.prob x)
    have hs := HasDerivAt.fun_sum hterm
    have hval : ∑ x : α, π.prob x * (-(L.mat *ᵥ u) x / u x) =
        -L.dirichlet u (fun x => (u x)⁻¹) := by
      rw [L.dirichlet_symm u (fun x => (u x)⁻¹)]
      unfold RevGenerator.dirichlet Law.inner Law.expect
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rwa [hval] at hs
  have heq : (fun s => Real.log (powerMean π 0 (L.heatOp s f))) =
      fun s => π.expect (fun x => Real.log (L.heatOp s f x)) := by
    ext s; simp [powerMean]
  rwa [← heq] at hsum_d

end PowerMeanDerivatives

section MeasurabilityAndIntegration

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Countable dense family of nonconstant positive rational vectors. -/
abbrev PosNonconstRat (α : Type*) :=
  {q : α → ℚ // (∀ x, 0 < q x) ∧ (∃ x y, q x ≠ q y)}

/-- On `r < 1`, `B_r(L)` equals the supremum of `powerEntropyQuotient` over the countable family
of nonconstant positive rational vectors. -/
theorem powerEntropyCost_eq_iSup_rat {π : Law α} (L : RevGenerator π) {r : ℝ} (hr : r < 1) :
    L.powerEntropyCost r =
      ⨆ q : PosNonconstRat α, L.powerEntropyQuotient r (fun x => (q.1 x : ℝ)) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro v ⟨u, hu, hnc, rfl⟩
    -- Case split on whether the denominator vanishes!
    have hden_zero_case :
        (∀ x y : α, L.mat x y < 0 → u x = u y) →
        L.powerEntropyQuotient r u ≤
          ⨆ q : PosNonconstRat α, L.powerEntropyQuotient r (fun x => (q.1 x : ℝ)) := by
      intro hconst_edge
      -- Pick a value c = u x₀ and define q : α → ℚ by 1 if u x = c else 2!
      rcases hnc with ⟨x₀, y₀, hxy⟩
      let q : α → ℚ := fun x => if u x = u x₀ then 1 else 2
      have hq_pos : ∀ x, 0 < q x := fun x => by by_cases h : u x = u x₀ <;> simp [q, h]
      have hq_nc : ∃ x y, q x ≠ q y := ⟨x₀, y₀, by simp [q, Ne.symm hxy]⟩
      let q' : PosNonconstRat α := ⟨q, hq_pos, hq_nc⟩
      have hq_edge : ∀ x y : α, L.mat x y < 0 → (q x : ℝ) = (q y : ℝ) := by
        intro x y hlt; simp [q, hconst_edge x y hlt]
      have hden0_q : ∀ g : ℝ → ℝ, L.dirichlet (fun x => (q x : ℝ)) (fun x => g (q x : ℝ)) = 0 := by
        intro g
        rw [L.dirichlet_eq_edge_sum]
        have hzero : ∑ x, ∑ y, π.prob x * (-L.mat x y) * ((q x : ℝ) - (q y : ℝ)) *
            (g (q x : ℝ) - g (q y : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hxy' : x = y
          · subst hxy'; simp
          · rcases lt_or_eq_of_le (L.offDiag_nonpos x y hxy') with hlt | heq0
            · rw [hq_edge x y hlt]; simp
            · rw [heq0]; simp
        rw [hzero, mul_zero]
      have htop : L.powerEntropyQuotient r (fun x => (q'.1 x : ℝ)) = ⊤ := by
        unfold RevGenerator.powerEntropyQuotient
        simp only [Nat.cast_ofNat]
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          change ENNReal.ofReal (variance π (fun x => Real.log (q x : ℝ))) /
            ENNReal.ofReal (2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ))⁻¹))) = ⊤
          rw [hden0_q (fun z => z⁻¹), neg_zero, mul_zero, ENNReal.ofReal_zero]
          have hnum : 0 < variance π (fun x => Real.log (q x : ℝ)) := by
            apply variance_pos π
            refine ⟨x₀, y₀, fun hlog => hxy ?_⟩
            have h1 : (q x₀ : ℝ) = (q y₀ : ℝ) :=
              Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hq_pos x₀))
                (Set.mem_Ioi.mpr (by exact_mod_cast hq_pos y₀)) hlog
            have : q x₀ = q y₀ := by exact_mod_cast h1
            exact absurd this (by simp [q, Ne.symm hxy])
          exact ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hnum))
        · simp only [hr0, ↓reduceIte]
          change ENNReal.ofReal (entropy π (fun x => ((q x : ℝ)) ^ r)) /
            ENNReal.ofReal (r ^ 2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ)) ^ (r - 1)))) = ⊤
          rw [hden0_q (fun z => z ^ (r - 1)), neg_zero, mul_zero, ENNReal.ofReal_zero]
          have hnum : 0 < entropy π (fun x => ((q x : ℝ)) ^ r) := by
            apply entropy_pos π (fun x => Real.rpow_pos_of_pos (by exact_mod_cast hq_pos x) r)
            refine ⟨x₀, y₀, fun hpow => hxy ?_⟩
            have h1 := congrArg (fun z : ℝ => z ^ r⁻¹) hpow
            have hx0_pos : (0 : ℝ) < (q x₀ : ℝ) := by exact_mod_cast hq_pos x₀
            have hy0_pos : (0 : ℝ) < (q y₀ : ℝ) := by exact_mod_cast hq_pos y₀
            simp only [← Real.rpow_mul (le_of_lt hx0_pos), ← Real.rpow_mul (le_of_lt hy0_pos),
              mul_inv_cancel₀ hr0, Real.rpow_one] at h1
            have : q x₀ = q y₀ := by exact_mod_cast h1
            exact absurd this (by simp [q, Ne.symm hxy])
          exact ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hnum))
      exact le_trans le_top (htop ▸ le_iSup (fun q : PosNonconstRat α =>
        L.powerEntropyQuotient r (fun x => (q.1 x : ℝ))) q')
    by_cases hflat : ∀ x y : α, L.mat x y < 0 → u x = u y
    · exact hden_zero_case hflat
    · push Not at hflat
      rcases hflat with ⟨x₁, y₁, hmat_neg, hune⟩
      -- Denominator is strictly positive at u, so powerEntropyQuotient r is continuous at u!
      have hden_pos : if r = 0 then 0 < 2 * (-L.dirichlet u (fun x => (u x)⁻¹))
          else 0 < r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1))) := by
        have hdir_pos : 0 < -L.dirichlet u (fun x => (u x) ^ (r - 1)) := by
          rw [L.dirichlet_eq_edge_sum]
          have hrew : -((1 / 2 : ℝ) * ∑ x, ∑ y, π.prob x * (-L.mat x y) * (u x - u y) *
              ((u x) ^ (r - 1) - (u y) ^ (r - 1))) =
              (1 / 2 : ℝ) * ∑ x, ∑ y, π.prob x * (-L.mat x y) *
                (-(u x - u y) * ((u x) ^ (r - 1) - (u y) ^ (r - 1))) := by
            rw [← mul_neg, ← Finset.sum_neg_distrib]
            congr 1; refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hrew]
          refine mul_pos (by norm_num) (Finset.sum_pos' ?_ ⟨x₁, Finset.mem_univ x₁, ?_⟩)
          · intro x _
            refine Finset.sum_nonneg fun y _ => ?_
            by_cases hxy : x = y
            · subst hxy; simp
            · refine mul_nonneg (mul_nonneg (π.nonneg x) (neg_nonneg.mpr (L.offDiag_nonpos x y hxy))) ?_
              rcases le_total (u x) (u y) with hle | hle
              · have := Real.rpow_le_rpow_of_nonpos (hu x) hle (le_of_lt (sub_neg.mpr hr))
                nlinarith
              · have := Real.rpow_le_rpow_of_nonpos (hu y) hle (le_of_lt (sub_neg.mpr hr))
                nlinarith
          · refine Finset.sum_pos' ?_ ⟨y₁, Finset.mem_univ y₁, ?_⟩
            · intro y _
              by_cases hxy : x₁ = y
              · subst hxy; simp
              · refine mul_nonneg (mul_nonneg (π.nonneg x₁) (neg_nonneg.mpr (L.offDiag_nonpos x₁ y hxy))) ?_
                rcases le_total (u x₁) (u y) with hle | hle
                · have := Real.rpow_le_rpow_of_nonpos (hu x₁) hle (le_of_lt (sub_neg.mpr hr))
                  nlinarith
                · have := Real.rpow_le_rpow_of_nonpos (hu y) hle (le_of_lt (sub_neg.mpr hr))
                  nlinarith
            · refine mul_pos (mul_pos (π.pos x₁) (by linarith)) ?_
              rcases lt_or_gt_of_ne hune with hlt | hgt
              · have hpow : (u y₁) ^ (r - 1) < (u x₁) ^ (r - 1) :=
                  Real.rpow_lt_rpow_of_neg (hu x₁) hlt (sub_neg.mpr hr)
                nlinarith
              · have hpow : (u x₁) ^ (r - 1) < (u y₁) ^ (r - 1) :=
                  Real.rpow_lt_rpow_of_neg (hu y₁) hgt (sub_neg.mpr hr)
                nlinarith
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          have heq : (fun x => (u x) ^ ((0 : ℝ) - 1)) = fun x => (u x)⁻¹ := by
            ext x; rw [zero_sub, Real.rpow_neg_one]
          rw [hr0, heq] at hdir_pos; linarith
        · simp only [hr0, ↓reduceIte]
          exact mul_pos (sq_pos_of_ne_zero hr0) hdir_pos
      -- Real-valued quotient is continuous at u!
      let Qreal : (α → ℝ) → ℝ := fun w =>
        if r = 0 then
          variance π (fun x => Real.log (w x)) / (2 * (-L.dirichlet w (fun x => (w x)⁻¹)))
        else
          entropy π (fun x => (w x) ^ r) / (r ^ 2 * (-L.dirichlet w (fun x => (w x) ^ (r - 1))))
      have hQ_cont : ContinuousAt Qreal u := by
        have hdir_cont : ∀ s : ℝ, ContinuousAt (fun w : α → ℝ => L.dirichlet w (fun x => (w x) ^ s)) u := by
          intro s
          unfold RevGenerator.dirichlet Law.inner Law.expect
          exact tendsto_finsetSum Finset.univ fun x _ => by
            have h1 : ContinuousAt (fun w : α → ℝ => w x) u := (continuous_apply x).continuousAt
            have h2 : ContinuousAt (fun w : α → ℝ => (L.mat *ᵥ fun y => (w y) ^ s) x) u := by
              simp only [Matrix.mulVec, dotProduct]
              exact tendsto_finsetSum Finset.univ fun y _ => by
                have hy : ContinuousAt (fun w : α → ℝ => w y) u := (continuous_apply y).continuousAt
                exact (hy.rpow_const (Or.inl (ne_of_gt (hu y)))).const_mul (L.mat x y)
            exact (h1.mul h2).const_mul (π.prob x)
        by_cases hr0 : r = 0
        · have hQ_eq : Qreal = fun w =>
              variance π (fun x => Real.log (w x)) / (2 * (-L.dirichlet w (fun x => (w x) ^ (-1 : ℝ)))) := by
            ext w; simp only [Qreal, hr0, ↓reduceIte]; congr 4; ext x; rw [Real.rpow_neg_one]
          rw [hQ_eq]
          have hnum : ContinuousAt (fun w : α → ℝ => variance π (fun x => Real.log (w x))) u := by
            unfold variance Law.expect
            exact tendsto_finsetSum Finset.univ fun x _ => by
              have hx : ContinuousAt (fun w : α → ℝ => Real.log (w x)) u :=
                (continuous_apply x).continuousAt.log (ne_of_gt (hu x))
              have hm : ContinuousAt (fun w : α → ℝ => ∑ y, π.prob y * Real.log (w y)) u :=
                tendsto_finsetSum Finset.univ fun y _ => by
                  have hy : ContinuousAt (fun w : α → ℝ => w y) u := (continuous_apply y).continuousAt
                  exact (hy.log (ne_of_gt (hu y))).const_mul (π.prob y)
              exact ((hx.sub hm).pow 2).const_mul (π.prob x)
          have hden : ContinuousAt (fun w : α → ℝ => 2 * (-L.dirichlet w (fun x => (w x) ^ (-1 : ℝ)))) u :=
            (hdir_cont (-1)).neg.const_mul 2
          have hden_ne : 2 * (-L.dirichlet u (fun x => (u x) ^ (-1 : ℝ))) ≠ 0 := by
            have h1 := hden_pos; simp only [hr0, ↓reduceIte] at h1
            have heq : (fun x => (u x) ^ (-1 : ℝ)) = fun x => (u x)⁻¹ := by ext x; exact Real.rpow_neg_one _
            rw [heq]; exact ne_of_gt h1
          exact hnum.div hden hden_ne
        · have hQ_eq : Qreal = fun w =>
              entropy π (fun x => (w x) ^ r) / (r ^ 2 * (-L.dirichlet w (fun x => (w x) ^ (r - 1)))) := by
            ext w; simp [Qreal, hr0]
          rw [hQ_eq]
          have hnum : ContinuousAt (fun w : α → ℝ => entropy π (fun x => (w x) ^ r)) u := by
            unfold entropy Law.expect
            have h1 : ContinuousAt (fun w : α → ℝ => ∑ x, π.prob x * ((w x) ^ r * Real.log ((w x) ^ r))) u :=
              tendsto_finsetSum Finset.univ fun x _ => by
                have hpow : ContinuousAt (fun w : α → ℝ => (w x) ^ r) u :=
                  (continuous_apply x).continuousAt.rpow_const (Or.inl (ne_of_gt (hu x)))
                exact (hpow.mul (hpow.log (ne_of_gt (Real.rpow_pos_of_pos (hu x) r)))).const_mul (π.prob x)
            have h2 : ContinuousAt (fun w : α → ℝ => ∑ x, π.prob x * (w x) ^ r) u :=
              tendsto_finsetSum Finset.univ fun x _ => by
                have hx : ContinuousAt (fun w : α → ℝ => w x) u := (continuous_apply x).continuousAt
                exact (hx.rpow_const (Or.inl (ne_of_gt (hu x)))).const_mul (π.prob x)
            have h2pos : 0 < ∑ x, π.prob x * (u x) ^ r :=
              π.expect_pos' fun x => Real.rpow_pos_of_pos (hu x) r
            exact h1.sub (h2.mul (h2.log (ne_of_gt h2pos)))
          have hden : ContinuousAt (fun w : α → ℝ => r ^ 2 * (-L.dirichlet w (fun x => (w x) ^ (r - 1)))) u :=
            (hdir_cont (r - 1)).neg.const_mul (r ^ 2)
          have hden_ne : r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1))) ≠ 0 := by
            have h1 := hden_pos; simp only [hr0, ↓reduceIte] at h1; exact ne_of_gt h1
          exact hnum.div hden hden_ne
      -- Show L.powerEntropyQuotient r u = ENNReal.ofReal (Qreal u) and approximate u by q : PosNonconstRat α!
      have hQu_eq : L.powerEntropyQuotient r u = ENNReal.ofReal (Qreal u) := by
        unfold RevGenerator.powerEntropyQuotient Qreal
        simp only [Nat.cast_ofNat]
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte] at hden_pos ⊢
          rw [ENNReal.ofReal_div_of_pos hden_pos]
        · simp only [hr0, ↓reduceIte] at hden_pos ⊢
          rw [ENNReal.ofReal_div_of_pos hden_pos]
      rw [hQu_eq]
      -- Prove ENNReal.ofReal (Qreal u) ≤ ⨆ q, ... by showing ∀ ε > 0, ENNReal.ofReal (Qreal u - ε) ≤ ⨆ q, ...!
      have happrox : ∀ ε > 0, ENNReal.ofReal (Qreal u - ε) ≤
          ⨆ q : PosNonconstRat α, L.powerEntropyQuotient r (fun x => (q.1 x : ℝ)) := by
        intro ε hε
        rcases Metric.continuousAt_iff.mp hQ_cont ε hε with ⟨δ₁, hδ1, hQball⟩
        -- Also keep denominator > 0, positivity, and u x₀ ≠ u y₀!
        rcases hnc with ⟨x₀, y₀, hxy⟩
        have hm_pos : 0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u := by
          rw [Finset.lt_inf'_iff]; intro x _; exact hu x
        let δ : ℝ := min δ₁ (min (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u / 2)
          (|u x₀ - u y₀| / 3))
        have hδ_pos : 0 < δ := lt_min hδ1 (lt_min (by linarith) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) (by norm_num)))
        -- For each x : α, pick a rational q x with |q x - u x| < δ!
        have hex_q : ∀ x : α, ∃ q : ℚ, |(q : ℝ) - u x| < δ := by
          intro x
          rcases exists_rat_btwn (show u x - δ < u x + δ by linarith) with ⟨q, hq1, hq2⟩
          exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        choose q hq using hex_q
        have hq_pos : ∀ x, 0 < q x := by
          intro x
          have h1 : (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u) ≤ u x :=
            Finset.inf'_le u (Finset.mem_univ x)
          have h2 : δ ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr π.nonempty) u / 2 :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have h3 : (0 : ℝ) < (q x : ℝ) := by linarith [(abs_lt.mp (hq x)).1]
          exact_mod_cast h3
        have hq_nc : ∃ x y, q x ≠ q y := by
          refine ⟨x₀, y₀, fun heq => ?_⟩
          have h1 : |(q x₀ : ℝ) - u x₀| < |u x₀ - u y₀| / 3 :=
            lt_of_lt_of_le (hq x₀) (le_trans (min_le_right _ _) (min_le_right _ _))
          have h2 : |(q y₀ : ℝ) - u y₀| < |u x₀ - u y₀| / 3 :=
            lt_of_lt_of_le (hq y₀) (le_trans (min_le_right _ _) (min_le_right _ _))
          have heq_r : (q x₀ : ℝ) = (q y₀ : ℝ) := by exact_mod_cast heq
          have htri : |u x₀ - u y₀| ≤ |(q x₀ : ℝ) - u x₀| + |(q y₀ : ℝ) - u y₀| := by
            rw [← heq_r]
            have : u x₀ - u y₀ = ((q x₀ : ℝ) - u y₀) - ((q x₀ : ℝ) - u x₀) := by ring
            rw [this]
            calc |((q x₀ : ℝ) - u y₀) - ((q x₀ : ℝ) - u x₀)|
                ≤ |(q x₀ : ℝ) - u y₀| + |(q x₀ : ℝ) - u x₀| := abs_sub _ _
              _ = |(q x₀ : ℝ) - u x₀| + |(q x₀ : ℝ) - u y₀| := add_comm _ _
          linarith [abs_pos.mpr (sub_ne_zero.mpr hxy)]
        let q' : PosNonconstRat α := ⟨q, hq_pos, hq_nc⟩
        have hdist_q : dist (fun x => (q x : ℝ)) u < δ₁ := by
          rw [dist_pi_lt_iff hδ1]
          intro x
          rw [Real.dist_eq]
          exact lt_of_lt_of_le (hq x) (min_le_left _ _)
        have hQclose := hQball hdist_q
        rw [Real.dist_eq] at hQclose
        have hQle : Qreal u - ε ≤ Qreal (fun x => (q x : ℝ)) := by linarith [(abs_lt.mp hQclose).1]
        -- Check L.powerEntropyQuotient r q' ≥ ENNReal.ofReal (Qreal q')!
        have hquot_ge : ENNReal.ofReal (Qreal (fun x => (q x : ℝ))) ≤
            L.powerEntropyQuotient r (fun x => (q'.1 x : ℝ)) := by
          unfold RevGenerator.powerEntropyQuotient Qreal
          simp only [Nat.cast_ofNat]
          by_cases hr0 : r = 0
          · simp only [hr0, ↓reduceIte]
            change ENNReal.ofReal (variance π (fun x => Real.log (q x : ℝ)) /
              (2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ))⁻¹)))) ≤
              ENNReal.ofReal (variance π (fun x => Real.log (q x : ℝ))) /
                ENNReal.ofReal (2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ))⁻¹)))
            have hden_nn : 0 ≤ 2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ))⁻¹)) :=
              mul_nonneg (by norm_num) (L.neg_dirichlet_inv_nonneg (fun x => by exact_mod_cast hq_pos x))
            rcases eq_or_lt_of_le hden_nn with hd0 | hdpos
            · rw [← hd0, ENNReal.ofReal_zero]
              have hnum : 0 < variance π (fun x => Real.log (q x : ℝ)) := by
                apply variance_pos π
                rcases hq_nc with ⟨a, b, hab⟩
                exact ⟨a, b, fun hlog => hab (by
                  have h1 : (q a : ℝ) = (q b : ℝ) :=
                    Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hq_pos a))
                      (Set.mem_Ioi.mpr (by exact_mod_cast hq_pos b)) hlog
                  exact_mod_cast h1)⟩
              rw [ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hnum))]
              exact le_top
            · rw [ENNReal.ofReal_div_of_pos hdpos]
          · simp only [hr0, ↓reduceIte]
            change ENNReal.ofReal (entropy π (fun x => ((q x : ℝ)) ^ r) /
              (r ^ 2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ)) ^ (r - 1))))) ≤
              ENNReal.ofReal (entropy π (fun x => ((q x : ℝ)) ^ r)) /
                ENNReal.ofReal (r ^ 2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ)) ^ (r - 1))))
            have hden_nn : 0 ≤ r ^ 2 * (-L.dirichlet (fun x => (q x : ℝ)) (fun x => ((q x : ℝ)) ^ (r - 1))) :=
              mul_nonneg (sq_nonneg r) (L.neg_dirichlet_power_nonneg hr (fun x => by exact_mod_cast hq_pos x))
            rcases eq_or_lt_of_le hden_nn with hd0 | hdpos
            · rw [← hd0, ENNReal.ofReal_zero]
              have hnum : 0 < entropy π (fun x => ((q x : ℝ)) ^ r) := by
                apply entropy_pos π (fun x => Real.rpow_pos_of_pos (by exact_mod_cast hq_pos x) r)
                rcases hq_nc with ⟨a, b, hab⟩
                exact ⟨a, b, fun hpow => hab (by
                  have h1 := congrArg (fun z : ℝ => z ^ r⁻¹) hpow
                  have ha : (0 : ℝ) < (q a : ℝ) := by exact_mod_cast hq_pos a
                  have hb : (0 : ℝ) < (q b : ℝ) := by exact_mod_cast hq_pos b
                  simp only [← Real.rpow_mul (le_of_lt ha), ← Real.rpow_mul (le_of_lt hb),
                    mul_inv_cancel₀ hr0, Real.rpow_one] at h1
                  exact_mod_cast h1)⟩
              rw [ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hnum))]
              exact le_top
            · rw [ENNReal.ofReal_div_of_pos hdpos]
        exact le_trans (ENNReal.ofReal_le_ofReal hQle)
          (le_trans hquot_ge (le_iSup (fun q : PosNonconstRat α =>
            L.powerEntropyQuotient r (fun x => (q.1 x : ℝ))) q'))
      -- Send ε ↓ 0!
      by_contra hlt
      push Not at hlt
      set S := ⨆ q : PosNonconstRat α, L.powerEntropyQuotient r (fun x => (q.1 x : ℝ))
      have hS_ne_top : S ≠ ⊤ := ne_top_of_lt hlt
      have hS_lt : S.toReal < Qreal u := by
        have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        have hQ_nn : 0 ≤ Qreal u := by
          unfold Qreal
          by_cases hr0 : r = 0
          · simp only [hr0, ↓reduceIte] at hden_pos ⊢
            exact div_nonneg (variance_nonneg π _) (le_of_lt hden_pos)
          · simp only [hr0, ↓reduceIte] at hden_pos ⊢
            exact div_nonneg (entropy_nonneg π (fun x => Real.rpow_pos_of_pos (hu x) r)) (le_of_lt hden_pos)
        rwa [ENNReal.toReal_ofReal hQ_nn] at h1
      let ε := (Qreal u - S.toReal) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hle := happrox ε hε
      have hmono := ENNReal.toReal_mono hS_ne_top hle
      have hnn : 0 ≤ Qreal u - ε := by dsimp only [ε]; linarith [ENNReal.toReal_nonneg (a := S)]
      rw [ENNReal.toReal_ofReal hnn] at hmono
      dsimp only [ε] at hmono; linarith
  · refine iSup_le fun q => ?_
    refine le_sSup ⟨fun x => (q.1 x : ℝ), fun x => Rat.cast_pos.mpr (q.2.1 x), ?_, rfl⟩
    rcases q.2.2 with ⟨x, y, hxy⟩
    exact ⟨x, y, Rat.cast_injective.ne hxy⟩

/-- Measurability of `r ↦ (B_r(L)).toReal` on `(-∞, 1)` (restricted by indicator on `r < 1`). -/
theorem measurable_powerEntropyCost_Iio {π : Law α} (L : RevGenerator π) :
    Measurable (fun r : ℝ => if r < 1 then L.powerEntropyCost r else 0) := by
  have heq : (fun r : ℝ => if r < 1 then L.powerEntropyCost r else 0) =
      fun r => if r < 1 then ⨆ q : PosNonconstRat α,
        L.powerEntropyQuotient r (fun x => (q.1 x : ℝ)) else 0 := by
    ext r
    split_ifs with hr
    · exact powerEntropyCost_eq_iSup_rat L hr
    · rfl
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const
  refine Measurable.iSup fun q => ?_
  unfold RevGenerator.powerEntropyQuotient
  simp only [Nat.cast_ofNat]
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  have hu : ∀ x, 0 < (q.1 x : ℝ) := fun x => by exact_mod_cast q.2.1 x
  have hnum : Measurable (fun r : ℝ => ENNReal.ofReal (entropy π (fun x => ((q.1 x : ℝ)) ^ r))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold entropy Law.expect
    have h1 : Measurable (fun r : ℝ => ∑ x, π.prob x * (((q.1 x : ℝ)) ^ r * Real.log (((q.1 x : ℝ)) ^ r))) :=
      Finset.measurable_sum Finset.univ fun x _ =>
        ((measurable_const.pow measurable_id).mul
          (Real.measurable_log.comp (measurable_const.pow measurable_id))).const_mul (π.prob x)
    have h2 : Measurable (fun r : ℝ => ∑ x, π.prob x * ((q.1 x : ℝ)) ^ r) :=
      Finset.measurable_sum Finset.univ fun x _ =>
        (measurable_const.pow measurable_id).const_mul (π.prob x)
    exact h1.sub (h2.mul (Real.measurable_log.comp h2))
  have hden : Measurable (fun r : ℝ =>
      ENNReal.ofReal (r ^ 2 * (-L.dirichlet (fun x => (q.1 x : ℝ)) (fun x => ((q.1 x : ℝ)) ^ (r - 1))))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hdir : Measurable (fun r : ℝ =>
        L.dirichlet (fun x => (q.1 x : ℝ)) (fun x => ((q.1 x : ℝ)) ^ (r - 1))) := by
      unfold RevGenerator.dirichlet Law.inner Law.expect
      refine Finset.measurable_sum Finset.univ fun x _ => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine (Measurable.const_mul ?_ (q.1 x : ℝ)).const_mul (π.prob x)
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      exact (measurable_const.pow (measurable_id.sub measurable_const)).const_mul (L.mat x y)
    exact (measurable_id.pow_const 2).mul hdir.neg
  exact hnum.div hden

/-- Core differential inequality on an interval `[a, c] ⊂ (-∞, 1)` not containing `0`. -/
private lemma differential_ineq_away_zero {π : Law α} (L : RevGenerator π)
    {a c : ℝ} (hac : a < c) (hc1 : c < 1) (hzero : (0 : ℝ) ∉ Set.Icc a c)
    (b : ℝ → ℝ) (hb_nn : ∀ r ∈ Set.Icc a c, 0 ≤ b r)
    (hb_int : IntervalIntegrable b MeasureTheory.volume a c)
    (hb_ge : ∀ r ∈ Set.Icc a c, L.powerEntropyCost r ≤ ENNReal.ofReal (b r))
    {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    powerMean π c f ≤ powerMean π a (L.heatOp (∫ s in a..c, b s) f) := by
  let t : ℝ → ℝ := fun r => ∫ s in r..c, b s
  let T : ℝ := t a
  have hT_nn : 0 ≤ T :=
    intervalIntegral.integral_nonneg (le_of_lt hac) (fun s hs => hb_nn s hs)
  have ht_sub : ∀ r₁ r₂, a ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ c →
      t r₁ - t r₂ = ∫ s in r₁..r₂, b s := by
    intro r₁ r₂ h1 h12 h2
    have hi1 : IntervalIntegrable b MeasureTheory.volume r₁ r₂ :=
      hb_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by linarith) (by linarith))
        (Set.mem_uIcc_of_le (by linarith) (by linarith)))
    have hi2 : IntervalIntegrable b MeasureTheory.volume r₂ c :=
      hb_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by linarith) (by linarith))
        (Set.mem_uIcc_of_le (le_of_lt hac) (le_refl c)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    dsimp only [t]; linarith
  have ht_anti : ∀ r₁ r₂, a ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ c → t r₂ ≤ t r₁ := by
    intro r₁ r₂ h1 h12 h2
    have hdiff := ht_sub r₁ r₂ h1 h12 h2
    have hnn : 0 ≤ ∫ s in r₁..r₂, b s :=
      intervalIntegral.integral_nonneg h12 (fun s hs => hb_nn s ⟨le_trans h1 hs.1, le_trans hs.2 h2⟩)
    linarith
  have ht_mem : ∀ r ∈ Set.Icc a c, t r ∈ Set.Icc 0 T := by
    intro r hr
    have htc : t c = 0 := intervalIntegral.integral_same
    exact ⟨htc ▸ ht_anti r c hr.1 hr.2 (le_refl c), ht_anti a r (le_refl a) hr.1 hr.2⟩
  have ht_cont : ContinuousOn t (Set.Icc a c) := by
    have h1 : ∀ r ∈ Set.Icc a c, t r = T - ∫ s in a..r, b s := fun r hr => by
      have := ht_sub a r (le_refl a) hr.1 hr.2; linarith
    refine ContinuousOn.congr ?_ h1
    have hprim := intervalIntegral.continuousOn_primitive_interval' hb_int
      (Set.left_mem_uIcc)
    have hsub_uIcc : Set.Icc a c ⊆ Set.uIcc a c := by rw [Set.uIcc_of_le (le_of_lt hac)]
    exact continuousOn_const.sub (hprim.mono hsub_uIcc)
  -- Define G(r, s) = log M_r(H_s f), Gr(r, s) = ∂_r G, Gt(r, s) = ∂_s G on K = [a, c] × [0, T].
  let K : Set (ℝ × ℝ) := Set.Icc a c ×ˢ Set.Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let G : ℝ → ℝ → ℝ := fun r s => Real.log (powerMean π r (L.heatOp s f))
  let Gr : ℝ × ℝ → ℝ := fun p =>
    entropy π (fun x => (L.heatOp p.2 f x) ^ p.1) /
      (p.1 ^ 2 * π.expect (fun x => (L.heatOp p.2 f x) ^ p.1))
  let Gt : ℝ × ℝ → ℝ := fun p =>
    (-L.dirichlet (L.heatOp p.2 f) (fun x => (L.heatOp p.2 f x) ^ (p.1 - 1))) /
      π.expect (fun x => (L.heatOp p.2 f x) ^ p.1)
  have hheat_cont : Continuous (fun s => L.heatOp s f) := by
    rw [continuous_pi_iff]; intro x; rw [continuous_iff_continuousAt]
    intro s; exact (hasDerivAt_matExp_neg_smul_mulVec L.mat f s x).continuousAt
  have hheat_pos : ∀ p ∈ K, ∀ x, 0 < L.heatOp p.2 f x := fun p hp x => L.heatOp_pos hp.2.1 hf x
  have hr_ne0 : ∀ p ∈ K, p.1 ≠ 0 := fun p hp h0 => hzero (h0 ▸ hp.1)
  have hGr_cont : ContinuousOn Gr K := by
    intro p hp
    have hpx : ∀ x, ContinuousAt (fun q : ℝ × ℝ => L.heatOp q.2 f x) p := fun x =>
      ((continuous_apply x).comp hheat_cont).continuousAt.comp continuous_snd.continuousAt
    have hpow : ∀ x, ContinuousAt (fun q : ℝ × ℝ => (L.heatOp q.2 f x) ^ q.1) p := fun x =>
      (hpx x).rpow continuous_fst.continuousAt (Or.inl (ne_of_gt (hheat_pos p hp x)))
    have hφ : ContinuousAt (fun q : ℝ × ℝ => π.expect (fun x => (L.heatOp q.2 f x) ^ q.1)) p := by
      unfold Law.expect
      exact tendsto_finsetSum Finset.univ fun x _ => (hpow x).const_mul (π.prob x)
    have hφ_pos : 0 < π.expect (fun x => (L.heatOp p.2 f x) ^ p.1) :=
      π.expect_pos' fun x => Real.rpow_pos_of_pos (hheat_pos p hp x) p.1
    have hnum : ContinuousAt (fun q : ℝ × ℝ => entropy π (fun x => (L.heatOp q.2 f x) ^ q.1)) p := by
      unfold entropy
      have h1 : ContinuousAt (fun q : ℝ × ℝ => π.expect (fun x =>
          (L.heatOp q.2 f x) ^ q.1 * Real.log ((L.heatOp q.2 f x) ^ q.1))) p := by
        unfold Law.expect
        exact tendsto_finsetSum Finset.univ fun x _ =>
          ((hpow x).mul ((hpow x).log (ne_of_gt (Real.rpow_pos_of_pos (hheat_pos p hp x) p.1)))).const_mul (π.prob x)
      exact h1.sub (hφ.mul (hφ.log (ne_of_gt hφ_pos)))
    have hden : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ 2 * π.expect (fun x => (L.heatOp q.2 f x) ^ q.1)) p :=
      (continuous_fst.continuousAt.pow 2).mul hφ
    have hden_ne : p.1 ^ 2 * π.expect (fun x => (L.heatOp p.2 f x) ^ p.1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (hr_ne0 p hp)) (ne_of_gt hφ_pos)
    exact (hnum.div hden hden_ne).continuousWithinAt
  have hGt_cont : ContinuousOn Gt K := by
    intro p hp
    have hpx : ∀ x, ContinuousAt (fun q : ℝ × ℝ => L.heatOp q.2 f x) p := fun x =>
      ((continuous_apply x).comp hheat_cont).continuousAt.comp continuous_snd.continuousAt
    have hpow : ∀ x, ContinuousAt (fun q : ℝ × ℝ => (L.heatOp q.2 f x) ^ q.1) p := fun x =>
      (hpx x).rpow continuous_fst.continuousAt (Or.inl (ne_of_gt (hheat_pos p hp x)))
    have hpow1 : ∀ x, ContinuousAt (fun q : ℝ × ℝ => (L.heatOp q.2 f x) ^ (q.1 - 1)) p := fun x =>
      (hpx x).rpow (continuous_fst.continuousAt.sub continuousAt_const) (Or.inl (ne_of_gt (hheat_pos p hp x)))
    have hφ : ContinuousAt (fun q : ℝ × ℝ => π.expect (fun x => (L.heatOp q.2 f x) ^ q.1)) p := by
      unfold Law.expect
      exact tendsto_finsetSum Finset.univ fun x _ => (hpow x).const_mul (π.prob x)
    have hφ_pos : 0 < π.expect (fun x => (L.heatOp p.2 f x) ^ p.1) :=
      π.expect_pos' fun x => Real.rpow_pos_of_pos (hheat_pos p hp x) p.1
    have hnum : ContinuousAt (fun q : ℝ × ℝ =>
        -L.dirichlet (L.heatOp q.2 f) (fun x => (L.heatOp q.2 f x) ^ (q.1 - 1))) p := by
      unfold RevGenerator.dirichlet Law.inner Law.expect
      exact (tendsto_finsetSum Finset.univ fun x _ => by
        have hmul : ContinuousAt (fun q : ℝ × ℝ => (L.mat *ᵥ fun y => (L.heatOp q.2 f y) ^ (q.1 - 1)) x) p := by
          simp only [Matrix.mulVec, dotProduct]
          exact tendsto_finsetSum Finset.univ fun y _ => (hpow1 y).const_mul (L.mat x y)
        exact ((hpx x).mul hmul).const_mul (π.prob x)).neg
    exact (hnum.div hφ (ne_of_gt hφ_pos)).continuousWithinAt
  -- Pointwise differential inequality: Gr(r, s) ≤ b r * Gt(r, s) on K!
  have hpt_ineq : ∀ p ∈ K, Gr p ≤ b p.1 * Gt p := by
    intro ⟨r, s⟩ hp
    have hr0 : r ≠ 0 := hr_ne0 (r, s) hp
    have hr1 : r < 1 := lt_of_le_of_lt hp.1.2 hc1
    let u := L.heatOp s f
    have hu : ∀ x, 0 < u x := hheat_pos (r, s) hp
    have hφ_pos : 0 < π.expect (fun x => (u x) ^ r) :=
      π.expect_pos' fun x => Real.rpow_pos_of_pos (hu x) r
    by_cases hnc : ∃ x y, u x ≠ u y
    · have hcost := hb_ge r hp.1
      have hquot : L.powerEntropyQuotient r u ≤ ENNReal.ofReal (b r) :=
        le_trans (le_sSup (s := {v : ℝ≥0∞ | ∃ w : α → ℝ, (∀ x, 0 < w x) ∧ (∃ x y, w x ≠ w y) ∧
          v = L.powerEntropyQuotient r w}) ⟨u, hu, hnc, rfl⟩) hcost
      unfold RevGenerator.powerEntropyQuotient at hquot
      simp only [hr0, ↓reduceIte] at hquot
      have hden_nn : 0 ≤ r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1))) :=
        mul_nonneg (sq_nonneg r) (L.neg_dirichlet_power_nonneg hr1 hu)
      have hent_le : entropy π (fun x => (u x) ^ r) ≤
          b r * (r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1)))) := by
        rcases eq_or_lt_of_le hden_nn with hd0 | hdpos
        · exfalso
          rw [← hd0, ENNReal.ofReal_zero] at hquot
          have hnum_pos : 0 < entropy π (fun x => (u x) ^ r) := by
            apply entropy_pos π (fun x => Real.rpow_pos_of_pos (hu x) r)
            rcases hnc with ⟨x, y, hxy⟩
            refine ⟨x, y, fun hpow => hxy ?_⟩
            have := congrArg (fun z : ℝ => z ^ r⁻¹) hpow
            simpa [← Real.rpow_mul (le_of_lt (hu x)), ← Real.rpow_mul (le_of_lt (hu y)),
              mul_inv_cancel₀ hr0, Real.rpow_one] using this
          rw [ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hnum_pos))] at hquot
          exact ENNReal.ofReal_ne_top (le_antisymm le_top hquot)
        · rw [ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hdpos)))
            (Or.inl ENNReal.ofReal_ne_top)] at hquot
          rw [← ENNReal.ofReal_mul (hb_nn r hp.1)] at hquot
          have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hquot
          rw [ENNReal.toReal_ofReal (entropy_nonneg π (fun x => Real.rpow_pos_of_pos (hu x) r)),
            ENNReal.toReal_ofReal (mul_nonneg (hb_nn r hp.1) (le_of_lt hdpos))] at hmono
          exact hmono
      have hden_pos : 0 < r ^ 2 * π.expect (fun x => (u x) ^ r) :=
        mul_pos (sq_pos_of_ne_zero hr0) hφ_pos
      dsimp only [Gr, Gt]
      rw [div_le_iff₀ hden_pos]
      calc entropy π (fun x => (u x) ^ r)
          ≤ b r * (r ^ 2 * (-L.dirichlet u (fun x => (u x) ^ (r - 1)))) := hent_le
        _ = b r * ((-L.dirichlet u (fun x => (u x) ^ (r - 1))) / π.expect (fun x => (u x) ^ r)) *
              (r ^ 2 * π.expect (fun x => (u x) ^ r)) := by
            field_simp [ne_of_gt hφ_pos]
    · -- Constant u: both sides are 0!
      push Not at hnc
      rcases π.nonempty with ⟨x₀⟩
      have hu_const : u = fun _ => u x₀ := by ext x; exact hnc x x₀
      have hent0 : entropy π (fun x => (u x) ^ r) = 0 := by
        rw [hu_const]; unfold entropy; simp [Law.expect_const]
      have hdir0 : L.dirichlet u (fun x => (u x) ^ (r - 1)) = 0 := by
        rw [L.dirichlet_eq_edge_sum, hu_const]; simp
      dsimp only [Gr, Gt]
      change entropy π (fun x => (u x) ^ r) / (r ^ 2 * π.expect (fun x => (u x) ^ r)) ≤
        b r * ((-L.dirichlet u (fun x => (u x) ^ (r - 1))) / π.expect (fun x => (u x) ^ r))
      rw [hent0, hdir0]
      simp
  -- Prove G c (t c) ≤ G a (t a) via ε-mesh telescoping!
  have hlog_le : G c (t c) ≤ G a (t a) := by
    by_contra hlt
    push Not at hlt
    let ε := (G c (t c) - G a (t a)) / (2 * ((c - a) + T + 1))
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have hGr_uc := hK_comp.uniformContinuousOn_of_continuous hGr_cont
    have hGt_uc := hK_comp.uniformContinuousOn_of_continuous hGt_cont
    have ht_uc := isCompact_Icc.uniformContinuousOn_of_continuous ht_cont
    rcases Metric.uniformContinuousOn_iff.mp hGr_uc ε hε with ⟨δ₁, hδ1, hGr_mod⟩
    rcases Metric.uniformContinuousOn_iff.mp hGt_uc ε hε with ⟨δ₂, hδ2, hGt_mod⟩
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ1 hδ2
    rcases Metric.uniformContinuousOn_iff.mp ht_uc δ hδ with ⟨η₁, hη1, ht_mod⟩
    let η := min (δ / 2) (η₁ / 2)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt ((c - a) / η)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN
      linarith [div_pos (sub_pos.mpr hac) hη]
    let step : ℝ := (c - a) / (N : ℝ)
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hac) (Nat.cast_pos.mpr hN_pos)
    have hstep_lt : step < η := by
      dsimp only [step]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have := mul_lt_mul_of_pos_right hN hη
      rw [div_mul_cancel₀ _ (ne_of_gt hη)] at this
      linarith
    let rPt : ℕ → ℝ := fun k => a + (k : ℝ) * step
    have hrPt_mem : ∀ k ≤ N, rPt k ∈ Set.Icc a c := by
      intro k hk
      have hk_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      have hle : (k : ℝ) * step ≤ c - a := by
        calc (k : ℝ) * step ≤ (N : ℝ) * step := mul_le_mul_of_nonneg_right hk_r (le_of_lt hstep_pos)
          _ = c - a := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos))
      exact ⟨by dsimp only [rPt]; nlinarith [Nat.cast_nonneg (α := ℝ) k], by dsimp only [rPt]; linarith⟩
    have hstep_bound : ∀ k < N,
        G (rPt (k + 1)) (t (rPt (k + 1))) - G (rPt k) (t (rPt k)) ≤
          ε * (rPt (k + 1) - rPt k) + ε * (t (rPt k) - t (rPt (k + 1))) := by
      intro k hk
      have hrk : rPt k ∈ Set.Icc a c := hrPt_mem k (le_of_lt hk)
      have hwk : rPt (k + 1) ∈ Set.Icc a c := hrPt_mem (k + 1) hk
      have hdiff_r : rPt (k + 1) - rPt k = step := by
        dsimp only [rPt]; push_cast; ring
      have hrk_lt : rPt k < rPt (k + 1) := by linarith
      have ht_le : t (rPt (k + 1)) ≤ t (rPt k) := ht_anti _ _ hrk.1 (le_of_lt hrk_lt) hwk.2
      have htk1_mem : t (rPt (k + 1)) ∈ Set.Icc 0 T := ht_mem _ hwk
      have htk_mem : t (rPt k) ∈ Set.Icc 0 T := ht_mem _ hrk
      -- 1D MVT in r on [r_k, r_{k+1}] at fixed s = t (r_{k+1}):
      have hmvt_r : ∃ ξ ∈ Set.Ioo (rPt k) (rPt (k + 1)),
          G (rPt (k + 1)) (t (rPt (k + 1))) - G (rPt k) (t (rPt (k + 1))) =
            Gr (ξ, t (rPt (k + 1))) * (rPt (k + 1) - rPt k) := by
        have hd : ∀ r ∈ Set.Icc (rPt k) (rPt (k + 1)),
            HasDerivAt (fun w => G w (t (rPt (k + 1)))) (Gr (r, t (rPt (k + 1)))) r := by
          intro r hr
          have hr_ac : r ∈ Set.Icc a c := ⟨le_trans hrk.1 hr.1, le_trans hr.2 hwk.2⟩
          exact hasDerivAt_log_powerMean_order_ne_zero π (L.heatOp_pos htk1_mem.1 hf)
            (hr_ne0 (r, t (rPt (k + 1))) ⟨hr_ac, htk1_mem⟩)
        rcases exists_deriv_eq_slope (fun w => G w (t (rPt (k + 1)))) hrk_lt
          (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
          (fun r hr => (hd r ⟨le_of_lt hr.1, le_of_lt hr.2⟩).differentiableAt.differentiableWithinAt) with
          ⟨ξ, hξ, hslope⟩
        rw [(hd ξ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩).deriv] at hslope
        exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hrk_lt))]⟩
      rcases hmvt_r with ⟨ξ, hξ, hGr_mvt⟩
      -- 1D MVT in s on [t (r_{k+1}), t (r_k)] at fixed r = r_k:
      have hmvt_s : ∃ ζ ∈ Set.Icc (t (rPt (k + 1))) (t (rPt k)),
          G (rPt k) (t (rPt k)) - G (rPt k) (t (rPt (k + 1))) =
            Gt (rPt k, ζ) * (t (rPt k) - t (rPt (k + 1))) := by
        rcases eq_or_lt_of_le ht_le with heq | hlt_s
        · exact ⟨t (rPt k), ⟨le_of_eq heq, le_refl _⟩, by rw [heq]; ring⟩
        · have hd : ∀ s ∈ Set.Icc (t (rPt (k + 1))) (t (rPt k)),
              HasDerivAt (fun w => G (rPt k) w) (Gt (rPt k, s)) s := fun s hs =>
            hasDerivAt_log_powerMean_time_ne_zero L hf (le_trans htk1_mem.1 hs.1)
              (hr_ne0 (rPt k, s) ⟨hrk, ⟨le_trans htk1_mem.1 hs.1, le_trans hs.2 htk_mem.2⟩⟩)
          rcases exists_deriv_eq_slope (fun w => G (rPt k) w) hlt_s
            (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt) with
            ⟨ζ, hζ, hslope⟩
          rw [(hd ζ ⟨le_of_lt hζ.1, le_of_lt hζ.2⟩).deriv] at hslope
          exact ⟨ζ, ⟨le_of_lt hζ.1, le_of_lt hζ.2⟩,
            by rw [hslope, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt_s))]⟩
      rcases hmvt_s with ⟨ζ, hζ, hGt_mvt⟩
      have hξ_ac : ξ ∈ Set.Icc a c := ⟨le_trans hrk.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hwk.2⟩
      have hζ_T : ζ ∈ Set.Icc 0 T := ⟨le_trans htk1_mem.1 hζ.1, le_trans hζ.2 htk_mem.2⟩
      -- Pointwise integrand bound for every s ∈ [r_k, r_{k+1}]:
      have hpoint : ∀ s ∈ Set.Icc (rPt k) (rPt (k + 1)),
          Gr (ξ, t (rPt (k + 1))) - Gt (rPt k, ζ) * b s ≤ ε + ε * b s := by
        intro s hs
        have hs_ac : s ∈ Set.Icc a c := ⟨le_trans hrk.1 hs.1, le_trans hs.2 hwk.2⟩
        have hts_mem : t s ∈ Set.Icc 0 T := ht_mem s hs_ac
        have hdist1 : dist (ξ, t (rPt (k + 1))) (s, t s) < δ₁ := by
          rw [Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq]
            have h1 : |ξ - s| ≤ step := by
              rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, hs.1, hs.2, hdiff_r]
            exact lt_of_le_of_lt h1 (lt_of_lt_of_le hstep_lt (le_trans (min_le_left _ _) (by linarith [min_le_left δ₁ δ₂])))
          · have hsr : dist (rPt (k + 1)) s < η₁ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
              have : rPt (k + 1) - s ≤ step := by linarith [hs.1, hdiff_r]
              exact lt_of_le_of_lt this (lt_of_lt_of_le hstep_lt (le_trans (min_le_right _ _) (by linarith)))
            exact lt_of_lt_of_le (ht_mod _ hwk _ hs_ac hsr) (min_le_left _ _)
        have hdist2 : dist (rPt k, ζ) (s, t s) < δ₂ := by
          rw [Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq]
            have h1 : |rPt k - s| ≤ step := by
              rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hdiff_r]
            exact lt_of_le_of_lt h1 (lt_of_lt_of_le hstep_lt (le_trans (min_le_left _ _) (by linarith [min_le_right δ₁ δ₂])))
          · have hts_between : t (rPt (k + 1)) ≤ t s ∧ t s ≤ t (rPt k) :=
              ⟨ht_anti s (rPt (k + 1)) hs_ac.1 hs.2 hwk.2, ht_anti (rPt k) s hrk.1 hs.1 hs_ac.2⟩
            have hdist_t : dist (rPt k) (rPt (k + 1)) < η₁ := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrk_lt)]
              linarith [hdiff_r, min_le_right (δ / 2) (η₁ / 2)]
            have htdiff : t (rPt k) - t (rPt (k + 1)) < δ := by
              have := ht_mod _ hrk _ hwk hdist_t
              rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_le)] at this
            rw [Real.dist_eq]
            have habs : |ζ - t s| ≤ t (rPt k) - t (rPt (k + 1)) := by
              rw [abs_le]; constructor <;> linarith [hζ.1, hζ.2, hts_between.1, hts_between.2]
            exact lt_of_le_of_lt habs (lt_of_lt_of_le htdiff (min_le_right _ _))
        have hGr_diff : |Gr (ξ, t (rPt (k + 1))) - Gr (s, t s)| < ε := by
          have := hGr_mod _ ⟨hξ_ac, htk1_mem⟩ _ ⟨hs_ac, hts_mem⟩ hdist1
          rwa [Real.dist_eq] at this
        have hGt_diff : |Gt (rPt k, ζ) - Gt (s, t s)| < ε := by
          have := hGt_mod _ ⟨hrk, hζ_T⟩ _ ⟨hs_ac, hts_mem⟩ hdist2
          rwa [Real.dist_eq] at this
        have hGr_ub : Gr (ξ, t (rPt (k + 1))) ≤ Gr (s, t s) + ε := by linarith [(abs_lt.mp hGr_diff).2]
        have hGt_lb : Gt (s, t s) - ε ≤ Gt (rPt k, ζ) := by linarith [(abs_lt.mp hGt_diff).1]
        have hpt := hpt_ineq (s, t s) ⟨hs_ac, hts_mem⟩
        have hbs_nn : 0 ≤ b s := hb_nn s hs_ac
        nlinarith
      -- Integrate hpoint over s ∈ [r_k, r_{k+1}]!
      have hb_sub : IntervalIntegrable b MeasureTheory.volume (rPt k) (rPt (k + 1)) :=
        hb_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hrk.1 hrk.2)
          (Set.mem_uIcc_of_le hwk.1 hwk.2))
      have hint_le := intervalIntegral.integral_mono_on (le_of_lt hrk_lt)
        (intervalIntegrable_const.sub (hb_sub.const_mul (Gt (rPt k, ζ))))
        (intervalIntegrable_const.add (hb_sub.const_mul ε)) hpoint
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hb_sub.const_mul _),
        intervalIntegral.integral_add intervalIntegrable_const (hb_sub.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        smul_eq_mul, smul_eq_mul, ← ht_sub _ _ hrk.1 (le_of_lt hrk_lt) hwk.2] at hint_le
      linarith
    -- Telescope sum over k = 0, ..., N - 1!
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun k hk =>
      hstep_bound k (Finset.mem_range.mp hk)
    rw [Finset.sum_range_sub (fun k => G (rPt k) (t (rPt k))), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub rPt,
      Finset.sum_range_sub' (fun k => t (rPt k))] at hsum
    have hr0 : rPt 0 = a := by simp [rPt]
    have hrN : rPt N = c := by
      simp only [rPt, step]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos))]
      ring
    have htc : t c = 0 := intervalIntegral.integral_same
    rw [hr0, hrN, htc, sub_zero] at hsum
    have hlt_half : ε * (c - a) + ε * T < G c 0 - G a (t a) := by
      have hpos_den : 0 < 2 * ((c - a) + T + 1) := by linarith
      have h1 : ε * ((c - a) + T) < ε * (2 * ((c - a) + T + 1)) :=
        mul_lt_mul_of_pos_left (by linarith) hε
      have h2 : ε * (2 * ((c - a) + T + 1)) = G c (t c) - G a (t a) := by
        dsimp only [ε]; exact div_mul_cancel₀ _ (ne_of_gt hpos_den)
      rw [htc] at h2
      linarith
    have hT_eq : t a = T := rfl
    rw [hT_eq] at hsum
    linarith
  have htc : t c = 0 := intervalIntegral.integral_same
  rw [htc] at hlog_le
  simp only [G, L.heatOp_zero] at hlog_le
  have hpos1 : 0 < powerMean π c f := powerMean_pos π c hf
  have hpos2 : 0 < powerMean π a (L.heatOp T f) := powerMean_pos π a (L.heatOp_pos hT_nn hf)
  exact (Real.log_le_log_iff hpos1 hpos2).mp hlog_le

/-- Equation `(eq:integrate)` (general nonnegative integrable majorant `b ≥ B_r(L)`):
for any `q < p < 1`, `T⁻_{p,q}(L) ≤ ∫_q^p b(r) dr`. -/
theorem differential_ineq_bound {π : Law α} (L : RevGenerator π)
    {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    (b : ℝ → ℝ) (hb_nn : ∀ r ∈ Set.Icc q p, 0 ≤ b r)
    (hb_int : IntervalIntegrable b MeasureTheory.volume q p)
    (hb_ge : ∀ r ∈ Set.Icc q p, L.powerEntropyCost r ≤ ENNReal.ofReal (b r)) :
    L.revHyperTime p q ≤ ENNReal.ofReal (∫ r in q..p, b r) := by
  have hT_nn : 0 ≤ ∫ r in q..p, b r :=
    intervalIntegral.integral_nonneg (le_of_lt hqp) (fun r hr => hb_nn r hr)
  apply L.revHyperTime_le_ofReal hT_nn
  intro f hf
  by_cases hzero : (0 : ℝ) ∉ Set.Icc q p
  · exact differential_ineq_away_zero L hqp hp1 hzero b hb_nn hb_int hb_ge hf
  · push Not at hzero
    -- Continuity of heatOp and powerMean in (r, t):
    have hheat_cont : Continuous (fun s => L.heatOp s f) := by
      rw [continuous_pi_iff]; intro x; rw [continuous_iff_continuousAt]
      intro s; exact (hasDerivAt_matExp_neg_smul_mulVec L.mat f s x).continuousAt
    let t : ℝ → ℝ := fun r => ∫ s in r..p, b s
    have ht_cont : ContinuousOn t (Set.Icc q p) := by
      have h1 : ∀ r ∈ Set.Icc q p, t r = (∫ s in q..p, b s) - ∫ s in q..r, b s := fun r hr => by
        have hi1 : IntervalIntegrable b MeasureTheory.volume q r :=
          hb_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr.1 hr.2))
        have hi2 : IntervalIntegrable b MeasureTheory.volume r p :=
          hb_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hr.1 hr.2) Set.right_mem_uIcc)
        have := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        dsimp only [t]; linarith
      refine ContinuousOn.congr ?_ h1
      have hprim := intervalIntegral.continuousOn_primitive_interval' hb_int Set.left_mem_uIcc
      have hsub : Set.Icc q p ⊆ Set.uIcc q p := by rw [Set.uIcc_of_le (le_of_lt hqp)]
      exact continuousOn_const.sub (hprim.mono hsub)
    have ht_nn : ∀ r ∈ Set.Icc q p, 0 ≤ t r := fun r hr =>
      intervalIntegral.integral_nonneg hr.2 (fun s hs => hb_nn s ⟨le_trans hr.1 hs.1, hs.2⟩)
    -- Helper: limit on right [0, p] when 0 < p!
    have hright : (0 : ℝ) < p → powerMean π p f ≤ powerMean π 0 (L.heatOp (t 0) f) := by
      intro hp0
      have hlim : Filter.Tendsto (fun n : ℕ =>
          Real.log (powerMean π (p / ((n : ℝ) + 2)) (L.heatOp (t (p / ((n : ℝ) + 2))) f)))
          Filter.atTop (nhds (Real.log (powerMean π 0 (L.heatOp (t 0) f)))) := by
        have hseq0 : Filter.Tendsto (fun n : ℕ => p / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        have hmem : ∀ n : ℕ, p / ((n : ℝ) + 2) ∈ Set.Icc q p := fun n => by
          have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos : 0 < p / ((n : ℝ) + 2) := div_pos hp0 (by linarith)
          have hle : p / ((n : ℝ) + 2) ≤ p := div_le_self (le_of_lt hp0) (by linarith)
          exact ⟨le_trans hzero.1 (le_of_lt hpos), hle⟩
        have ht_lim : Filter.Tendsto (fun n : ℕ => t (p / ((n : ℝ) + 2))) Filter.atTop (nhds (t 0)) := by
          have hcont0 : ContinuousWithinAt t (Set.Icc q p) 0 := ht_cont 0 hzero
          exact hcont0.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq0
            (Filter.Eventually.of_forall hmem))
        have hu_lim : Filter.Tendsto (fun n : ℕ => L.heatOp (t (p / ((n : ℝ) + 2))) f)
            Filter.atTop (nhds (L.heatOp (t 0) f)) :=
          (hheat_cont.continuousAt).tendsto.comp ht_lim
        exact (continuousAt_log_powerMean_zero π (L.heatOp_pos (ht_nn 0 hzero) hf)).tendsto.comp
          (hseq0.prodMk_nhds hu_lim)
      have hge : ∀ n : ℕ, Real.log (powerMean π p f) ≤
          Real.log (powerMean π (p / ((n : ℝ) + 2)) (L.heatOp (t (p / ((n : ℝ) + 2))) f)) := by
        intro n
        set a := p / ((n : ℝ) + 2)
        have ha_pos : 0 < a := div_pos hp0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have ha_lt : a < p := by
          dsimp only [a]
          rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have ha_sub : Set.Icc a p ⊆ Set.Icc q p := fun r hr => ⟨le_trans hzero.1 (le_trans (le_of_lt ha_pos) hr.1), hr.2⟩
        have hstep := differential_ineq_away_zero L ha_lt hp1
          (fun h => not_lt_of_ge h.1 ha_pos) b
          (fun r hr => hb_nn r (ha_sub hr))
          (hb_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (le_trans hzero.1 (le_of_lt ha_pos)) (le_of_lt ha_lt))
            Set.right_mem_uIcc))
          (fun r hr => hb_ge r (ha_sub hr)) hf
        exact (Real.log_le_log_iff (powerMean_pos π p hf)
          (powerMean_pos π a (L.heatOp_pos (ht_nn a ⟨le_trans hzero.1 (le_of_lt ha_pos), le_of_lt ha_lt⟩) hf))).mpr hstep
      have hlog := ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
      exact (Real.log_le_log_iff (powerMean_pos π p hf)
        (powerMean_pos π 0 (L.heatOp_pos (ht_nn 0 hzero) hf))).mp hlog
    -- Helper: limit on left [q, 0] when q < 0!
    have hleft : q < 0 → ∀ g : α → ℝ, (∀ x, 0 < g x) →
        powerMean π 0 g ≤ powerMean π q (L.heatOp (∫ s in q..0, b s) g) := by
      intro hq0 g hg
      have hT0_nn : 0 ≤ ∫ s in q..0, b s :=
        intervalIntegral.integral_nonneg (le_of_lt hq0) (fun s hs => hb_nn s ⟨hs.1, le_trans hs.2 hzero.2⟩)
      have hseq0 : Filter.Tendsto (fun n : ℕ => q / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hmem : ∀ n : ℕ, q / ((n : ℝ) + 2) ∈ Set.Icc q p := fun n => by
        have hneg : q / ((n : ℝ) + 2) < 0 := div_neg_of_neg_of_pos hq0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hge : q ≤ q / ((n : ℝ) + 2) := by
          rw [le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨hge, le_trans (le_of_lt hneg) hzero.2⟩
      have hLHS_lim : Filter.Tendsto (fun n : ℕ => Real.log (powerMean π (q / ((n : ℝ) + 2)) g))
          Filter.atTop (nhds (Real.log (powerMean π 0 g))) :=
        ((continuous_log_powerMean_order π hg).continuousAt).tendsto.comp hseq0
      have hint_lim : Filter.Tendsto (fun n : ℕ => ∫ s in q..(q / ((n : ℝ) + 2)), b s)
          Filter.atTop (nhds (∫ s in q..0, b s)) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval' hb_int Set.left_mem_uIcc
        have hsub : Set.Icc q p ⊆ Set.uIcc q p := by rw [Set.uIcc_of_le (le_of_lt hqp)]
        exact ((hprim.mono hsub) 0 hzero).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq0 (Filter.Eventually.of_forall hmem))
      have hRHS_lim : Filter.Tendsto (fun n : ℕ =>
          Real.log (powerMean π q (L.heatOp (∫ s in q..(q / ((n : ℝ) + 2)), b s) g)))
          Filter.atTop (nhds (Real.log (powerMean π q (L.heatOp (∫ s in q..0, b s) g)))) := by
        have hcont_g : Continuous (fun s => L.heatOp s g) := by
          rw [continuous_pi_iff]; intro x; rw [continuous_iff_continuousAt]
          intro s; exact (hasDerivAt_matExp_neg_smul_mulVec L.mat g s x).continuousAt
        have hcont_logM : ContinuousAt (fun u : α → ℝ => Real.log (powerMean π q u))
            (L.heatOp (∫ s in q..0, b s) g) := by
          have hpos : ∀ x, 0 < L.heatOp (∫ s in q..0, b s) g x := L.heatOp_pos hT0_nn hg
          have hq_ne : q ≠ 0 := ne_of_lt hq0
          have heq : (fun u : α → ℝ => Real.log (powerMean π q u)) =ᶠ[nhds (L.heatOp (∫ s in q..0, b s) g)]
              (fun u => q⁻¹ * Real.log (π.expect (fun x => (u x) ^ q))) := by
            have hopen : IsOpen {u : α → ℝ | ∀ x, 0 < u x} := by
              have : {u : α → ℝ | ∀ x, 0 < u x} = ⋂ x : α, (fun u : α → ℝ => u x) ⁻¹' Set.Ioi 0 := by ext u; simp
              rw [this]; exact isOpen_iInter_of_finite fun x => isOpen_Ioi.preimage (continuous_apply x)
            filter_upwards [hopen.mem_nhds hpos] with u hu
            simp only [powerMean, hq_ne, ↓reduceIte]
            rw [Real.log_rpow (π.expect_pos' fun x => Real.rpow_pos_of_pos (hu x) q), mul_comm]
          refine ContinuousAt.congr ?_ heq.symm
          have hφ : ContinuousAt (fun u : α → ℝ => π.expect (fun x => (u x) ^ q)) (L.heatOp (∫ s in q..0, b s) g) := by
            unfold Law.expect
            exact tendsto_finsetSum Finset.univ fun x _ => by
              have hx : ContinuousAt (fun u : α → ℝ => u x) (L.heatOp (∫ s in q..0, b s) g) :=
                (continuous_apply x).continuousAt
              exact (hx.rpow_const (Or.inl (ne_of_gt (hpos x)))).const_mul (π.prob x)
          exact (hφ.log (ne_of_gt (π.expect_pos' fun x => Real.rpow_pos_of_pos (hpos x) q))).const_mul q⁻¹
        exact hcont_logM.tendsto.comp ((hcont_g.continuousAt).tendsto.comp hint_lim)
      have hle_n : ∀ n : ℕ, Real.log (powerMean π (q / ((n : ℝ) + 2)) g) ≤
          Real.log (powerMean π q (L.heatOp (∫ s in q..(q / ((n : ℝ) + 2)), b s) g)) := by
        intro n
        set c := q / ((n : ℝ) + 2)
        have hc_neg : c < 0 := div_neg_of_neg_of_pos hq0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hqc : q < c := by
          dsimp only [c]
          rw [lt_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hc_sub : Set.Icc q c ⊆ Set.Icc q p := fun r hr => ⟨hr.1, le_trans hr.2 (le_trans (le_of_lt hc_neg) hzero.2)⟩
        have hstep := differential_ineq_away_zero L hqc (lt_trans hc_neg (by norm_num))
          (fun h => not_lt_of_ge h.2 hc_neg) b
          (fun r hr => hb_nn r (hc_sub hr))
          (hb_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
            (Set.mem_uIcc_of_le (le_of_lt hqc) (le_trans (le_of_lt hc_neg) hzero.2))))
          (fun r hr => hb_ge r (hc_sub hr)) hg
        have hint_nn : 0 ≤ ∫ s in q..c, b s :=
          intervalIntegral.integral_nonneg (le_of_lt hqc) (fun s hs => hb_nn s (hc_sub hs))
        exact (Real.log_le_log_iff (powerMean_pos π c hg)
          (powerMean_pos π q (L.heatOp_pos hint_nn hg))).mpr hstep
      have hlog := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hle_n)
      exact (Real.log_le_log_iff (powerMean_pos π 0 hg)
        (powerMean_pos π q (L.heatOp_pos hT0_nn hg))).mp hlog
    -- Combine the three cases for 0 ∈ [q, p]: q = 0 < p, q < 0 = p, or q < 0 < p!
    rcases eq_or_lt_of_le hzero.1 with hq0 | hq0
    · rw [hq0]
      exact hright (by linarith)
    · rcases eq_or_lt_of_le hzero.2 with hp0 | hp0
      · rw [← hp0]
        exact hleft hq0 f hf
      · have h1 := hright hp0
        have h2 := hleft hq0 (L.heatOp (t 0) f) (L.heatOp_pos (ht_nn 0 hzero) hf)
        have hi1 : IntervalIntegrable b MeasureTheory.volume q 0 :=
          hb_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hzero.1 hzero.2))
        have hi2 : IntervalIntegrable b MeasureTheory.volume 0 p :=
          hb_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hzero.1 hzero.2) Set.right_mem_uIcc)
        have hsum : (∫ s in q..0, b s) + t 0 = ∫ s in q..p, b s :=
          intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        rw [← L.heatOp_add, hsum] at h2
        exact le_trans h1 h2

/-- Equation `(eq:integrate)`: when `B_r(L)` is finite and integrable on `[q, p] ⊂ (-∞, 1)`,
`T⁻_{p,q}(L) ≤ ∫_q^p B_r(L) dr`. -/
theorem revHyperTime_le_integral_cost {π : Law α} (L : RevGenerator π)
    {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    (hfin : ∀ r ∈ Set.Icc q p, L.powerEntropyCost r ≠ ⊤)
    (hint : IntervalIntegrable (fun r => (L.powerEntropyCost r).toReal) MeasureTheory.volume q p) :
    L.revHyperTime p q ≤ ENNReal.ofReal (∫ r in q..p, (L.powerEntropyCost r).toReal) :=
  differential_ineq_bound L hqp hp1 (fun r => (L.powerEntropyCost r).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) hint
    (fun r hr => by rw [ENNReal.ofReal_toReal (hfin r hr)])

end MeasurabilityAndIntegration

end SliceRevHyper
