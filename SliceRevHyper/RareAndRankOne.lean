module

public import SliceRevHyper.Markov
public import SliceRevHyper.Resampling

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section RareEvent

/-- Second-order expansion of `z ↦ log M_r(1 + z v)` for a centered vector `v`. -/
private lemma log_powerMean_perturb_derivs {α : Type*} [Fintype α] (π : Law α) (r : ℝ)
    (v : α → ℝ) (hv_mean : π.expect v = 0) (hv_bound : ∀ x, |v x| ≤ 1) :
    let L : ℝ → ℝ := fun z => Real.log (powerMean π r (fun x => 1 + z * v x))
    ∃ L' : ℝ → ℝ, L 0 = 0 ∧ L' 0 = 0 ∧
      (∀ z ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt L (L' z) z) ∧
      HasDerivAt L' ((r - 1) * π.expect (fun x => (v x) ^ 2)) 0 := by
  intro L
  have hz_pos : ∀ z ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), ∀ x, 0 < 1 + z * v x := by
    intro z hz x
    have habs : |z * v x| < 1 / 2 := by
      rw [abs_mul]
      have hz' : |z| < 1 / 2 := abs_lt.mpr ⟨hz.1, hz.2⟩
      calc |z| * |v x| ≤ |z| * 1 := mul_le_mul_of_nonneg_left (hv_bound x) (abs_nonneg z)
        _ < 1 / 2 := by linarith
    linarith [(abs_lt.mp habs).1]
  have hlin_d : ∀ z x, HasDerivAt (fun s : ℝ => 1 + s * v x) (v x) z := fun z x => by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_add ((hasDerivAt_id z).mul_const (v x))
  by_cases hr : r = 0
  · subst hr
    refine ⟨fun z => π.expect (fun x => v x / (1 + z * v x)), ?_, ?_, ?_, ?_⟩
    · simp [L, powerMean, Law.expect_const]
    · simp [hv_mean]
    · intro z hz
      have heq : L =ᶠ[nhds z] fun s => π.expect (fun x => Real.log (1 + s * v x)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with s _
        simp [L, powerMean]
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      unfold Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s => π.prob x * Real.log (1 + s * v x))
            (π.prob x * (v x / (1 + z * v x))) z := fun x _ =>
        ((hlin_d z x).log (ne_of_gt (hz_pos z hz x))).const_mul (π.prob x)
      exact HasDerivAt.fun_sum hterm
    · unfold Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s : ℝ => π.prob x * (v x / (1 + s * v x)))
            (π.prob x * (-(v x) ^ 2)) 0 := by
        intro x _
        have hq := (hasDerivAt_const (0 : ℝ) (v x)).fun_div (hlin_d 0 x) (by norm_num)
        have hsimp : (0 * (1 + 0 * v x) - v x * v x) / (1 + 0 * v x) ^ 2 = -(v x) ^ 2 := by ring
        rw [hsimp] at hq
        exact hq.const_mul (π.prob x)
      have hsum := HasDerivAt.fun_sum hterm
      have hval : ∑ x : α, π.prob x * -(v x) ^ 2 = (0 - 1) * ∑ x : α, π.prob x * (v x) ^ 2 := by
        rw [zero_sub, neg_one_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rwa [hval] at hsum
  · -- r ≠ 0: L(z) = r⁻¹ * log (S z) where S(z) = π((1 + z v)^r)
    let S : ℝ → ℝ := fun z => π.expect (fun x => (1 + z * v x) ^ r)
    let S' : ℝ → ℝ := fun z => r * π.expect (fun x => (1 + z * v x) ^ (r - 1) * v x)
    have hS_pos : ∀ z ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), 0 < S z := fun z hz =>
      π.expect_pos' fun x => Real.rpow_pos_of_pos (hz_pos z hz x) r
    have hS0 : S 0 = 1 := by simp [S, Law.expect_const]
    have hS'0 : S' 0 = 0 := by simp [S', hv_mean]
    have hS_d : ∀ z ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt S (S' z) z := by
      intro z hz
      unfold S Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s => π.prob x * (1 + s * v x) ^ r)
            (π.prob x * (v x * r * (1 + z * v x) ^ (r - 1))) z := fun x _ =>
        ((hlin_d z x).rpow_const (Or.inl (ne_of_gt (hz_pos z hz x)))).const_mul (π.prob x)
      have hsum := HasDerivAt.fun_sum hterm
      have hval : ∑ x : α, π.prob x * (v x * r * (1 + z * v x) ^ (r - 1)) = S' z := by
        unfold S' Law.expect
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rwa [hval] at hsum
    have hS'_d0 : HasDerivAt S' (r * (r - 1) * π.expect (fun x => (v x) ^ 2)) 0 := by
      unfold S' Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s : ℝ => π.prob x * ((1 + s * v x) ^ (r - 1) * v x))
            (π.prob x * ((r - 1) * (v x) ^ 2)) 0 := by
        intro x _
        have h1 : HasDerivAt (fun s : ℝ => (1 + s * v x) ^ (r - 1))
            (v x * (r - 1) * (1 + 0 * v x) ^ (r - 1 - 1)) 0 :=
          (hlin_d 0 x).rpow_const (Or.inl (by norm_num))
        have h2 := (h1.mul_const (v x)).const_mul (π.prob x)
        have hsimp : π.prob x * (v x * (r - 1) * (1 + 0 * v x) ^ (r - 1 - 1) * v x) =
            π.prob x * ((r - 1) * (v x) ^ 2) := by
          simp only [zero_mul, add_zero, Real.one_rpow, mul_one]; ring
        rwa [hsimp] at h2
      have hsum := (HasDerivAt.fun_sum hterm).const_mul r
      have hval : r * ∑ x : α, π.prob x * ((r - 1) * (v x) ^ 2) =
          r * (r - 1) * ∑ x : α, π.prob x * (v x) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rwa [hval] at hsum
    refine ⟨fun z => r⁻¹ * (S' z / S z), ?_, ?_, ?_, ?_⟩
    · simp [L, powerMean, hr, Law.expect_const]
    · simp [hS'0]
    · intro z hz
      have heq : L =ᶠ[nhds z] fun s => r⁻¹ * Real.log (S s) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
        simp only [L, powerMean, hr, ↓reduceIte, S]
        rw [Real.log_rpow (hS_pos s hs), mul_comm]
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      exact ((hS_d z hz).log (ne_of_gt (hS_pos z hz))).const_mul r⁻¹
    · have hq := (hS'_d0.fun_div (hS_d 0 (by constructor <;> norm_num)) (by rw [hS0]; norm_num)).const_mul r⁻¹
      have hsimp : r⁻¹ * ((r * (r - 1) * π.expect (fun x => (v x) ^ 2) * S 0 - S' 0 * S' 0) / S 0 ^ 2) =
          (r - 1) * π.expect (fun x => (v x) ^ 2) := by
        rw [hS0, hS'0]; field_simp [hr]; ring
      rwa [hsimp] at hq

/-- Lemma 4, Part 1: on any two-point law, validity of `(eq:resample)` requires `ρ ≤ ρ₀`. -/
theorem rare_event_le_rhoZero {p q ε ρ : ℝ} (hqp : q < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hadm : ∀ f : Bool → ℝ, (∀ b, 0 < f b) →
      powerMean (Law.twoPoint ε hε0 hε1) p f ≤
        powerMean (Law.twoPoint ε hε0 hε1) q (resamplingOp (Law.twoPoint ε hε0 hε1) ρ f)) :
    ρ ≤ rhoZero p q := by
  let π := Law.twoPoint ε hε0 hε1
  let v : Bool → ℝ := fun b => if b then 1 - ε else -ε
  have hv_mean : π.expect v = 0 := by
    simp [π, v, Law.expect, Law.twoPoint]; ring
  have hv_var_pos : 0 < π.expect (fun b => (v b) ^ 2) := by
    have hval : π.expect (fun b => (v b) ^ 2) = ε * (1 - ε) := by
      simp [π, v, Law.expect, Law.twoPoint]; ring
    rw [hval]
    exact mul_pos hε0 (sub_pos.mpr hε1)
  have hv_bound : ∀ b, |v b| ≤ 1 := by
    intro b; cases b <;> simp only [v, ↓reduceIte, Bool.false_eq_true, abs_neg]
    · rw [abs_of_pos hε0]; linarith
    · rw [abs_of_pos (sub_pos.mpr hε1)]; linarith
  rcases log_powerMean_perturb_derivs π p v hv_mean hv_bound with ⟨Lp', hLp0, hLp'0, hLp_d, hLp'_d0⟩
  rcases log_powerMean_perturb_derivs π q v hv_mean hv_bound with ⟨Lq', hLq0, hLq'0, hLq_d, hLq'_d0⟩
  let φ : ℝ → ℝ := fun z =>
    Real.log (powerMean π q (fun b => 1 + (ρ * z) * v b)) -
      Real.log (powerMean π p (fun b => 1 + z * v b))
  let φ' : ℝ → ℝ := fun z => ρ * Lq' (ρ * z) - Lp' z
  have hφ_nonneg : ∀ z ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ φ z := by
    intro z hz
    have hf_pos : ∀ b, 0 < 1 + z * v b := by
      intro b
      have habs : |z * v b| < 1 / 2 := by
        rw [abs_mul]
        calc |z| * |v b| ≤ |z| * 1 := mul_le_mul_of_nonneg_left (hv_bound b) (abs_nonneg z)
          _ < 1 / 2 := by linarith [(abs_lt.mpr ⟨hz.1, hz.2⟩ : |z| < 1 / 2)]
      linarith [(abs_lt.mp habs).1]
    have hR : resamplingOp π ρ (fun b => 1 + z * v b) = fun b => 1 + (ρ * z) * v b := by
      ext b
      unfold resamplingOp
      have hm : π.expect (fun x => 1 + z * v x) = 1 := by
        rw [π.expect_add, π.expect_const, π.expect_smul, hv_mean, mul_zero, add_zero]
      rw [hm]; ring
    have hle := hadm (fun b => 1 + z * v b) hf_pos
    rw [hR] at hle
    have hlog := Real.log_le_log (powerMean_pos π p hf_pos) hle
    unfold φ; linarith
  have hφ_d : ∀ z ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt φ (φ' z) z := by
    intro z hz
    have hρz : ρ * z ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      have habs : |ρ * z| < 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hρ0]
        have hz' : |z| < 1 / 2 := abs_lt.mpr ⟨hz.1, hz.2⟩
        calc ρ * |z| ≤ 1 * |z| := mul_le_mul_of_nonneg_right hρ1 (abs_nonneg z)
          _ < 1 / 2 := by linarith
      exact abs_lt.mp habs
    have hlin : HasDerivAt (fun s : ℝ => ρ * s) ρ z := by
      simpa using (hasDerivAt_id z).const_mul ρ
    have h1 : HasDerivAt (fun s => Real.log (powerMean π q (fun b => 1 + (ρ * s) * v b)))
        (Lq' (ρ * z) * ρ) z := by
      simpa only [Function.comp_def] using (hLq_d (ρ * z) hρz).comp z hlin
    have h2 := h1.fun_sub (hLp_d z hz)
    have hsimp : Lq' (ρ * z) * ρ - Lp' z = φ' z := by simp only [φ']; ring
    rwa [hsimp] at h2
  have hφ'_d0 : HasDerivAt φ'
      (((1 - p) - ρ ^ 2 * (1 - q)) * π.expect (fun b => (v b) ^ 2)) 0 := by
    have hlin0 : HasDerivAt (fun s : ℝ => ρ * s) ρ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ρ
    have hLq'_at : HasDerivAt Lq' ((q - 1) * π.expect (fun b => (v b) ^ 2)) (ρ * 0) := by
      simpa only [mul_zero] using hLq'_d0
    have h1 : HasDerivAt (fun s => Lq' (ρ * s))
        (((q - 1) * π.expect (fun b => (v b) ^ 2)) * ρ) 0 := by
      simpa only [Function.comp_def] using hLq'_at.comp (0 : ℝ) hlin0
    have h2 := (h1.const_mul ρ).fun_sub hLp'_d0
    have hsimp : ρ * ((q - 1) * π.expect (fun b => (v b) ^ 2) * ρ) -
        (p - 1) * π.expect (fun b => (v b) ^ 2) =
        ((1 - p) - ρ ^ 2 * (1 - q)) * π.expect (fun b => (v b) ^ 2) := by ring
    rwa [hsimp] at h2
  have hd2 := deriv2_nonneg_of_local_min (f := φ) (f' := φ') (x₀ := 0) (δ := 1 / 2) (by norm_num)
    (by simp only [φ, mul_zero, zero_mul, add_zero]; rw [powerMean_const π q (by norm_num), powerMean_const π p (by norm_num)]; simp)
    (by simp [φ', hLq'0, hLp'0])
    (by intro z hz; exact hφ_nonneg z (by constructor <;> linarith [hz.1, hz.2]))
    (by intro z hz; exact hφ_d z (by constructor <;> linarith [hz.1, hz.2]))
    hφ'_d0
  have hgap : 0 ≤ (1 - p) - ρ ^ 2 * (1 - q) := by
    nlinarith
  have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hqp hp1)
  have hsq : ρ ^ 2 ≤ (1 - p) / (1 - q) := (le_div_iff₀ h1q).mpr (by linarith)
  rw [rhoZero, Real.le_sqrt hρ0 (le_of_lt (div_pos (sub_pos.mpr hp1) h1q))]
  exact hsq

/-- Explicit log-mean for a binary input `(u₁, u₀)` with rare mass `ε`. -/
private noncomputable def binLogMean (r ε u₁ u₀ : ℝ) : ℝ :=
  if r = 0 then ε * Real.log u₁ + (1 - ε) * Real.log u₀
  else r⁻¹ * Real.log (ε * u₁ ^ r + (1 - ε) * u₀ ^ r)

/-- Lemma 4, Part 2: as `ε ↓ 0`, validity of `(eq:resample)` on `twoPoint ε` requires
`ρ ≤ ρ_* + O_{p,q}(ε)`. -/
theorem rare_event_upper {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    ∃ C > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ε (h0 : 0 < ε) (h1 : ε < 1), ε < ε₀ →
        ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
          (∀ f : Bool → ℝ, (∀ b, 0 < f b) →
            powerMean (Law.twoPoint ε h0 h1) p f ≤
              powerMean (Law.twoPoint ε h0 h1) q (resamplingOp (Law.twoPoint ε h0 h1) ρ f)) →
          ρ ≤ rhoStar p q + C * ε := by
  by_cases hconj : IsConjugate p q
  · refine ⟨1, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro ε h0 h1 _ ρ hρ hadm
    have hle := rare_event_le_rhoZero hqp hp1 h0 h1 hρ.1 hρ.2 hadm
    rw [← (rhoStar_eq_rhoZero_iff_conjugate hqp hp1).mpr hconj] at hle
    linarith
  · have hq1 : q < 1 := lt_trans hqp hp1
    rcases exists_unique_contact hqp hp1 hconj with ⟨x, ⟨hx_pos, hx_ne1, hΔ0, _⟩, _⟩
    have hρ_pos : 0 < rhoStar p q := rhoStar_pos hqp hp1
    have hρ_lt1 : rhoStar p q < 1 :=
      lt_of_le_of_lt (rhoStar_le_rhoZero hqp hp1) (rhoZero_pos_lt_one hqp hp1).2
    let ρ₁ : ℝ := (rhoStar p q + 1) / 2
    have hρ1_gt : rhoStar p q < ρ₁ := by simp only [ρ₁]; linarith
    have hρ1_lt1 : ρ₁ < 1 := by simp only [ρ₁]; linarith
    -- Define u₁(ε, ρ) = 1 + ρ(x-1) + ε(1-ρ)(x-1) and u₀(ε, ρ) = 1 + ε(1-ρ)(x-1).
    let u₁ : ℝ → ℝ → ℝ := fun ε ρ => 1 + ρ * (x - 1) + ε * (1 - ρ) * (x - 1)
    let u₀ : ℝ → ℝ → ℝ := fun ε ρ => 1 + ε * (1 - ρ) * (x - 1)
    -- Uniform positive lower bound for 1 + ρ(x-1) on ρ ∈ [ρ_*, ρ₁]:
    let m₁ : ℝ := min 1 ((1 - ρ₁) + ρ₁ * x)
    have hm1_pos : 0 < m₁ := lt_min (by norm_num) (add_pos (sub_pos.mpr hρ1_lt1) (mul_pos (lt_trans hρ_pos hρ1_gt) hx_pos))
    have h1ρx_ge : ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, m₁ ≤ 1 + ρ * (x - 1) := by
      intro ρ hρ
      rcases le_total 1 x with h1x | hx1
      · exact le_trans (min_le_left _ _) (by nlinarith [hρ.1])
      · have hle : (1 - ρ₁) + ρ₁ * x ≤ 1 + ρ * (x - 1) := by nlinarith [hρ.2]
        exact le_trans (min_le_right _ _) hle
    -- Choose δ ∈ (0, 1/2) so that for all ε ∈ [0, δ] and ρ ∈ [ρ_*, ρ₁],
    -- u₁(ε, ρ) ≥ m₁/2, u₀(ε, ρ) ≥ 1/2, and (1 - ε) + ε * x^p ≥ 1/2,
    -- and ε * u₁^q + (1 - ε) * u₀^q > 0!
    let δ : ℝ := min (1 / 4) (min (m₁ / (2 * (|x - 1| + 1))) (1 / (2 * (|x ^ p - 1| + 1))))
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (lt_min (div_pos hm1_pos (by positivity)) (div_pos (by norm_num) (by positivity)))
    have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hu1_pos : ∀ ε ∈ Set.Icc (0 : ℝ) δ, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, m₁ / 2 ≤ u₁ ε ρ := by
      intro ε hε ρ hρ
      have hterm : |ε * (1 - ρ) * (x - 1)| ≤ m₁ / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hε.1, abs_of_nonneg (by linarith [hρ.2])]
        have hε_le : ε ≤ m₁ / (2 * (|x - 1| + 1)) := le_trans hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
        have h1 : ε * (1 - ρ) * |x - 1| ≤ ε * 1 * (|x - 1| + 1) := by
          have h1ρ : 1 - ρ ≤ 1 := by linarith [hρ.1]
          have ha : ε * (1 - ρ) ≤ ε * 1 := mul_le_mul_of_nonneg_left h1ρ hε.1
          have hb : |x - 1| ≤ |x - 1| + 1 := by linarith
          exact mul_le_mul ha hb (abs_nonneg _) (by linarith [hε.1])
        have h2 : ε * (|x - 1| + 1) ≤ m₁ / 2 := by
          calc ε * (|x - 1| + 1) ≤ (m₁ / (2 * (|x - 1| + 1))) * (|x - 1| + 1) :=
                mul_le_mul_of_nonneg_right hε_le (by positivity)
            _ = m₁ / 2 := by field_simp [show |x - 1| + 1 ≠ 0 by positivity]
        linarith
      have h1 := h1ρx_ge ρ hρ
      unfold u₁
      linarith [(abs_le.mp hterm).1]
    have hu0_pos : ∀ ε ∈ Set.Icc (0 : ℝ) δ, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, 1 / 2 ≤ u₀ ε ρ := by
      intro ε hε ρ hρ
      have hterm : |ε * (1 - ρ) * (x - 1)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hε.1, abs_of_nonneg (by linarith [hρ.2])]
        have hε_le : ε ≤ m₁ / (2 * (|x - 1| + 1)) := le_trans hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
        have hm1_le1 : m₁ ≤ 1 := min_le_left _ _
        have h1 : ε * (1 - ρ) * |x - 1| ≤ ε * (|x - 1| + 1) := by
          have h1ρ : 1 - ρ ≤ 1 := by linarith [hρ.1]
          have ha : ε * (1 - ρ) ≤ ε * 1 := mul_le_mul_of_nonneg_left h1ρ hε.1
          have hb : |x - 1| ≤ |x - 1| + 1 := by linarith
          have h := mul_le_mul ha hb (abs_nonneg _) (by linarith [hε.1])
          linarith
        have h2 : ε * (|x - 1| + 1) ≤ m₁ / 2 := by
          calc ε * (|x - 1| + 1) ≤ (m₁ / (2 * (|x - 1| + 1))) * (|x - 1| + 1) :=
                mul_le_mul_of_nonneg_right hε_le (by positivity)
            _ = m₁ / 2 := by field_simp [show |x - 1| + 1 ≠ 0 by positivity]
        linarith
      unfold u₀
      linarith [(abs_le.mp hterm).1]
    have hSp_pos : ∀ ε ∈ Set.Icc (0 : ℝ) δ, 1 / 2 ≤ ε * x ^ p + (1 - ε) * (1 : ℝ) ^ p := by
      intro ε hε
      simp only [Real.one_rpow, mul_one]
      have hε_le : ε ≤ 1 / (2 * (|x ^ p - 1| + 1)) := le_trans hε.2 (le_trans (min_le_right _ _) (min_le_right _ _))
      have hterm : |ε * (x ^ p - 1)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hε.1]
        calc ε * |x ^ p - 1| ≤ ε * (|x ^ p - 1| + 1) := by nlinarith [hε.1]
          _ ≤ (1 / (2 * (|x ^ p - 1| + 1))) * (|x ^ p - 1| + 1) :=
              mul_le_mul_of_nonneg_right hε_le (by positivity)
          _ = 1 / 2 := by field_simp [show |x ^ p - 1| + 1 ≠ 0 by positivity]
      linarith [(abs_le.mp hterm).1]
    have hSq_pos : ∀ ε ∈ Set.Icc (0 : ℝ) δ, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁,
        0 < ε * (u₁ ε ρ) ^ q + (1 - ε) * (u₀ ε ρ) ^ q := by
      intro ε hε ρ hρ
      have h1 : 0 ≤ ε * (u₁ ε ρ) ^ q :=
        mul_nonneg hε.1 (le_of_lt (Real.rpow_pos_of_pos (by linarith [hu1_pos ε hε ρ hρ]) q))
      have h2 : 0 < (1 - ε) * (u₀ ε ρ) ^ q :=
        mul_pos (by linarith [hε.2]) (Real.rpow_pos_of_pos (by linarith [hu0_pos ε hε ρ hρ]) q)
      linarith
    -- Define H(ε, ρ) = binLogMean q ε (u₁ ε ρ) (u₀ ε ρ) - binLogMean p ε x 1.
    let H : ℝ → ℝ → ℝ := fun ε ρ => binLogMean q ε (u₁ ε ρ) (u₀ ε ρ) - binLogMean p ε x 1
    -- Compute ∂_ε H(ε, ρ) explicitly and bound |∂_ε H(ε, ρ) - ∂_ε H(0, ρ)| ≤ M * ε on [0, δ] × [ρ_*, ρ₁]
    -- via its explicit continuous ε-derivative ∂_ε^2 H!
    -- Even simpler: compute exact ∂_ε G_p and ∂_ε G_q and check Lipschitzness via bounded ∂_ε^2!
    let a_lin : ℝ → ℝ := fun ρ => (1 - ρ) * (x - 1)
    let dGp : ℝ → ℝ := fun ε =>
      if p = 0 then Real.log x
      else p⁻¹ * ((x ^ p - 1) / (ε * x ^ p + (1 - ε)))
    let dGq : ℝ → ℝ → ℝ := fun ε ρ =>
      if q = 0 then
        Real.log (u₁ ε ρ) - Real.log (u₀ ε ρ) +
          ε * (a_lin ρ / u₁ ε ρ) + (1 - ε) * (a_lin ρ / u₀ ε ρ)
      else
        q⁻¹ * (((u₁ ε ρ) ^ q - (u₀ ε ρ) ^ q +
            ε * (q * a_lin ρ * (u₁ ε ρ) ^ (q - 1)) +
            (1 - ε) * (q * a_lin ρ * (u₀ ε ρ) ^ (q - 1))) /
          (ε * (u₁ ε ρ) ^ q + (1 - ε) * (u₀ ε ρ) ^ q))
    let dH : ℝ → ℝ → ℝ := fun ε ρ => dGq ε ρ - dGp ε
    have hH0 : ∀ ρ, H 0 ρ = 0 := by
      intro ρ
      by_cases hq0 : q = 0 <;> by_cases hp0 : p = 0 <;>
        simp [H, binLogMean, u₀, hq0, hp0]
    have hdH0 : ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, dH 0 ρ = deltaRho p q ρ x := by
      intro ρ _
      have hu1_0 : u₁ 0 ρ = 1 + ρ * (x - 1) := by simp [u₁]
      have hu0_0 : u₀ 0 ρ = 1 := by simp [u₀]
      have hGq0 : dGq 0 ρ = powerF q (1 + ρ * (x - 1)) + (1 - ρ) * (x - 1) := by
        by_cases hq0 : q = 0
        · simp [dGq, hq0, hu1_0, hu0_0, a_lin, powerF]
        · simp only [dGq, hq0, ↓reduceIte, hu1_0, hu0_0, zero_mul, sub_zero, one_mul,
            Real.one_rpow, zero_add, add_zero, div_one, a_lin, powerF]
          field_simp [hq0]
      have hGp0 : dGp 0 = powerF p x := by
        by_cases hp0 : p = 0
        · simp [dGp, hp0, powerF]
        · simp only [dGp, hp0, ↓reduceIte, zero_mul, sub_zero, zero_add, div_one, powerF]
          ring
      simp only [dH, hGq0, hGp0, deltaRho, psiR]
      ring
    have hH_deriv : ∀ ε ∈ Set.Icc (0 : ℝ) δ, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁,
        HasDerivAt (fun t => H t ρ) (dH ε ρ) ε := by
      intro ε hε ρ hρ
      have hu1_d : HasDerivAt (fun t => u₁ t ρ) (a_lin ρ) ε := by
        unfold u₁ a_lin
        simpa using (hasDerivAt_const ε (1 + ρ * (x - 1))).fun_add
          (((hasDerivAt_id ε).mul_const (1 - ρ)).mul_const (x - 1))
      have hu0_d : HasDerivAt (fun t => u₀ t ρ) (a_lin ρ) ε := by
        unfold u₀ a_lin
        simpa using (hasDerivAt_const ε (1 : ℝ)).fun_add
          (((hasDerivAt_id ε).mul_const (1 - ρ)).mul_const (x - 1))
      have hGp_d : HasDerivAt (fun t => binLogMean p t x 1) (dGp ε) ε := by
        by_cases hp0 : p = 0
        · simp only [binLogMean, dGp, hp0, ↓reduceIte, Real.log_one, mul_zero, add_zero]
          simpa using (hasDerivAt_id ε).mul_const (Real.log x)
        · simp only [binLogMean, dGp, hp0, ↓reduceIte, Real.one_rpow, mul_one]
          have hS : HasDerivAt (fun t : ℝ => t * x ^ p + (1 - t)) (x ^ p - 1) ε := by
            have h1 := (hasDerivAt_id ε).mul_const (x ^ p)
            have h2 := (hasDerivAt_const ε (1 : ℝ)).fun_sub (hasDerivAt_id ε)
            simpa [sub_eq_add_neg] using h1.fun_add h2
          have hSpos : 0 < ε * x ^ p + (1 - ε) := by
            have := hSp_pos ε hε; simp only [Real.one_rpow, mul_one] at this; linarith
          exact (hS.log (ne_of_gt hSpos)).const_mul p⁻¹
      have hGq_d : HasDerivAt (fun t => binLogMean q t (u₁ t ρ) (u₀ t ρ)) (dGq ε ρ) ε := by
        have h1pos : 0 < u₁ ε ρ := by linarith [hu1_pos ε hε ρ hρ]
        have h0pos : 0 < u₀ ε ρ := by linarith [hu0_pos ε hε ρ hρ]
        by_cases hq0 : q = 0
        · simp only [binLogMean, dGq, hq0, ↓reduceIte]
          have hA := (hasDerivAt_id ε).fun_mul (hu1_d.log (ne_of_gt h1pos))
          have hB := ((hasDerivAt_const ε (1 : ℝ)).fun_sub (hasDerivAt_id ε)).fun_mul
            (hu0_d.log (ne_of_gt h0pos))
          have hsum := hA.fun_add hB
          have hsimp : 1 * Real.log (u₁ ε ρ) + ε * (a_lin ρ / u₁ ε ρ) +
              ((0 - 1) * Real.log (u₀ ε ρ) + (1 - ε) * (a_lin ρ / u₀ ε ρ)) =
              Real.log (u₁ ε ρ) - Real.log (u₀ ε ρ) + ε * (a_lin ρ / u₁ ε ρ) +
                (1 - ε) * (a_lin ρ / u₀ ε ρ) := by ring
          simpa only [id_eq, hsimp] using hsum
        · simp only [binLogMean, dGq, hq0, ↓reduceIte]
          have hA := (hasDerivAt_id ε).fun_mul (hu1_d.rpow_const (p := q) (Or.inl (ne_of_gt h1pos)))
          have hB := ((hasDerivAt_const ε (1 : ℝ)).fun_sub (hasDerivAt_id ε)).fun_mul
            (hu0_d.rpow_const (p := q) (Or.inl (ne_of_gt h0pos)))
          have hS := hA.fun_add hB
          have hSpos : 0 < ε * (u₁ ε ρ) ^ q + (1 - ε) * (u₀ ε ρ) ^ q := hSq_pos ε hε ρ hρ
          have hsimp : 1 * (u₁ ε ρ) ^ q + ε * (a_lin ρ * q * (u₁ ε ρ) ^ (q - 1)) +
              ((0 - 1) * (u₀ ε ρ) ^ q + (1 - ε) * (a_lin ρ * q * (u₀ ε ρ) ^ (q - 1))) =
              (u₁ ε ρ) ^ q - (u₀ ε ρ) ^ q + ε * (q * a_lin ρ * (u₁ ε ρ) ^ (q - 1)) +
                (1 - ε) * (q * a_lin ρ * (u₀ ε ρ) ^ (q - 1)) := by ring
          have hS' : HasDerivAt (fun t => t * (u₁ t ρ) ^ q + (1 - t) * (u₀ t ρ) ^ q)
              ((u₁ ε ρ) ^ q - (u₀ ε ρ) ^ q + ε * (q * a_lin ρ * (u₁ ε ρ) ^ (q - 1)) +
                (1 - ε) * (q * a_lin ρ * (u₀ ε ρ) ^ (q - 1))) ε := by
            simpa only [id_eq, hsimp] using hS
          exact (hS'.log (ne_of_gt hSpos)).const_mul q⁻¹
      exact hGq_d.fun_sub hGp_d
    -- Prove a uniform Lipschitz bound |dH ε ρ - dH 0 ρ| ≤ M * ε on [0, δ] × [ρ_*, ρ₁]
    -- by checking dH is C¹ in ε with continuous partial derivative ∂_ε dH on the compact box!
    have hdH_lip : ∃ M ≥ 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁,
        |dH ε ρ - dH 0 ρ| ≤ M * ε := by
      -- For dGp: when p = 0, derivative is 0; when p ≠ 0, dGp' = -p⁻¹ * (x^p - 1)^2 / (ε x^p + 1 - ε)^2.
      -- Bound |dGp ε - dGp 0| ≤ M_p * ε directly (NO derivatives even needed for dGp!):
      have hdGp_lip : ∃ Mp ≥ 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ, |dGp ε - dGp 0| ≤ Mp * ε := by
        by_cases hp0 : p = 0
        · exact ⟨0, le_refl 0, fun ε _ => by simp [dGp, hp0]⟩
        · refine ⟨|p⁻¹| * 2 * (x ^ p - 1) ^ 2, by positivity, fun ε hε => ?_⟩
          have hSpos : 1 / 2 ≤ ε * x ^ p + (1 - ε) := by
            have := hSp_pos ε hε; simpa using this
          have hdiff : dGp ε - dGp 0 =
              (-p⁻¹ * (x ^ p - 1) ^ 2 * ε) / (ε * x ^ p + (1 - ε)) := by
            simp only [dGp, hp0, ↓reduceIte, zero_mul, sub_zero, zero_add, div_one]
            have hne : ε * x ^ p + (1 - ε) ≠ 0 := by linarith
            rw [eq_div_iff hne, sub_mul, mul_assoc, div_mul_cancel₀ _ hne]
            ring
          rw [hdiff, abs_div, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (sq_nonneg (x ^ p - 1)),
            abs_of_nonneg hε.1, abs_of_pos (by linarith : 0 < ε * x ^ p + (1 - ε))]
          rw [div_le_iff₀ (by linarith : 0 < ε * x ^ p + (1 - ε))]
          have hfactor : |p⁻¹| * (x ^ p - 1) ^ 2 * ε ≤ |p⁻¹| * 2 * (x ^ p - 1) ^ 2 * ε * (ε * x ^ p + (1 - ε)) := by
            have hnn : 0 ≤ |p⁻¹| * (x ^ p - 1) ^ 2 * ε :=
              mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hε.1
            have h1 : 1 ≤ 2 * (ε * x ^ p + (1 - ε)) := by linarith
            calc |p⁻¹| * (x ^ p - 1) ^ 2 * ε = (|p⁻¹| * (x ^ p - 1) ^ 2 * ε) * 1 := (mul_one _).symm
              _ ≤ (|p⁻¹| * (x ^ p - 1) ^ 2 * ε) * (2 * (ε * x ^ p + (1 - ε))) :=
                  mul_le_mul_of_nonneg_left h1 hnn
              _ = |p⁻¹| * 2 * (x ^ p - 1) ^ 2 * ε * (ε * x ^ p + (1 - ε)) := by ring
          exact hfactor
      -- For dGq: compute ∂_ε (dGq ε ρ) cleanly as a continuous function of (ε, ρ) on [0, δ] × [ρ_*, ρ₁]!
      have hdGq_lip : ∃ Mq ≥ 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁,
          |dGq ε ρ - dGq 0 ρ| ≤ Mq * ε := by
        let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (rhoStar p q) ρ₁
        have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
        have hcont_u1 : ContinuousOn (fun z : ℝ × ℝ => u₁ z.1 z.2) K := by
          unfold u₁; fun_prop
        have hcont_u0 : ContinuousOn (fun z : ℝ × ℝ => u₀ z.1 z.2) K := by
          unfold u₀; fun_prop
        have hcont_a : ContinuousOn (fun z : ℝ × ℝ => a_lin z.2) K := by
          unfold a_lin; fun_prop
        have hu1_ne : ∀ z ∈ K, u₁ z.1 z.2 ≠ 0 := fun z hz => by linarith [hu1_pos z.1 hz.1 z.2 hz.2]
        have hu0_ne : ∀ z ∈ K, u₀ z.1 z.2 ≠ 0 := fun z hz => by linarith [hu0_pos z.1 hz.1 z.2 hz.2]
        by_cases hq0 : q = 0
        · let d2 : ℝ → ℝ → ℝ := fun ε ρ =>
            2 * (a_lin ρ / u₁ ε ρ) - 2 * (a_lin ρ / u₀ ε ρ) -
              ε * ((a_lin ρ) ^ 2 / (u₁ ε ρ) ^ 2) - (1 - ε) * ((a_lin ρ) ^ 2 / (u₀ ε ρ) ^ 2)
          have hd2_cont : ContinuousOn (fun z : ℝ × ℝ => d2 z.1 z.2) K := by
            unfold d2
            have h1 : ContinuousOn (fun z : ℝ × ℝ => a_lin z.2 / u₁ z.1 z.2) K :=
              hcont_a.div hcont_u1 hu1_ne
            have h2 : ContinuousOn (fun z : ℝ × ℝ => a_lin z.2 / u₀ z.1 z.2) K :=
              hcont_a.div hcont_u0 hu0_ne
            have h3 : ContinuousOn (fun z : ℝ × ℝ => (a_lin z.2) ^ 2 / (u₁ z.1 z.2) ^ 2) K :=
              (hcont_a.pow 2).div (hcont_u1.pow 2) (fun z hz => pow_ne_zero 2 (hu1_ne z hz))
            have h4 : ContinuousOn (fun z : ℝ × ℝ => (a_lin z.2) ^ 2 / (u₀ z.1 z.2) ^ 2) K :=
              (hcont_a.pow 2).div (hcont_u0.pow 2) (fun z hz => pow_ne_zero 2 (hu0_ne z hz))
            exact (((continuousOn_const.mul h1).sub (continuousOn_const.mul h2)).sub
              (continuousOn_fst.mul h3)).sub ((continuousOn_const.sub continuousOn_fst).mul h4)
          rcases hK.exists_bound_of_continuousOn hd2_cont with ⟨Mq, hMq⟩
          refine ⟨max Mq 0, le_max_right _ _, fun ε hε ρ hρ => ?_⟩
          rcases eq_or_lt_of_le hε.1 with rfl | hεpos
          · simp
          · have hd_spec : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt (fun s => dGq s ρ) (d2 t ρ) t := by
              intro t ht
              have htδ : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht.1, le_trans ht.2 hε.2⟩
              have hu1_d : HasDerivAt (fun s => u₁ s ρ) (a_lin ρ) t := by
                unfold u₁ a_lin
                simpa using (hasDerivAt_const t (1 + ρ * (x - 1))).fun_add
                  (((hasDerivAt_id t).mul_const (1 - ρ)).mul_const (x - 1))
              have hu0_d : HasDerivAt (fun s => u₀ s ρ) (a_lin ρ) t := by
                unfold u₀ a_lin
                simpa using (hasDerivAt_const t (1 : ℝ)).fun_add
                  (((hasDerivAt_id t).mul_const (1 - ρ)).mul_const (x - 1))
              have h1ne : u₁ t ρ ≠ 0 := hu1_ne (t, ρ) ⟨htδ, hρ⟩
              have h0ne : u₀ t ρ ≠ 0 := hu0_ne (t, ρ) ⟨htδ, hρ⟩
              have h1 := hu1_d.log h1ne
              have h2 := hu0_d.log h0ne
              have h3 := (hasDerivAt_id t).fun_mul ((hasDerivAt_const t (a_lin ρ)).fun_div hu1_d h1ne)
              have h4 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_mul
                ((hasDerivAt_const t (a_lin ρ)).fun_div hu0_d h0ne)
              have htot := ((h1.fun_sub h2).fun_add h3).fun_add h4
              simp only [dGq, hq0, ↓reduceIte]
              have hsimp : a_lin ρ / u₁ t ρ - a_lin ρ / u₀ t ρ +
                  (1 * (a_lin ρ / u₁ t ρ) + t * ((0 * u₁ t ρ - a_lin ρ * a_lin ρ) / u₁ t ρ ^ 2)) +
                  ((0 - 1) * (a_lin ρ / u₀ t ρ) + (1 - t) * ((0 * u₀ t ρ - a_lin ρ * a_lin ρ) / u₀ t ρ ^ 2)) =
                  d2 t ρ := by
                unfold d2; ring
              simpa only [id_eq, hsimp] using htot
            have hmvt : ∃ ξ ∈ Set.Ioo (0 : ℝ) ε, deriv (fun s => dGq s ρ) ξ = (dGq ε ρ - dGq 0 ρ) / (ε - 0) := by
              apply exists_deriv_eq_slope (fun s => dGq s ρ) hεpos
              · intro t ht; exact (hd_spec t ht).continuousAt.continuousWithinAt
              · intro t ht; exact (hd_spec t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
            rcases hmvt with ⟨ξ, ⟨hξ0, hξε⟩, hslope⟩
            have hξmem : ξ ∈ Set.Icc (0 : ℝ) δ := ⟨le_of_lt hξ0, le_trans (le_of_lt hξε) hε.2⟩
            rw [(hd_spec ξ ⟨le_of_lt hξ0, le_of_lt hξε⟩).deriv, sub_zero] at hslope
            have hbd : |d2 ξ ρ| ≤ max Mq 0 := le_trans (by simpa [Real.norm_eq_abs] using hMq (ξ, ρ) ⟨hξmem, hρ⟩) (le_max_left _ _)
            have heq : dGq ε ρ - dGq 0 ρ = d2 ξ ρ * ε := by
              rw [hslope, div_mul_cancel₀ _ (ne_of_gt hεpos)]
            rw [heq, abs_mul, abs_of_pos hεpos]
            exact mul_le_mul_of_nonneg_right hbd (le_of_lt hεpos)
        · -- Case q ≠ 0: dGq ε ρ = q⁻¹ * (N ε ρ / D ε ρ) where D = ε u₁^q + (1-ε) u₀^q > 0, N = D'.
          let D : ℝ → ℝ → ℝ := fun ε ρ => ε * (u₁ ε ρ) ^ q + (1 - ε) * (u₀ ε ρ) ^ q
          let N : ℝ → ℝ → ℝ := fun ε ρ =>
            (u₁ ε ρ) ^ q - (u₀ ε ρ) ^ q +
              ε * (q * a_lin ρ * (u₁ ε ρ) ^ (q - 1)) +
              (1 - ε) * (q * a_lin ρ * (u₀ ε ρ) ^ (q - 1))
          let N' : ℝ → ℝ → ℝ := fun ε ρ =>
            2 * q * a_lin ρ * (u₁ ε ρ) ^ (q - 1) - 2 * q * a_lin ρ * (u₀ ε ρ) ^ (q - 1) +
              ε * (q * (q - 1) * (a_lin ρ) ^ 2 * (u₁ ε ρ) ^ (q - 2)) +
              (1 - ε) * (q * (q - 1) * (a_lin ρ) ^ 2 * (u₀ ε ρ) ^ (q - 2))
          let d2 : ℝ → ℝ → ℝ := fun ε ρ => q⁻¹ * ((N' ε ρ * D ε ρ - (N ε ρ) ^ 2) / (D ε ρ) ^ 2)
          have hD_pos : ∀ z ∈ K, 0 < D z.1 z.2 := fun z hz => hSq_pos z.1 hz.1 z.2 hz.2
          have hcont_u1_r : ∀ r : ℝ, ContinuousOn (fun z : ℝ × ℝ => (u₁ z.1 z.2) ^ r) K := fun r =>
            fun z hz => ContinuousAt.comp_continuousWithinAt (g := fun y : ℝ => y ^ r)
              (Real.continuousAt_rpow_const (u₁ z.1 z.2) r (Or.inl (hu1_ne z hz))) (hcont_u1 z hz)
          have hcont_u0_r : ∀ r : ℝ, ContinuousOn (fun z : ℝ × ℝ => (u₀ z.1 z.2) ^ r) K := fun r =>
            fun z hz => ContinuousAt.comp_continuousWithinAt (g := fun y : ℝ => y ^ r)
              (Real.continuousAt_rpow_const (u₀ z.1 z.2) r (Or.inl (hu0_ne z hz))) (hcont_u0 z hz)
          have hcont_D : ContinuousOn (fun z : ℝ × ℝ => D z.1 z.2) K :=
            (continuousOn_fst.mul (hcont_u1_r q)).add ((continuousOn_const.sub continuousOn_fst).mul (hcont_u0_r q))
          have hcont_N : ContinuousOn (fun z : ℝ × ℝ => N z.1 z.2) K :=
            (((hcont_u1_r q).sub (hcont_u0_r q)).add
              (continuousOn_fst.mul ((continuousOn_const.mul hcont_a).mul (hcont_u1_r (q - 1))))).add
              ((continuousOn_const.sub continuousOn_fst).mul ((continuousOn_const.mul hcont_a).mul (hcont_u0_r (q - 1))))
          have hcont_N' : ContinuousOn (fun z : ℝ × ℝ => N' z.1 z.2) K :=
            ((((continuousOn_const.mul hcont_a).mul (hcont_u1_r (q - 1))).sub
              ((continuousOn_const.mul hcont_a).mul (hcont_u0_r (q - 1)))).add
              (continuousOn_fst.mul ((continuousOn_const.mul (hcont_a.pow 2)).mul (hcont_u1_r (q - 2))))).add
              ((continuousOn_const.sub continuousOn_fst).mul
                ((continuousOn_const.mul (hcont_a.pow 2)).mul (hcont_u0_r (q - 2))))
          have hd2_cont : ContinuousOn (fun z : ℝ × ℝ => d2 z.1 z.2) K :=
            continuousOn_const.mul (((hcont_N'.mul hcont_D).sub (hcont_N.pow 2)).div
              (hcont_D.pow 2) (fun z hz => pow_ne_zero 2 (ne_of_gt (hD_pos z hz))))
          rcases hK.exists_bound_of_continuousOn hd2_cont with ⟨Mq, hMq⟩
          refine ⟨max Mq 0, le_max_right _ _, fun ε hε ρ hρ => ?_⟩
          rcases eq_or_lt_of_le hε.1 with rfl | hεpos
          · simp
          · have hd_spec : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt (fun s => dGq s ρ) (d2 t ρ) t := by
              intro t ht
              have htδ : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht.1, le_trans ht.2 hε.2⟩
              have hu1_d : HasDerivAt (fun s => u₁ s ρ) (a_lin ρ) t := by
                unfold u₁ a_lin
                simpa using (hasDerivAt_const t (1 + ρ * (x - 1))).fun_add
                  (((hasDerivAt_id t).mul_const (1 - ρ)).mul_const (x - 1))
              have hu0_d : HasDerivAt (fun s => u₀ s ρ) (a_lin ρ) t := by
                unfold u₀ a_lin
                simpa using (hasDerivAt_const t (1 : ℝ)).fun_add
                  (((hasDerivAt_id t).mul_const (1 - ρ)).mul_const (x - 1))
              have h1ne : u₁ t ρ ≠ 0 := hu1_ne (t, ρ) ⟨htδ, hρ⟩
              have h0ne : u₀ t ρ ≠ 0 := hu0_ne (t, ρ) ⟨htδ, hρ⟩
              have hD_d : HasDerivAt (fun s => D s ρ) (N t ρ) t := by
                have hA := (hasDerivAt_id t).fun_mul (hu1_d.rpow_const (p := q) (Or.inl h1ne))
                have hB := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_mul
                  (hu0_d.rpow_const (p := q) (Or.inl h0ne))
                have hsum := hA.fun_add hB
                have hsimp : 1 * (u₁ t ρ) ^ q + t * (a_lin ρ * q * (u₁ t ρ) ^ (q - 1)) +
                    ((0 - 1) * (u₀ t ρ) ^ q + (1 - t) * (a_lin ρ * q * (u₀ t ρ) ^ (q - 1))) =
                    N t ρ := by unfold N; ring
                simpa only [id_eq, hsimp] using hsum
              have hN_d : HasDerivAt (fun s => N s ρ) (N' t ρ) t := by
                have hA := hu1_d.rpow_const (p := q) (Or.inl h1ne)
                have hB := hu0_d.rpow_const (p := q) (Or.inl h0ne)
                have hC := (hasDerivAt_id t).fun_mul
                  ((hu1_d.rpow_const (p := q - 1) (Or.inl h1ne)).const_mul (q * a_lin ρ))
                have hE := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_mul
                  ((hu0_d.rpow_const (p := q - 1) (Or.inl h0ne)).const_mul (q * a_lin ρ))
                have hsum := ((hA.fun_sub hB).fun_add hC).fun_add hE
                have hq2 : q - 1 - 1 = q - 2 := by ring
                have hsimp : a_lin ρ * q * (u₁ t ρ) ^ (q - 1) - a_lin ρ * q * (u₀ t ρ) ^ (q - 1) +
                    (1 * (q * a_lin ρ * (u₁ t ρ) ^ (q - 1)) +
                      t * (q * a_lin ρ * (a_lin ρ * (q - 1) * (u₁ t ρ) ^ (q - 1 - 1)))) +
                    ((0 - 1) * (q * a_lin ρ * (u₀ t ρ) ^ (q - 1)) +
                      (1 - t) * (q * a_lin ρ * (a_lin ρ * (q - 1) * (u₀ t ρ) ^ (q - 1 - 1)))) =
                    N' t ρ := by
                  rw [hq2]; unfold N'; ring
                simpa only [id_eq, hsimp] using hsum
              have hq_d := (hN_d.fun_div hD_d (ne_of_gt (hD_pos (t, ρ) ⟨htδ, hρ⟩))).const_mul q⁻¹
              have hsimp : q⁻¹ * ((N' t ρ * D t ρ - N t ρ * N t ρ) / D t ρ ^ 2) = d2 t ρ := by
                unfold d2; ring
              rw [hsimp] at hq_d
              simpa only [dGq, hq0, ↓reduceIte, N, D] using hq_d
            have hmvt : ∃ ξ ∈ Set.Ioo (0 : ℝ) ε, deriv (fun s => dGq s ρ) ξ = (dGq ε ρ - dGq 0 ρ) / (ε - 0) := by
              apply exists_deriv_eq_slope (fun s => dGq s ρ) hεpos
              · intro t ht; exact (hd_spec t ht).continuousAt.continuousWithinAt
              · intro t ht; exact (hd_spec t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
            rcases hmvt with ⟨ξ, ⟨hξ0, hξε⟩, hslope⟩
            have hξmem : ξ ∈ Set.Icc (0 : ℝ) δ := ⟨le_of_lt hξ0, le_trans (le_of_lt hξε) hε.2⟩
            rw [(hd_spec ξ ⟨le_of_lt hξ0, le_of_lt hξε⟩).deriv, sub_zero] at hslope
            have hbd : |d2 ξ ρ| ≤ max Mq 0 := le_trans (by simpa [Real.norm_eq_abs] using hMq (ξ, ρ) ⟨hξmem, hρ⟩) (le_max_left _ _)
            have heq : dGq ε ρ - dGq 0 ρ = d2 ξ ρ * ε := by
              rw [hslope, div_mul_cancel₀ _ (ne_of_gt hεpos)]
            rw [heq, abs_mul, abs_of_pos hεpos]
            exact mul_le_mul_of_nonneg_right hbd (le_of_lt hεpos)
      rcases hdGp_lip with ⟨Mp, hMp, hbp⟩
      rcases hdGq_lip with ⟨Mq, hMq, hbq⟩
      refine ⟨Mq + Mp, add_nonneg hMq hMp, fun ε hε ρ hρ => ?_⟩
      calc |dH ε ρ - dH 0 ρ| = |(dGq ε ρ - dGq 0 ρ) - (dGp ε - dGp 0)| := by unfold dH; ring_nf
        _ ≤ |dGq ε ρ - dGq 0 ρ| + |dGp ε - dGp 0| := abs_sub _ _
        _ ≤ Mq * ε + Mp * ε := add_le_add (hbq ε hε ρ hρ) (hbp ε hε)
        _ = (Mq + Mp) * ε := by ring
    rcases hdH_lip with ⟨M, hM, hlip⟩
    -- Now bound ∂_ρ Δ_ρ(x) ≤ -κ < 0 uniformly on ρ ∈ [ρ_*, ρ₁]!
    have hslope_ρ : ∃ κ > 0, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁,
        deltaRho p q ρ x ≤ -κ * (ρ - rhoStar p q) := by
      let gρ : ℝ → ℝ := fun ρ => (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1))
      have hg_pos : ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, 0 < gρ ρ := by
        intro ρ hρ
        have hρp : 0 < ρ := lt_of_lt_of_le hρ_pos hρ.1
        have hy : 0 < 1 + ρ * (x - 1) := by linarith [h1ρx_ge ρ hρ]
        rcases lt_or_gt_of_ne hx_ne1 with hlt | hgt
        · have hy1 : 1 + ρ * (x - 1) < 1 := by nlinarith
          have hpow : 1 < (1 + ρ * (x - 1)) ^ (q - 1) := by
            simpa using Real.rpow_lt_rpow_of_neg hy hy1 (sub_neg.mpr hq1)
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · have hy1 : 1 < 1 + ρ * (x - 1) := by nlinarith
          have hpow : (1 + ρ * (x - 1)) ^ (q - 1) < 1 := by
            simpa using Real.rpow_lt_rpow_of_neg (by norm_num) hy1 (sub_neg.mpr hq1)
          exact mul_pos (by linarith) (by linarith)
      have hg_cont : ContinuousOn gρ (Set.Icc (rhoStar p q) ρ₁) := by
        unfold gρ
        refine continuousOn_const.mul (continuousOn_const.sub ?_)
        intro ρ hρ
        have hy : 1 + ρ * (x - 1) ≠ 0 := by linarith [h1ρx_ge ρ hρ]
        have hlin : ContinuousAt (fun r : ℝ => 1 + r * (x - 1)) ρ :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        exact (ContinuousAt.comp (g := fun y : ℝ => y ^ (q - 1))
          (f := fun r : ℝ => 1 + r * (x - 1))
          (Real.continuousAt_rpow_const _ _ (Or.inl hy)) hlin).continuousWithinAt
      rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt hρ1_gt)) hg_cont with
        ⟨ρm, hρm_mem, hρm_min⟩
      refine ⟨gρ ρm, hg_pos ρm hρm_mem, fun ρ hρ => ?_⟩
      rcases eq_or_lt_of_le hρ.1 with rfl | hρgt
      · simp [hΔ0]
      · have hd : ∀ r ∈ Set.Icc (rhoStar p q) ρ, HasDerivAt (fun s => deltaRho p q s x) (-gρ r) r := by
          intro r hr
          have hr' : r ∈ Set.Icc (rhoStar p q) ρ₁ := ⟨hr.1, le_trans hr.2 hρ.2⟩
          have hy : 0 < 1 + r * (x - 1) := by linarith [h1ρx_ge r hr']
          have hlin : HasDerivAt (fun s : ℝ => 1 + s * (x - 1)) (x - 1) r := by
            simpa using (hasDerivAt_const r (1 : ℝ)).fun_add ((hasDerivAt_id r).mul_const (x - 1))
          have hq := (hasDerivAt_psiR q hy).comp r hlin
          have hsub := (hasDerivAt_const r (psiR p x)).fun_sub hq
          have hsimp : 0 - (1 - (1 + r * (x - 1)) ^ (q - 1)) * (x - 1) = -gρ r := by
            unfold gρ; ring
          rwa [hsimp] at hsub
        have hmvt : ∃ ξ ∈ Set.Ioo (rhoStar p q) ρ, deriv (fun s => deltaRho p q s x) ξ =
            (deltaRho p q ρ x - deltaRho p q (rhoStar p q) x) / (ρ - rhoStar p q) := by
          apply exists_deriv_eq_slope (fun s => deltaRho p q s x) hρgt
          · intro r hr; exact (hd r hr).continuousAt.continuousWithinAt
          · intro r hr; exact (hd r ⟨le_of_lt hr.1, le_of_lt hr.2⟩).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨hξl, hξr⟩, hslope⟩
        have hξmem : ξ ∈ Set.Icc (rhoStar p q) ρ₁ := ⟨le_of_lt hξl, le_trans (le_of_lt hξr) hρ.2⟩
        rw [(hd ξ ⟨le_of_lt hξl, le_of_lt hξr⟩).deriv, hΔ0, sub_zero] at hslope
        have hmin : gρ ρm ≤ gρ ξ := hρm_min hξmem
        have hden : 0 < ρ - rhoStar p q := sub_pos.mpr hρgt
        have := mul_le_mul_of_nonneg_right (show -gρ ξ ≤ -gρ ρm by linarith) (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        linarith
    rcases hslope_ρ with ⟨κ, hκ, hΔ_bound⟩
    let C : ℝ := (M + 1) / κ
    have hC_pos : 0 < C := div_pos (by linarith) hκ
    let ε₀ : ℝ := min δ ((ρ₁ - rhoStar p q) / C)
    have hε0_pos : 0 < ε₀ := lt_min hδ_pos (div_pos (sub_pos.mpr hρ1_gt) hC_pos)
    have hε0_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨C, hC_pos, ε₀, ⟨hε0_pos, hε0_lt1⟩, ?_⟩
    intro ε h0 h1 hε_lt ρ hρ hadm
    by_contra hgt
    push Not at hgt
    -- Let ρ' = ρ_* + C * ε < ρ. Then ρ' ∈ [ρ_*, ρ₁] and ρ' must ALSO be admissible!
    let ρ' : ℝ := rhoStar p q + C * ε
    have hρ'_mem : ρ' ∈ Set.Icc (rhoStar p q) ρ₁ := by
      refine ⟨by nlinarith, ?_⟩
      have hε_le : ε ≤ (ρ₁ - rhoStar p q) / C := le_trans (le_of_lt hε_lt) (min_le_right _ _)
      have := (le_div_iff₀ hC_pos).mp hε_le
      simp only [ρ']; linarith
    have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ_pos hρ'_mem.1
    have hρ_pos' : 0 < ρ := lt_trans hρ'_pos hgt
    -- Monotonicity of admissibility: since ρ' < ρ and R_{ρ'/ρ} R_ρ = R_{ρ'}, ρ' is admissible!
    let σ : ℝ := ρ' / ρ
    have hσ0 : 0 ≤ σ := le_of_lt (div_pos hρ'_pos hρ_pos')
    have hσ1 : σ ≤ 1 := le_of_lt ((div_lt_one hρ_pos').mpr hgt)
    let f : Bool → ℝ := fun b => if b then x else 1
    have hf_pos : ∀ b, 0 < f b := fun b => by cases b <;> simp [f, hx_pos]
    let π := Law.twoPoint ε h0 h1
    have hRρ_pos : ∀ b, 0 < resamplingOp π ρ f b := resamplingOp_pos π hρ.1 hρ.2 hf_pos
    have hRσ_ge : powerMean π q (resamplingOp π ρ f) ≤
        powerMean π q (resamplingOp π σ (resamplingOp π ρ f)) := by
      -- R_σ is a stationary stochastic matrix!
      let V : Matrix Bool Bool ℝ := Matrix.of fun a b => (1 - σ) * π.prob b + (if a = b then σ else 0)
      have hVf : V *ᵥ (resamplingOp π ρ f) = resamplingOp π σ (resamplingOp π ρ f) := by
        ext a
        simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have h1 : ∑ b : Bool, (1 - σ) * π.prob b * resamplingOp π ρ f b =
            (1 - σ) * π.expect (resamplingOp π ρ f) := by
          unfold Law.expect
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1]
        unfold resamplingOp
        ring
      rw [← hVf]
      refine powerMean_le_of_stochastic π π V ?_ ?_ ?_ (le_of_lt hq1) hRρ_pos
      · intro a b
        simp only [V, Matrix.of_apply]
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) (π.nonneg b)) hσ0
        · simp only [hab, ↓reduceIte, add_zero]
          exact mul_nonneg (sub_nonneg.mpr hσ1) (π.nonneg b)
      · intro a
        simp only [V, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, π.sum_one, mul_one,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      · intro b
        simp only [V, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have : ∑ a : Bool, π.prob a * ((1 - σ) * π.prob b) = (1 - σ) * π.prob b := by
          calc ∑ a : Bool, π.prob a * ((1 - σ) * π.prob b)
              = (∑ a : Bool, π.prob a) * ((1 - σ) * π.prob b) := by
                  rw [Finset.sum_mul]
            _ = (1 - σ) * π.prob b := by rw [π.sum_one, one_mul]
        rw [this]; ring
    have hcomp : resamplingOp π σ (resamplingOp π ρ f) = resamplingOp π ρ' f := by
      rw [resamplingOp_comp]
      have : σ * ρ = ρ' := div_mul_cancel₀ ρ' (ne_of_gt hρ_pos')
      rw [this]
    rw [hcomp] at hRσ_ge
    have hmean_ge : powerMean π p f ≤ powerMean π q (resamplingOp π ρ' f) :=
      le_trans (hadm f hf_pos) hRσ_ge
    -- Relate log M_q(R_{ρ'} f) - log M_p(f) to H(ε, ρ')!
    have hH_nonneg : 0 ≤ H ε ρ' := by
      have hlog : Real.log (powerMean π p f) ≤ Real.log (powerMean π q (resamplingOp π ρ' f)) :=
        Real.log_le_log (powerMean_pos π p hf_pos) hmean_ge
      have hGp_eq : binLogMean p ε x 1 = Real.log (powerMean π p f) := by
        by_cases hp0 : p = 0
        · simp [binLogMean, powerMean, hp0, π, f, Law.expect, Law.twoPoint]
        · simp only [binLogMean, powerMean, hp0, ↓reduceIte, π, f, Law.expect, Law.twoPoint,
            Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          have hpos : 0 < ε * x ^ p + (1 - ε) * (1 : ℝ) ^ p := by
            have := hSp_pos ε ⟨le_of_lt h0, le_of_lt (lt_of_lt_of_le hε_lt (min_le_left _ _))⟩
            linarith
          rw [Real.log_rpow hpos, mul_comm]
      have hR_vals : resamplingOp π ρ' f true = u₁ ε ρ' ∧ resamplingOp π ρ' f false = u₀ ε ρ' := by
        constructor <;> (simp [resamplingOp, π, f, u₁, u₀, Law.expect, Law.twoPoint]; ring)
      have hGq_eq : binLogMean q ε (u₁ ε ρ') (u₀ ε ρ') =
          Real.log (powerMean π q (resamplingOp π ρ' f)) := by
        have hε_δ : ε ∈ Set.Icc (0 : ℝ) δ := ⟨le_of_lt h0, le_of_lt (lt_of_lt_of_le hε_lt (min_le_left _ _))⟩
        by_cases hq0 : q = 0
        · simp only [binLogMean, powerMean, hq0, ↓reduceIte, Real.log_exp, Law.expect, Fintype.sum_bool]
          rw [hR_vals.1, hR_vals.2]
          simp [π, Law.twoPoint]
        · simp only [binLogMean, powerMean, hq0, ↓reduceIte, Law.expect, Fintype.sum_bool]
          rw [hR_vals.1, hR_vals.2]
          simp only [π, Law.twoPoint, ↓reduceIte, Bool.false_eq_true]
          rw [Real.log_rpow (hSq_pos ε hε_δ ρ' hρ'_mem), mul_comm]
      unfold H; linarith
    -- Now use MVT on t ↦ H(t, ρ') over [0, ε] to show H(ε, ρ') < 0!
    have hε_δ : ε ≤ δ := le_of_lt (lt_of_lt_of_le hε_lt (min_le_left _ _))
    have hmvt : ∃ ξ ∈ Set.Ioo (0 : ℝ) ε, deriv (fun t => H t ρ') ξ = (H ε ρ' - H 0 ρ') / (ε - 0) := by
      apply exists_deriv_eq_slope (fun t => H t ρ') h0
      · intro t ht; exact (hH_deriv t ⟨ht.1, le_trans ht.2 hε_δ⟩ ρ' hρ'_mem).continuousAt.continuousWithinAt
      · intro t ht; exact (hH_deriv t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hε_δ⟩ ρ' hρ'_mem).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨ξ, ⟨hξ0, hξε⟩, hslope⟩
    have hξδ : ξ ∈ Set.Icc (0 : ℝ) δ := ⟨le_of_lt hξ0, le_trans (le_of_lt hξε) hε_δ⟩
    rw [(hH_deriv ξ hξδ ρ' hρ'_mem).deriv, hH0 ρ', sub_zero, sub_zero] at hslope
    have hH_val : H ε ρ' = dH ξ ρ' * ε := by
      rw [hslope, div_mul_cancel₀ _ (ne_of_gt h0)]
    have hdiff_le : dH ξ ρ' ≤ dH 0 ρ' + M * ε := by
      have h1 := (abs_le.mp (hlip ξ hξδ ρ' hρ'_mem)).2
      have h2 : M * ξ ≤ M * ε := mul_le_mul_of_nonneg_left (le_of_lt hξε) hM
      linarith
    have hdH0_le : dH 0 ρ' ≤ -(M + 1) * ε := by
      rw [hdH0 ρ' hρ'_mem]
      have h1 := hΔ_bound ρ' hρ'_mem
      have h2 : ρ' - rhoStar p q = C * ε := by simp only [ρ']; ring
      have h3 : κ * C = M + 1 := by simp only [C]; field_simp [ne_of_gt hκ]
      rw [h2] at h1
      have h4 : -κ * (C * ε) = -(M + 1) * ε := by
        calc -κ * (C * ε) = -(κ * C) * ε := by ring
          _ = -(M + 1) * ε := by rw [h3]
      linarith
    have hH_neg : H ε ρ' < 0 := by
      rw [hH_val]
      have hd_neg : dH ξ ρ' < 0 := by linarith
      exact mul_neg_of_neg_of_pos hd_neg h0
    linarith

end RareEvent

section RankOne

/-- Margin lower bound `F_p(h) - F_q(h) ≥ c₁ * D * min D 1` for `0 < h ≤ 1`, `D = -F_p(h)`. -/
private lemma powerF_diff_margin {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    ∃ c₁ > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      c₁ * (-powerF p h) * min (-powerF p h) 1 ≤ powerF p h - powerF q h := by
  have hq1 : q < 1 := lt_trans hqp hp1
  -- 1. Near h = 1: on [1/2, 1], F_p(h) - F_q(h) ≥ c_near * (1 - h)^2 and -F_p(h) ≤ C_near * (1 - h).
  -- Actually (F_p - F_q)''(t) = (p - 1) t^(p-2) - (q - 1) t^(q-2), at t = 1 equals p - q > 0!
  have hnear1 : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ cA > 0,
      ∀ h ∈ Set.Icc (1 - η) 1,
        cA * (-powerF p h) ^ 2 ≤ powerF p h - powerF q h := by
    have hcont : ContinuousAt (fun t : ℝ => (p - 1) * t ^ (p - 2) - (q - 1) * t ^ (q - 2)) 1 :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl (by norm_num)))).sub
        (continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl (by norm_num))))
    rcases (Metric.continuousAt_iff.mp hcont) ((p - q) / 2) (by linarith) with ⟨δ, hδ, hball⟩
    let η : ℝ := min (δ / 2) (1 / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
    have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hd2_ge : ∀ t ∈ Set.Icc (1 - η) 1, (p - q) / 2 ≤ (p - 1) * t ^ (p - 2) - (q - 1) * t ^ (q - 2) := by
      intro t ht
      have hdist : dist t 1 < δ := by
        rw [Real.dist_eq, abs_lt]
        have : η ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2]
      have hspec := hball hdist
      rw [Real.dist_eq, abs_lt] at hspec
      simp only [Real.one_rpow, mul_one] at hspec
      linarith [hspec.1]
    -- Double MVT: g(h) = F_p(h) - F_q(h) - ((p-q)/4)(1 - h)^2 ≥ 0 on [1 - η, 1].
    let g : ℝ → ℝ := fun h => powerF p h - powerF q h - ((p - q) / 4) * (1 - h) ^ 2
    have hg1 : g 1 = 0 := by simp [g, powerF_one]
    have hg_d : ∀ t ∈ Set.Icc (1 - η) 1,
        HasDerivAt g (t ^ (p - 1) - t ^ (q - 1) + ((p - q) / 2) * (1 - t)) t := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1]
      have h1 := (hasDerivAt_powerF p htpos).fun_sub (hasDerivAt_powerF q htpos)
      have h2 : HasDerivAt (fun s : ℝ => ((p - q) / 4) * (1 - s) ^ 2) (-((p - q) / 2) * (1 - t)) t := by
        have hd := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_pow 2).const_mul ((p - q) / 4)
        have hsimp : (p - q) / 4 * (2 * (1 - t) ^ (2 - 1) * (0 - 1)) = -((p - q) / 2) * (1 - t) := by ring
        simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
      have h3 := h1.fun_sub h2
      have hsimp : t ^ (p - 1) - t ^ (q - 1) - -((p - q) / 2) * (1 - t) =
          t ^ (p - 1) - t ^ (q - 1) + (p - q) / 2 * (1 - t) := by ring
      rwa [hsimp] at h3
    have hg'_d : ∀ t ∈ Set.Icc (1 - η) 1,
        HasDerivAt (fun s => s ^ (p - 1) - s ^ (q - 1) + ((p - q) / 2) * (1 - s))
          ((p - 1) * t ^ (p - 2) - (q - 1) * t ^ (q - 2) - (p - q) / 2) t := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1]
      have h1 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt htpos))).fun_sub
        (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl (ne_of_gt htpos)))
      have h2 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul ((p - q) / 2)
      have h3 := h1.fun_add h2
      have hp2 : p - 1 - 1 = p - 2 := by ring
      have hq2 : q - 1 - 1 = q - 2 := by ring
      have hsimp : (p - 1) * t ^ (p - 1 - 1) - (q - 1) * t ^ (q - 1 - 1) + (p - q) / 2 * (0 - 1) =
          (p - 1) * t ^ (p - 2) - (q - 1) * t ^ (q - 2) - (p - q) / 2 := by rw [hp2, hq2]; ring
      rwa [hsimp] at h3
    have hg'_mono : MonotoneOn (fun s => s ^ (p - 1) - s ^ (q - 1) + ((p - q) / 2) * (1 - s))
        (Set.Icc (1 - η) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (1 - η) 1)
      · intro t ht; exact (hg'_d t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg'_d t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Icc (1 - η) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        rw [(hg'_d t ht').deriv]; linarith [hd2_ge t ht']
    have hg_nonneg : ∀ h ∈ Set.Icc (1 - η) 1, 0 ≤ g h := by
      intro h hh
      rcases eq_or_lt_of_le hh.2 with rfl | hlt
      · simp [hg1]
      · have hmvt : ∃ ξ ∈ Set.Ioo h 1, deriv g ξ = (g 1 - g h) / (1 - h) := by
          apply exists_deriv_eq_slope g hlt
          · intro t ht; exact (hg_d t ⟨le_trans hh.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt
          · intro t ht; exact (hg_d t ⟨le_trans hh.1 (le_of_lt ht.1), le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨hhξ, hξ1⟩, hslope⟩
        have hξmem : ξ ∈ Set.Icc (1 - η) 1 := ⟨le_trans hh.1 (le_of_lt hhξ), le_of_lt hξ1⟩
        rw [(hg_d ξ hξmem).deriv, hg1, zero_sub] at hslope
        have hle := hg'_mono hξmem ⟨by linarith, le_refl 1⟩ (le_of_lt hξ1)
        simp only [Real.one_rpow, sub_self, mul_zero, add_zero] at hle
        have hden : 0 < 1 - h := sub_pos.mpr hlt
        have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        linarith
    -- Upper bound -F_p(h) ≤ (1 - η)^(p - 1) * (1 - h) on [1 - η, 1].
    let K : ℝ := (1 - η) ^ (p - 1)
    have hK_pos : 0 < K := Real.rpow_pos_of_pos (by linarith) _
    have hD_le : ∀ h ∈ Set.Icc (1 - η) 1, -powerF p h ≤ K * (1 - h) := by
      intro h hh
      rcases eq_or_lt_of_le hh.2 with rfl | hlt
      · simp [powerF_one]
      · have hmvt : ∃ ξ ∈ Set.Ioo h 1, deriv (powerF p) ξ = (powerF p 1 - powerF p h) / (1 - h) := by
          apply exists_deriv_eq_slope (powerF p) hlt
          · intro t ht; exact (hasDerivAt_powerF p (by linarith [hh.1, ht.1])).continuousAt.continuousWithinAt
          · intro t ht; exact (hasDerivAt_powerF p (by linarith [hh.1, ht.1])).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨hhξ, _⟩, hslope⟩
        rw [(hasDerivAt_powerF p (by linarith [hh.1])).deriv, powerF_one, zero_sub] at hslope
        have hξle : ξ ^ (p - 1) ≤ K :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hh.1]) (le_of_lt (sub_neg.mpr hp1))
        have hden : 0 < 1 - h := sub_pos.mpr hlt
        have := mul_le_mul_of_nonneg_right hξle (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        exact this
    refine ⟨η, ⟨hη_pos, hη_lt⟩, ((p - q) / 4) / K ^ 2, div_pos (by linarith) (sq_pos_of_pos hK_pos), fun h hh => ?_⟩
    have hD0 : 0 ≤ -powerF p h := by
      have : powerF p h ≤ powerF p 1 := by
        rcases eq_or_lt_of_le hh.2 with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (powerF_strictMono p (show 0 < h by linarith [hh.1, hη_lt]) (show (0 : ℝ) < 1 by norm_num) hlt)
      rw [powerF_one] at this; linarith
    have hsq : (-powerF p h) ^ 2 ≤ K ^ 2 * (1 - h) ^ 2 := by
      have h := hD_le h hh
      nlinarith
    have h1 := hg_nonneg h hh
    unfold g at h1
    have h2 : ((p - q) / 4) / K ^ 2 * (-powerF p h) ^ 2 ≤ ((p - q) / 4) * (1 - h) ^ 2 := by
      calc ((p - q) / 4) / K ^ 2 * (-powerF p h) ^ 2
          ≤ ((p - q) / 4) / K ^ 2 * (K ^ 2 * (1 - h) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (le_of_lt (div_pos (by linarith) (sq_pos_of_pos hK_pos)))
        _ = ((p - q) / 4) * (1 - h) ^ 2 := by field_simp [ne_of_gt hK_pos]
    linarith
  rcases hnear1 with ⟨η, ⟨hη_pos, hη_lt⟩, cA, hcA_pos, hnear1_ok⟩
  -- 2. Near h = 0: ∃ δ ∈ (0, 1 - η), ∃ cB > 0, ∀ h ∈ (0, δ], cB * (-F_p h) * min (-F_p h) 1 ≤ F_p h - F_q h.
  have hnear0 : ∃ δ ∈ Set.Ioo (0 : ℝ) (1 - η), ∃ cB > 0,
      ∀ h ∈ Set.Ioc (0 : ℝ) δ,
        cB * (-powerF p h) * min (-powerF p h) 1 ≤ powerF p h - powerF q h := by
    by_cases hp0 : 0 < p
    · -- For 0 < p < 1: -F_p(h) = (1 - h^p)/p ≤ 1/p, while F_p(h) - F_q(h) ≥ F_p(δ) - F_q(δ) > 0 for all h ≤ δ
      -- (because h ↦ F_p(h) - F_q(h) is decreasing on (0, 1] since its derivative h^(p-1) - h^(q-1) < 0)!
      have hanti : AntitoneOn (fun h => powerF p h - powerF q h) (Set.Ioc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        · intro h hh; exact ((hasDerivAt_powerF p hh.1).fun_sub (hasDerivAt_powerF q hh.1)).continuousAt.continuousWithinAt
        · intro h hh
          rw [interior_Ioc] at hh
          exact ((hasDerivAt_powerF p hh.1).fun_sub (hasDerivAt_powerF q hh.1)).differentiableAt.differentiableWithinAt
        · intro h hh
          rw [interior_Ioc] at hh
          rw [((hasDerivAt_powerF p hh.1).fun_sub (hasDerivAt_powerF q hh.1)).deriv]
          have : h ^ (p - 1) ≤ h ^ (q - 1) :=
            Real.rpow_le_rpow_of_exponent_ge hh.1 (le_of_lt hh.2) (by linarith)
          linarith
      let δ : ℝ := (1 - η) / 2
      have hδ_pos : 0 < δ := by simp only [δ]; linarith
      have hδ_lt1 : δ < 1 := by simp only [δ]; linarith
      have hval_pos : 0 < powerF p δ - powerF q δ :=
        sub_pos.mpr (powerF_strictMono_order hδ_pos (ne_of_lt hδ_lt1) hqp)
      refine ⟨δ, ⟨hδ_pos, by simp only [δ]; linarith⟩, (powerF p δ - powerF q δ) * p, mul_pos hval_pos hp0, fun h hh => ?_⟩
      have hD_le : -powerF p h ≤ 1 / p := by
        simp only [powerF, ne_of_gt hp0, ↓reduceIte]
        have : 0 < h ^ p := Real.rpow_pos_of_pos hh.1 p
        rw [show -((h ^ p - 1) / p) = (1 - h ^ p) / p by ring]
        exact (div_le_div_iff_of_pos_right hp0).mpr (by linarith)
      have hD_nn : 0 ≤ -powerF p h := by
        have : powerF p h ≤ powerF p 1 := le_of_lt (powerF_strictMono p hh.1 (by norm_num) (by linarith [hh.2]))
        rw [powerF_one] at this; linarith
      have hdiff_ge : powerF p δ - powerF q δ ≤ powerF p h - powerF q h :=
        hanti ⟨hh.1, by linarith [hh.2]⟩ ⟨hδ_pos, le_of_lt hδ_lt1⟩ hh.2
      calc (powerF p δ - powerF q δ) * p * (-powerF p h) * min (-powerF p h) 1
          ≤ (powerF p δ - powerF q δ) * p * (1 / p) * 1 := by
            have h1 : (powerF p δ - powerF q δ) * p * (-powerF p h) ≤
                (powerF p δ - powerF q δ) * p * (1 / p) :=
              mul_le_mul_of_nonneg_left hD_le (le_of_lt (mul_pos hval_pos hp0))
            have h2 : 0 ≤ (powerF p δ - powerF q δ) * p * (-powerF p h) :=
              mul_nonneg (le_of_lt (mul_pos hval_pos hp0)) hD_nn
            have h3 : min (-powerF p h) 1 ≤ 1 := min_le_right _ _
            have h4 : 0 ≤ min (-powerF p h) 1 := le_min hD_nn (by norm_num)
            nlinarith
        _ = powerF p δ - powerF q δ := by field_simp [ne_of_gt hp0]
        _ ≤ powerF p h - powerF q h := hdiff_ge
    · -- For p ≤ 0: q < p ≤ 0, so -F_q(h) ≥ 2 * (-F_p(h)) for small h > 0!
      -- Thus F_p(h) - F_q(h) ≥ -F_p(h) ≥ (-F_p(h)) * min (-F_p(h)) 1!
      push Not at hp0
      have hq_neg : q < 0 := lt_of_lt_of_le hqp hp0
      -- Show ∃ δ ∈ (0, 1 - η), ∀ h ∈ (0, δ], 2 * (-F_p h) ≤ -F_q h!
      have hdom : ∃ δ ∈ Set.Ioo (0 : ℝ) (1 - η), ∀ h ∈ Set.Ioc (0 : ℝ) δ,
          2 * (-powerF p h) ≤ -powerF q h := by
        by_cases hpz : p = 0
        · -- p = 0, q < 0: need 2 * (-log h) ≤ (h^q - 1) / (-q), i.e. 2(-q)(-log h) ≤ h^q - 1.
          -- Use exp(u) ≥ 1 + u + u^2 / 2 for u ≥ 0 with u = (-q)(-log h) = q * log h (positive!):
          -- Then h^q = exp(q log h) ≥ 1 + u + u^2 / 2, so h^q - 1 ≥ u^2 / 2 ≥ 2 u whenever u ≥ 4!
          subst hpz
          let δ : ℝ := min ((1 - η) / 2) (Real.exp (-4 / (-q)))
          have hδ_pos : 0 < δ := lt_min (by linarith) (Real.exp_pos _)
          refine ⟨δ, ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, fun h hh => ?_⟩
          have hlog_le : Real.log h ≤ -4 / (-q) := by
            have hle : h ≤ Real.exp (-4 / (-q)) := le_trans hh.2 (min_le_right _ _)
            calc Real.log h ≤ Real.log (Real.exp (-4 / (-q))) := Real.log_le_log hh.1 hle
              _ = -4 / (-q) := Real.log_exp _
          let u : ℝ := (-q) * (-Real.log h)
          have hu_ge : 4 ≤ u := by
            have h1 : 4 / (-q) ≤ -Real.log h := by
              have : -(4 / (-q)) = -4 / (-q) := by ring
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (neg_pos.mpr hq_neg))
            rwa [mul_div_cancel₀ _ (ne_of_gt (neg_pos.mpr hq_neg))] at h2
          have hqpow : h ^ q = Real.exp u := by
            rw [Real.rpow_def_of_pos hh.1]
            congr 1; simp only [u]; ring
          have hexp_ge : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
            have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h
            linarith
          simp only [powerF, ↓reduceIte, ne_of_lt hq_neg]
          rw [show -((h ^ q - 1) / q) = (h ^ q - 1) / (-q) by ring, hqpow]
          rw [le_div_iff₀ (neg_pos.mpr hq_neg)]
          nlinarith [hu_ge, hexp_ge]
        · -- q < p < 0: need 2 * (h^p - 1)/(-p) ≤ (h^q - 1)/(-q).
          -- Note h^q / h^p = h^(q - p) → ∞ as h ↓ 0 since q - p < 0!
          -- Pick δ so small that h^(q - p) ≥ 3 * (-q) / (-p) and h^q ≥ 3!
          have hp_neg : p < 0 := lt_of_le_of_ne hp0 hpz
          let A : ℝ := max 3 (3 * (-q) / (-p))
          have hA_pos : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          let δ : ℝ := min ((1 - η) / 2) (min (A ^ (q - p)⁻¹) (3 ^ q⁻¹))
          have hδ_pos : 0 < δ :=
            lt_min (by linarith) (lt_min (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos (by norm_num) _))
          refine ⟨δ, ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, fun h hh => ?_⟩
          have h1 : A ≤ h ^ (q - p) := by
            have hle : h ≤ A ^ (q - p)⁻¹ := le_trans hh.2 (le_trans (min_le_right _ _) (min_le_left _ _))
            have hpow := Real.rpow_le_rpow_of_nonpos hh.1 hle (le_of_lt (sub_neg.mpr hqp))
            rwa [← Real.rpow_mul (le_of_lt hA_pos), inv_mul_cancel₀ (ne_of_lt (sub_neg.mpr hqp)),
              Real.rpow_one] at hpow
          have h2 : 3 ≤ h ^ q := by
            have hle : h ≤ (3 : ℝ) ^ q⁻¹ := le_trans hh.2 (le_trans (min_le_right _ _) (min_le_right _ _))
            have hpow := Real.rpow_le_rpow_of_nonpos hh.1 hle (le_of_lt hq_neg)
            rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (ne_of_lt hq_neg), Real.rpow_one] at hpow
          have hsplit : h ^ q = h ^ (q - p) * h ^ p := by
            rw [← Real.rpow_add hh.1]; congr 1; ring
          have hratio : 3 * (-q) / (-p) * h ^ p ≤ h ^ q := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) h1)
              (le_of_lt (Real.rpow_pos_of_pos hh.1 p))
          simp only [powerF, ne_of_lt hp_neg, ne_of_lt hq_neg, ↓reduceIte]
          rw [show -((h ^ p - 1) / p) = (h ^ p - 1) / (-p) by ring,
              show -((h ^ q - 1) / q) = (h ^ q - 1) / (-q) by ring]
          have hhp_pos : 0 < h ^ p := Real.rpow_pos_of_pos hh.1 p
          have hmul1 : 2 * (-q) * (h ^ p - 1) ≤ (-p) * (h ^ q - 1) := by
            have hA' : 3 * (-q) * h ^ p ≤ (-p) * h ^ q := by
              have hdiv : 3 * (-q) / (-p) ≤ h ^ q / h ^ p := by
                rw [le_div_iff₀ hhp_pos]; exact hratio
              have h1 := (div_le_iff₀ (neg_pos.mpr hp_neg)).mp hdiv
              have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hhp_pos)
              have h3 : h ^ q / h ^ p * (-p) * h ^ p = (-p) * h ^ q := by
                field_simp [ne_of_gt hhp_pos]
              linarith
            have hhq_ge : 3 * (-p) ≤ (-p) * h ^ q := by nlinarith
            have hstep1 : 2 * (-q) * h ^ p ≤ (2 / 3) * ((-p) * h ^ q) := by linarith
            have hstep2 : -p ≤ (1 / 3) * ((-p) * h ^ q) := by linarith
            nlinarith [neg_pos.mpr hq_neg]
          have hrew : 2 * ((h ^ p - 1) / (-p)) = (2 * (h ^ p - 1)) / (-p) := by ring
          rw [hrew, div_le_div_iff₀ (neg_pos.mpr hp_neg) (neg_pos.mpr hq_neg)]
          linarith
      rcases hdom with ⟨δ, hδ_mem, hdom_ok⟩
      refine ⟨δ, hδ_mem, 1, by norm_num, fun h hh => ?_⟩
      have hD_nn : 0 ≤ -powerF p h := by
        have : powerF p h ≤ powerF p 1 := le_of_lt (powerF_strictMono p hh.1 (by norm_num) (by linarith [hh.2, hδ_mem.2]))
        rw [powerF_one] at this; linarith
      have hmin : min (-powerF p h) 1 ≤ 1 := min_le_right _ _
      have h1 : 1 * (-powerF p h) * min (-powerF p h) 1 ≤ -powerF p h := by nlinarith
      linarith [hdom_ok h hh]
  rcases hnear0 with ⟨δ, ⟨hδ_pos, hδ_lt⟩, cB, hcB_pos, hnear0_ok⟩
  -- 3. Compact middle interval [δ, 1 - η]: F_p(h) - F_q(h) > 0 is continuous, so ≥ m > 0, while D ≤ M!
  have hcont_diff : ContinuousOn (fun h => powerF p h - powerF q h) (Set.Icc δ (1 - η)) := fun h hh =>
    ((hasDerivAt_powerF p (by linarith [hh.1])).fun_sub
      (hasDerivAt_powerF q (by linarith [hh.1]))).continuousAt.continuousWithinAt
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt hδ_lt)) hcont_diff with
    ⟨hm, hm_mem, hm_min⟩
  have hm_pos : 0 < powerF p hm - powerF q hm :=
    sub_pos.mpr (powerF_strictMono_order (by linarith [hm_mem.1]) (by linarith [hm_mem.2]) hqp)
  have hD_mid_max : ∀ h ∈ Set.Icc δ (1 - η), -powerF p h ≤ -powerF p δ := by
    intro h hh
    rcases eq_or_lt_of_le hh.1 with rfl | hlt
    · exact le_refl _
    · linarith [powerF_strictMono p hδ_pos (lt_trans hδ_pos hlt) hlt]
  let cC : ℝ := (powerF p hm - powerF q hm) / (max (-powerF p δ) 1)
  have hcC_pos : 0 < cC := div_pos hm_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  let c₁ : ℝ := min cA (min cB cC)
  refine ⟨c₁, lt_min hcA_pos (lt_min hcB_pos hcC_pos), fun h hh0 hh1 => ?_⟩
  have hD_nn : 0 ≤ -powerF p h := by
    have : powerF p h ≤ powerF p 1 := by
      rcases eq_or_lt_of_le hh1 with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (powerF_strictMono p hh0 (by norm_num) hlt)
    rw [powerF_one] at this; linarith
  have hprod_nn : 0 ≤ (-powerF p h) * min (-powerF p h) 1 :=
    mul_nonneg hD_nn (le_min hD_nn (by norm_num))
  by_cases hlow : h ≤ δ
  · calc c₁ * (-powerF p h) * min (-powerF p h) 1
        = c₁ * ((-powerF p h) * min (-powerF p h) 1) := by ring
      _ ≤ cB * ((-powerF p h) * min (-powerF p h) 1) :=
          mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) hprod_nn
      _ = cB * (-powerF p h) * min (-powerF p h) 1 := by ring
      _ ≤ powerF p h - powerF q h := hnear0_ok h ⟨hh0, hlow⟩
  · by_cases hhi : 1 - η ≤ h
    · have hmin_le : min (-powerF p h) 1 ≤ -powerF p h := min_le_left _ _
      calc c₁ * (-powerF p h) * min (-powerF p h) 1
          = c₁ * ((-powerF p h) * min (-powerF p h) 1) := by ring
        _ ≤ cA * ((-powerF p h) * (-powerF p h)) := by
            have h1 : c₁ ≤ cA := min_le_left _ _
            have h2 : (-powerF p h) * min (-powerF p h) 1 ≤ (-powerF p h) * (-powerF p h) :=
              mul_le_mul_of_nonneg_left hmin_le hD_nn
            nlinarith
        _ = cA * (-powerF p h) ^ 2 := by ring
        _ ≤ powerF p h - powerF q h := hnear1_ok h ⟨hhi, hh1⟩
    · push Not at hlow hhi
      have hmid : h ∈ Set.Icc δ (1 - η) := ⟨le_of_lt hlow, le_of_lt hhi⟩
      have hD_le : -powerF p h ≤ max (-powerF p δ) 1 := le_trans (hD_mid_max h hmid) (le_max_left _ _)
      have hmin_le : min (-powerF p h) 1 ≤ 1 := min_le_right _ _
      calc c₁ * (-powerF p h) * min (-powerF p h) 1
          = c₁ * ((-powerF p h) * min (-powerF p h) 1) := by ring
        _ ≤ cC * ((-powerF p h) * min (-powerF p h) 1) :=
            mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) hprod_nn
        _ ≤ cC * (max (-powerF p δ) 1 * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hcC_pos)
            nlinarith [le_min hD_nn (by norm_num : (0 : ℝ) ≤ 1)]
        _ = powerF p hm - powerF q hm := by
            simp only [cC, mul_one]
            field_simp [show max (-powerF p δ) 1 ≠ 0 by linarith [le_max_right (-powerF p δ) 1]]
        _ ≤ powerF p h - powerF q h := hm_min hmid

/-- Derivative bound `0 ≤ ∂_ρ Ψ_q(1 + ρ(x - 1)) ≤ C * Ψ_p(x)` uniformly for `ρ ∈ [ρ_*, ρ₁]`. -/
private lemma deriv_rho_psiR_le_psiR {p q ρ₁ : ℝ} (hqp : q < p) (hp1 : p < 1)
    (hρ1_gt : rhoStar p q < ρ₁) (hρ1_lt1 : ρ₁ < 1) :
    ∃ C > 0, ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, ∀ x > 0,
      0 ≤ (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) ∧
      (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) ≤ C * psiR p x := by
  have hq1 : q < 1 := lt_trans hqp hp1
  have hρ_pos : 0 < rhoStar p q := rhoStar_pos hqp hp1
  -- Nonnegativity holds everywhere for ρ > 0 and x > 0.
  have hnn : ∀ ρ ∈ Set.Icc (rhoStar p q) ρ₁, ∀ x > 0,
      0 ≤ (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) := by
    intro ρ hρ x hx
    have hρp : 0 < ρ := lt_of_lt_of_le hρ_pos hρ.1
    have hy : 0 < 1 + ρ * (x - 1) := by
      have : 1 + ρ * (x - 1) = (1 - ρ) + ρ * x := by ring
      rw [this]; exact add_pos (by linarith [hρ.2]) (mul_pos hρp hx)
    rcases le_total x 1 with hx1 | h1x
    · have hy1 : 1 + ρ * (x - 1) ≤ 1 := by nlinarith
      have hpow : 1 ≤ (1 + ρ * (x - 1)) ^ (q - 1) := by
        simpa using Real.rpow_le_rpow_of_nonpos hy hy1 (le_of_lt (sub_neg.mpr hq1))
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hy1 : 1 ≤ 1 + ρ * (x - 1) := by nlinarith
      have hpow : (1 + ρ * (x - 1)) ^ (q - 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos (by norm_num) hy1 (le_of_lt (sub_neg.mpr hq1))
      exact mul_nonneg (by linarith) (by linarith)
  -- Region 1: x ∈ (0, 1/2]. Numerator ≤ (1 - ρ₁)^(q - 1), denominator ≥ Ψ_p(1/2) > 0.
  have hhalf_p : 0 < psiR p (1 / 2) := psiR_pos hp1 (by norm_num) (by norm_num)
  let C₁ : ℝ := ((1 - ρ₁) ^ (q - 1) + 1) / psiR p (1 / 2)
  have hC1 : 0 < C₁ := div_pos (by positivity) hhalf_p
  -- Region 2: x ≥ 2. Numerator ≤ x - 1, denominator ≥ c_lin * (x - 1).
  rcases psiR_linear_lower hp1 with ⟨c_lin, hc_lin, hlin⟩
  let C₂ : ℝ := 1 / c_lin
  have hC2 : 0 < C₂ := div_pos (by norm_num) hc_lin
  -- Region 3: x ∈ [1/2, 2]. By MVT on 1 - y^(q-1), |1 - (1 + ρ(x-1))^(q-1)| ≤ (1-q) * (1/2)^(q-2) * |x - 1|,
  -- while Ψ_p(x) ≥ ((1-p) * 2^(p-2) / 2) * (x - 1)^2!
  let c_p : ℝ := (1 - p) * (2 : ℝ) ^ (p - 2) / 2
  let K_q : ℝ := (1 - q) * (1 - ρ₁) ^ (q - 2)
  have hcp : 0 < c_p := by positivity
  have hKq : 0 < K_q := mul_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos (sub_pos.mpr hρ1_lt1) _)
  let C₃ : ℝ := K_q / c_p
  have hC3 : 0 < C₃ := div_pos hKq hcp
  let C : ℝ := max C₁ (max C₂ C₃)
  refine ⟨C, lt_of_lt_of_le hC1 (le_max_left _ _), fun ρ hρ x hx => ⟨hnn ρ hρ x hx, ?_⟩⟩
  have hρp : 0 < ρ := lt_of_lt_of_le hρ_pos hρ.1
  have hρlt1 : ρ < 1 := lt_of_le_of_lt hρ.2 hρ1_lt1
  by_cases hlow : x ≤ 1 / 2
  · have harg : 1 - ρ₁ ≤ 1 + ρ * (x - 1) := by nlinarith [hρ.2]
    have hpow : (1 + ρ * (x - 1)) ^ (q - 1) ≤ (1 - ρ₁) ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hρ1_lt1) harg (le_of_lt (sub_neg.mpr hq1))
    have hnum : (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) ≤ (1 - ρ₁) ^ (q - 1) + 1 := by
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 : 1 - x ≤ 1 := by linarith
      have h3 : (1 + ρ * (x - 1)) ^ (q - 1) - 1 ≤ (1 - ρ₁) ^ (q - 1) := by linarith
      have h4 : (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) = (1 - x) * ((1 + ρ * (x - 1)) ^ (q - 1) - 1) := by ring
      rw [h4]
      have h5 : 0 ≤ (1 + ρ * (x - 1)) ^ (q - 1) - 1 := by
        have hy : 0 < 1 + ρ * (x - 1) := by linarith [sub_pos.mpr hρ1_lt1]
        have hy1 : 1 + ρ * (x - 1) ≤ 1 := by nlinarith
        have := Real.rpow_le_rpow_of_nonpos hy hy1 (le_of_lt (sub_neg.mpr hq1))
        simp at this; linarith
      nlinarith
    have hden : psiR p (1 / 2) ≤ psiR p x :=
      psiR_antitone_Ioc hp1 ⟨hx, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlow
    calc (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1))
        ≤ (1 - ρ₁) ^ (q - 1) + 1 := hnum
      _ = C₁ * psiR p (1 / 2) := by simp only [C₁]; field_simp [ne_of_gt hhalf_p]
      _ ≤ C₁ * psiR p x := mul_le_mul_of_nonneg_left hden (le_of_lt hC1)
      _ ≤ C * psiR p x := mul_le_mul_of_nonneg_right (le_max_left _ _) (psiR_nonneg hp1 hx)
  · by_cases hhi : 2 ≤ x
    · have hy : 1 ≤ 1 + ρ * (x - 1) := by nlinarith
      have hpow_pos : 0 < (1 + ρ * (x - 1)) ^ (q - 1) := Real.rpow_pos_of_pos (by linarith) _
      have hnum : (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) ≤ x - 1 := by nlinarith
      calc (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1))
          ≤ x - 1 := hnum
        _ = C₂ * (c_lin * (x - 1)) := by simp only [C₂]; field_simp [ne_of_gt hc_lin]
        _ ≤ C₂ * psiR p x := mul_le_mul_of_nonneg_left (hlin x hhi) (le_of_lt hC2)
        _ ≤ C * psiR p x := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (psiR_nonneg hp1 hx)
    · push Not at hlow hhi
      have hmid : x ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨le_of_lt hlow, le_of_lt hhi⟩
      have hp_ge := psiR_ge_sq_on_Icc hp1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num) x hmid
      -- Show (x - 1) * (1 - (1 + ρ(x-1))^(q-1)) ≤ K_q * (x - 1)^2 via MVT on y ↦ 1 - y^(q-1) between 1 and 1 + ρ(x-1)!
      have hnum : (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) ≤ K_q * (x - 1) ^ 2 := by
        rcases lt_trichotomy x 1 with hlt | rfl | hgt
        · have hy_ge : 1 - ρ₁ ≤ 1 + ρ * (x - 1) := by nlinarith [hρ.2]
          have hy_lt : 1 + ρ * (x - 1) < 1 := by nlinarith
          have hmvt : ∃ ξ ∈ Set.Ioo (1 + ρ * (x - 1)) 1,
              deriv (fun y : ℝ => 1 - y ^ (q - 1)) ξ =
                ((1 - (1 : ℝ) ^ (q - 1)) - (1 - (1 + ρ * (x - 1)) ^ (q - 1))) /
                  (1 - (1 + ρ * (x - 1))) := by
            apply exists_deriv_eq_slope (fun y : ℝ => 1 - y ^ (q - 1)) hy_lt
            · intro y hy; exact (hasDerivAt_psiR_deriv q (by linarith [hy.1, sub_pos.mpr hρ1_lt1])).continuousAt.continuousWithinAt
            · intro y hy; exact (hasDerivAt_psiR_deriv q (by linarith [hy.1, sub_pos.mpr hρ1_lt1])).differentiableAt.differentiableWithinAt
          rcases hmvt with ⟨ξ, ⟨hξl, _⟩, hslope⟩
          rw [(hasDerivAt_psiR_deriv q (by linarith [sub_pos.mpr hρ1_lt1])).deriv, Real.one_rpow,
            sub_self, zero_sub] at hslope
          have hξ_le : (1 - q) * ξ ^ (q - 2) ≤ K_q :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hρ1_lt1) (by linarith) (by linarith))
              (le_of_lt (sub_pos.mpr hq1))
          have hden : 1 - (1 + ρ * (x - 1)) = ρ * (1 - x) := by ring
          rw [hden] at hslope
          have hmul := mul_le_mul_of_nonneg_right hξ_le (le_of_lt (mul_pos hρp (sub_pos.mpr hlt)))
          rw [hslope, div_mul_cancel₀ _ (ne_of_gt (mul_pos hρp (sub_pos.mpr hlt)))] at hmul
          have h1 : (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) =
              (1 - x) * (-(1 - (1 + ρ * (x - 1)) ^ (q - 1))) := by ring
          rw [h1]
          have h2 : ρ * (1 - x) ≤ 1 - x := by nlinarith
          have h3 : (1 - x) * (-(1 - (1 + ρ * (x - 1)) ^ (q - 1))) ≤ (1 - x) * (K_q * (ρ * (1 - x))) :=
            mul_le_mul_of_nonneg_left hmul (le_of_lt (sub_pos.mpr hlt))
          have h4 : (1 - x) * (K_q * (ρ * (1 - x))) ≤ (1 - x) * (K_q * (1 - x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (le_of_lt hKq)) (le_of_lt (sub_pos.mpr hlt))
          have h5 : (1 - x) * (K_q * (1 - x)) = K_q * (x - 1) ^ 2 := by ring
          linarith
        · simp
        · have hy_gt : 1 < 1 + ρ * (x - 1) := by nlinarith
          have hmvt : ∃ ξ ∈ Set.Ioo 1 (1 + ρ * (x - 1)),
              deriv (fun y : ℝ => 1 - y ^ (q - 1)) ξ =
                ((1 - (1 + ρ * (x - 1)) ^ (q - 1)) - (1 - (1 : ℝ) ^ (q - 1))) /
                  ((1 + ρ * (x - 1)) - 1) := by
            apply exists_deriv_eq_slope (fun y : ℝ => 1 - y ^ (q - 1)) hy_gt
            · intro y hy; exact (hasDerivAt_psiR_deriv q (by linarith [hy.1])).continuousAt.continuousWithinAt
            · intro y hy; exact (hasDerivAt_psiR_deriv q (by linarith [hy.1])).differentiableAt.differentiableWithinAt
          rcases hmvt with ⟨ξ, ⟨h1ξ, _⟩, hslope⟩
          rw [(hasDerivAt_psiR_deriv q (by linarith)).deriv, Real.one_rpow,
            sub_self, sub_zero, add_sub_cancel_left] at hslope
          have hξ_le : (1 - q) * ξ ^ (q - 2) ≤ K_q :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hρ1_lt1) (by linarith [hρ_pos, hρ1_gt]) (by linarith))
              (le_of_lt (sub_pos.mpr hq1))
          have hmul := mul_le_mul_of_nonneg_right hξ_le (le_of_lt (mul_pos hρp (sub_pos.mpr hgt)))
          rw [hslope, div_mul_cancel₀ _ (ne_of_gt (mul_pos hρp (sub_pos.mpr hgt)))] at hmul
          have h2 : ρ * (x - 1) ≤ x - 1 := by nlinarith
          have h3 : (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1)) ≤ (x - 1) * (K_q * (ρ * (x - 1))) :=
            mul_le_mul_of_nonneg_left hmul (le_of_lt (sub_pos.mpr hgt))
          have h4 : (x - 1) * (K_q * (ρ * (x - 1))) ≤ (x - 1) * (K_q * (x - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (le_of_lt hKq)) (le_of_lt (sub_pos.mpr hgt))
          have h5 : (x - 1) * (K_q * (x - 1)) = K_q * (x - 1) ^ 2 := by ring
          linarith
      calc (x - 1) * (1 - (1 + ρ * (x - 1)) ^ (q - 1))
          ≤ K_q * (x - 1) ^ 2 := hnum
        _ = C₃ * (c_p * (x - 1) ^ 2) := by simp only [C₃]; field_simp [ne_of_gt hcp]
        _ ≤ C₃ * psiR p x := mul_le_mul_of_nonneg_left hp_ge (le_of_lt hC3)
        _ ≤ C * psiR p x := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (psiR_nonneg hp1 hx)

/-- Proposition 5 (first half): when `(1 - p)(1 - q) ≠ 1`, there is `c = c(p, q) > 0` such that
`R_{ρ_* + c/n}` satisfies `(eq:resample)` on the uniform `n`-point space for all `n ≥ 2`. -/
theorem rank_one_margin {p q : ℝ} (hqp : q < p) (hp1 : p < 1) (hnc : ¬ IsConjugate p q) :
    ∃ c > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
      let _ : Nonempty (Fin n) := ⟨⟨0, (Nat.le_succ 1).trans hn⟩⟩
      rhoStar p q + c / (n : ℝ) ≤ 1 ∧
      ∀ f : Fin n → ℝ, (∀ i, 0 < f i) →
        powerMean (Law.uniform (Fin n)) p f ≤
          powerMean (Law.uniform (Fin n)) q
            (resamplingOp (Law.uniform (Fin n)) (rhoStar p q + c / (n : ℝ)) f) := by
  have hq1 : q < 1 := lt_trans hqp hp1
  have hρ_pos : 0 < rhoStar p q := rhoStar_pos hqp hp1
  have hρ_lt_ρ0 : rhoStar p q < rhoZero p q :=
    lt_of_le_of_ne (rhoStar_le_rhoZero hqp hp1) (fun h => hnc ((rhoStar_eq_rhoZero_iff_conjugate hqp hp1).mp h))
  have hρ_lt1 : rhoStar p q < 1 := lt_trans hρ_lt_ρ0 (rhoZero_pos_lt_one hqp hp1).2
  have hfeas := rhoStar_mem_feasibleSet (q := q) hp1
  -- 1. Margin c₁ from F_p(h) - F_q(h) ≥ c₁ D min(D, 1).
  rcases powerF_diff_margin hqp hp1 with ⟨c₁, hc1_pos, hdiff_margin⟩
  -- 2. Since Δ_{ρ_*}''(1) > 0, Δ_{ρ_*}(x) ≥ c₂ Ψ_p(x) on [1 - η, 1 + η].
  have hnear1_Δ : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ c₂ > 0,
      ∀ x ∈ Set.Icc (1 - η) (1 + η), c₂ * psiR p x ≤ deltaRho p q (rhoStar p q) x := by
    have hd2_1 : 0 < (1 - p) - (rhoStar p q) ^ 2 * (1 - q) := by
      have hsq : (rhoStar p q) ^ 2 < (rhoZero p q) ^ 2 := by nlinarith
      rw [rhoZero, Real.sq_sqrt (le_of_lt (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)))] at hsq
      have := (lt_div_iff₀ (sub_pos.mpr hq1)).mp hsq
      linarith
    have hcont : ContinuousAt (fun x : ℝ => (1 - p) * x ^ (p - 2) -
        (rhoStar p q) ^ 2 * (1 - q) * (1 + rhoStar p q * (x - 1)) ^ (q - 2)) 1 := by
      have h1 : ContinuousAt (fun x : ℝ => (1 - p) * x ^ (p - 2)) 1 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl (by norm_num)))
      have hlin : ContinuousAt (fun x : ℝ => 1 + rhoStar p q * (x - 1)) 1 :=
        continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
      have h2 : ContinuousAt (fun x : ℝ => (1 + rhoStar p q * (x - 1)) ^ (q - 2)) 1 :=
        ContinuousAt.comp (g := fun y : ℝ => y ^ (q - 2)) (f := fun x : ℝ => 1 + rhoStar p q * (x - 1))
          (Real.continuousAt_rpow_const (1 + rhoStar p q * (1 - 1)) (q - 2) (Or.inl (by norm_num))) hlin
      exact h1.sub (continuousAt_const.mul h2)
    rcases (Metric.continuousAt_iff.mp hcont) (((1 - p) - (rhoStar p q) ^ 2 * (1 - q)) / 2) (by linarith) with
      ⟨δ, hδ, hball⟩
    let η : ℝ := min (δ / 2) (1 / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
    have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let m_Δ : ℝ := ((1 - p) - (rhoStar p q) ^ 2 * (1 - q)) / 2
    have hm_pos : 0 < m_Δ := by simp only [m_Δ]; linarith
    -- Show Δ_{ρ_*}(x) ≥ (m_Δ / 2) * (x - 1)^2 on [1 - η, 1 + η]
    have hΔ_sq : ∀ x ∈ Set.Icc (1 - η) (1 + η), (m_Δ / 2) * (x - 1) ^ 2 ≤ deltaRho p q (rhoStar p q) x := by
      let g : ℝ → ℝ := fun x => deltaRho p q (rhoStar p q) x - (m_Δ / 2) * (x - 1) ^ 2
      have hg1 : g 1 = 0 := by simp [g, deltaRho, psiR_one]
      have hg_d : ∀ y ∈ Set.Icc (1 - η) (1 + η),
          HasDerivAt g (((1 - y ^ (p - 1)) - rhoStar p q * (1 - (1 + rhoStar p q * (y - 1)) ^ (q - 1))) -
            m_Δ * (y - 1)) y := by
        intro y hy
        have h1 := hasDerivAt_deltaRho (p := p) (q := q) (ρ := rhoStar p q) (x := y)
          (le_of_lt hρ_pos) (le_of_lt hρ_lt1) (by linarith [hy.1, hη_lt])
        have h2 : HasDerivAt (fun z : ℝ => (m_Δ / 2) * (z - 1) ^ 2) (m_Δ * (y - 1)) y := by
          have hd := (((hasDerivAt_id y).sub_const 1).fun_pow 2).const_mul (m_Δ / 2)
          have hsimp : m_Δ / 2 * (2 * (y - 1) ^ (2 - 1) * 1) = m_Δ * (y - 1) := by ring
          simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
        exact h1.fun_sub h2
      have hg'_d : ∀ y ∈ Set.Icc (1 - η) (1 + η),
          HasDerivAt (fun z => ((1 - z ^ (p - 1)) - rhoStar p q * (1 - (1 + rhoStar p q * (z - 1)) ^ (q - 1))) -
            m_Δ * (z - 1))
            (((1 - p) * y ^ (p - 2) - (rhoStar p q) ^ 2 * (1 - q) * (1 + rhoStar p q * (y - 1)) ^ (q - 2)) - m_Δ) y := by
        intro y hy
        have h1 := hasDerivAt_deltaRho_deriv (p := p) (q := q) (ρ := rhoStar p q) (x := y)
          (le_of_lt hρ_pos) (le_of_lt hρ_lt1) (by linarith [hy.1, hη_lt])
        have h2 : HasDerivAt (fun z : ℝ => m_Δ * (z - 1)) m_Δ y := by
          simpa using ((hasDerivAt_id y).sub_const 1).const_mul m_Δ
        exact h1.fun_sub h2
      have hg'_mono : MonotoneOn (fun z => ((1 - z ^ (p - 1)) -
            rhoStar p q * (1 - (1 + rhoStar p q * (z - 1)) ^ (q - 1))) - m_Δ * (z - 1))
          (Set.Icc (1 - η) (1 + η)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (1 - η) (1 + η))
        · intro y hy; exact (hg'_d y hy).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          exact (hg'_d y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy' : y ∈ Set.Icc (1 - η) (1 + η) := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
          rw [(hg'_d y hy').deriv]
          have hdist : dist y 1 < δ := by
            rw [Real.dist_eq, abs_lt]
            have : η ≤ δ / 2 := min_le_left _ _
            constructor <;> linarith [hy'.1, hy'.2]
          have hspec := hball hdist
          rw [Real.dist_eq, abs_lt] at hspec
          simp only [sub_self, mul_zero, add_zero, Real.one_rpow, mul_one] at hspec
          simp only [m_Δ]
          linarith [hspec.1]
      intro x hx
      have h1mem : (1 : ℝ) ∈ Set.Icc (1 - η) (1 + η) := ⟨by linarith, by linarith⟩
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · have hmvt : ∃ ξ ∈ Set.Ioo x 1, deriv g ξ = (g 1 - g x) / (1 - x) := by
          apply exists_deriv_eq_slope g hlt
          · intro y hy; exact (hg_d y ⟨le_trans hx.1 hy.1, le_trans hy.2 (by linarith)⟩).continuousAt.continuousWithinAt
          · intro y hy; exact (hg_d y ⟨le_trans hx.1 (le_of_lt hy.1), le_trans (le_of_lt hy.2) (by linarith)⟩).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨hxξ, hξ1⟩, hslope⟩
        have hξmem : ξ ∈ Set.Icc (1 - η) (1 + η) := ⟨le_trans hx.1 (le_of_lt hxξ), by linarith⟩
        rw [(hg_d ξ hξmem).deriv, hg1, zero_sub] at hslope
        have hle := hg'_mono hξmem h1mem (le_of_lt hξ1)
        simp only [Real.one_rpow, sub_self, mul_zero, add_zero] at hle
        have hden : 0 < 1 - x := sub_pos.mpr hlt
        have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        unfold g at this; linarith
      · simp [deltaRho, psiR_one]
      · have hmvt : ∃ ξ ∈ Set.Ioo 1 x, deriv g ξ = (g x - g 1) / (x - 1) := by
          apply exists_deriv_eq_slope g hgt
          · intro y hy; exact (hg_d y ⟨by linarith [hy.1], le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt
          · intro y hy; exact (hg_d y ⟨by linarith [hy.1], le_trans (le_of_lt hy.2) hx.2⟩).differentiableAt.differentiableWithinAt
        rcases hmvt with ⟨ξ, ⟨h1ξ, hξx⟩, hslope⟩
        have hξmem : ξ ∈ Set.Icc (1 - η) (1 + η) := ⟨by linarith, le_trans (le_of_lt hξx) hx.2⟩
        rw [(hg_d ξ hξmem).deriv, hg1, sub_zero] at hslope
        have hge := hg'_mono h1mem hξmem (le_of_lt h1ξ)
        simp only [Real.one_rpow, sub_self, mul_zero, add_zero] at hge
        have hden : 0 < x - 1 := sub_pos.mpr hgt
        have := mul_nonneg hge (le_of_lt hden)
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
        unfold g at this; linarith
    let Cp : ℝ := (1 - p) * (1 - η) ^ (p - 2) / 2
    have hCp : 0 < Cp := div_pos (mul_pos (sub_pos.mpr hp1) (Real.rpow_pos_of_pos (by linarith) _)) (by norm_num)
    refine ⟨η, ⟨hη_pos, hη_lt⟩, (m_Δ / 2) / Cp, div_pos (by linarith) hCp, fun x hx => ?_⟩
    have hpsi_le := psiR_le_sq_on_Icc hp1 (by linarith : 0 < 1 - η) (by linarith) (by linarith) x hx
    calc ((m_Δ / 2) / Cp) * psiR p x
        ≤ ((m_Δ / 2) / Cp) * (Cp * (x - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hpsi_le (le_of_lt (div_pos (by linarith) hCp))
      _ = (m_Δ / 2) * (x - 1) ^ 2 := by field_simp [ne_of_gt hCp]
      _ ≤ deltaRho p q (rhoStar p q) x := hΔ_sq x hx
  rcases hnear1_Δ with ⟨η, ⟨hη_pos, hη_lt⟩, c₂, hc2_pos, hΔ_near⟩
  -- 3. Outside [1 - η, 1 + η], Ψ_p(x) ≥ c₃ > 0.
  let c₃ : ℝ := min (psiR p (1 - η)) (psiR p (1 + η))
  have hc3_pos : 0 < c₃ :=
    lt_min (psiR_pos hp1 (by linarith) (by linarith)) (psiR_pos hp1 (by linarith) (by linarith))
  have hpsi_out : ∀ x > 0, x ∉ Set.Icc (1 - η) (1 + η) → c₃ ≤ psiR p x := by
    intro x hx hout
    by_cases hlt : x < 1 - η
    · exact le_trans (min_le_left _ _) (psiR_antitone_Ioc hp1 ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ (le_of_lt hlt))
    · push Not at hlt
      have hgt : 1 + η < x := by
        by_contra hle; push Not at hle; exact hout ⟨hlt, hle⟩
      have hmvt : ∃ ξ ∈ Set.Ioo (1 + η) x, deriv (psiR p) ξ = (psiR p x - psiR p (1 + η)) / (x - (1 + η)) := by
        apply exists_deriv_eq_slope (psiR p) hgt
        · intro y hy; exact (hasDerivAt_psiR p (by linarith [hy.1])).continuousAt.continuousWithinAt
        · intro y hy; exact (hasDerivAt_psiR p (by linarith [hy.1])).differentiableAt.differentiableWithinAt
      rcases hmvt with ⟨ξ, ⟨hξl, _⟩, hslope⟩
      rw [(hasDerivAt_psiR p (by linarith)).deriv] at hslope
      have hpow : ξ ^ (p - 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith : (1 : ℝ) ≤ ξ) (le_of_lt (sub_neg.mpr hp1))
      have hd : 0 ≤ 1 - ξ ^ (p - 1) := by linarith
      have := mul_nonneg hd (le_of_lt (sub_pos.mpr hgt))
      rw [hslope, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hgt))] at this
      exact le_trans (min_le_right _ _) (by linarith)
  -- 4. Derivative cost C on [ρ_*, ρ₁] with ρ₁ = (ρ_* + 1)/2.
  let ρ₁ : ℝ := (rhoStar p q + 1) / 2
  have hρ1_gt : rhoStar p q < ρ₁ := by simp only [ρ₁]; linarith
  have hρ1_lt1 : ρ₁ < 1 := by simp only [ρ₁]; linarith
  rcases deriv_rho_psiR_le_psiR hqp hp1 hρ1_gt hρ1_lt1 with ⟨C, hC_pos, hderiv_cost⟩
  -- Choose c₄ = min c₂ (c₁ * min c₃ 1), and c = min (c₄ / (2 * C)) (2 * (ρ₁ - ρ_*)).
  let c₄ : ℝ := min c₂ (c₁ * min c₃ 1)
  have hc4_pos : 0 < c₄ := lt_min hc2_pos (mul_pos hc1_pos (lt_min hc3_pos (by norm_num)))
  let c : ℝ := min (c₄ / (2 * C)) (2 * (ρ₁ - rhoStar p q))
  have hc_pos : 0 < c := lt_min (div_pos hc4_pos (by linarith)) (by linarith)
  refine ⟨c, hc_pos, fun n hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := rhoStar p q + c / (n : ℝ)
  have hρ_le_ρ1 : ρ ≤ ρ₁ := by
    have h1 : c / (n : ℝ) ≤ c / 2 := div_le_div_of_nonneg_left (le_of_lt hc_pos) (by norm_num) hn_ge2
    have h2 : c / 2 ≤ ρ₁ - rhoStar p q := by
      have := min_le_right (c₄ / (2 * C)) (2 * (ρ₁ - rhoStar p q))
      linarith
    simp only [ρ]; linarith
  refine ⟨le_trans hρ_le_ρ1 (le_of_lt hρ1_lt1), fun f hf => ?_⟩
  -- Normalize π f = 1!
  let π := Law.uniform (Fin n)
  have hm_pos : 0 < π.expect f := π.expect_pos' hf
  let g : Fin n → ℝ := fun i => (π.expect f)⁻¹ * f i
  have hg_pos : ∀ i, 0 < g i := fun i => mul_pos (inv_pos.mpr hm_pos) (hf i)
  have hg_mean : π.expect g = 1 := by rw [π.expect_smul, inv_mul_cancel₀ (ne_of_gt hm_pos)]
  let h : ℝ := powerMean π p g
  have hh_pos : 0 < h := powerMean_pos π p hg_pos
  have hh_le1 : h ≤ 1 := by
    calc h ≤ π.expect g := powerMean_le_expect π (le_of_lt hp1) hg_pos
      _ = 1 := hg_mean
  let D : ℝ := π.expect (fun i => psiR p (g i))
  have hD_eq : D = -powerF p h := by
    change π.expect (fun i => psiR p (g i)) = -powerF p h
    have h1 : π.expect (fun i => psiR p (g i)) = π.expect g - 1 - π.expect (fun i => powerF p (g i)) := by
      unfold psiR
      rw [π.expect_sub, π.expect_sub, π.expect_const]
    rw [h1, hg_mean, sub_self, zero_sub, ← powerF_powerMean π p hg_pos]
  have hD_nn : 0 ≤ D := π.expect_nonneg fun i => psiR_nonneg hp1 (hg_pos i)
  -- Margin at ρ_*: π F_q(R_{ρ_*} g) - F_q(h) = π Δ_{ρ_*}(g) + F_p(h) - F_q(h) ≥ c₄ * D / n!
  have hmargin : c₄ * D / (n : ℝ) ≤ π.expect (fun i => deltaRho p q (rhoStar p q) (g i)) +
      (powerF p h - powerF q h) := by
    by_cases hall : ∀ i : Fin n, g i ∈ Set.Icc (1 - η) (1 + η)
    · have hfirst : c₂ * D ≤ π.expect (fun i => deltaRho p q (rhoStar p q) (g i)) := by
        unfold D
        rw [← π.expect_smul]
        exact π.expect_mono fun i => hΔ_near (g i) (hall i)
      have hsec : 0 ≤ powerF p h - powerF q h :=
        sub_nonneg.mpr (powerF_mono_order hh_pos (le_of_lt hqp))
      have h1 : c₄ * D / (n : ℝ) ≤ c₄ * D := div_le_self (mul_nonneg (le_of_lt hc4_pos) hD_nn) (by linarith)
      have h2 : c₄ * D ≤ c₂ * D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD_nn
      linarith
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      have hD_ge : c₃ / (n : ℝ) ≤ D := by
        unfold D Law.expect
        have hterm := Finset.single_le_sum
          (f := fun i : Fin n => π.prob i * psiR p (g i))
          (fun i _ => mul_nonneg (π.nonneg i) (psiR_nonneg hp1 (hg_pos i)))
          (Finset.mem_univ i0)
        have hprob : π.prob i0 = (n : ℝ)⁻¹ := by simp [π, Law.uniform]
        rw [hprob] at hterm
        calc c₃ / (n : ℝ) = (n : ℝ)⁻¹ * c₃ := by ring
          _ ≤ (n : ℝ)⁻¹ * psiR p (g i0) := mul_le_mul_of_nonneg_left (hpsi_out (g i0) (hg_pos i0) hi0) (by positivity)
          _ ≤ ∑ i : Fin n, π.prob i * psiR p (g i) := hterm
      have hmin_ge : min c₃ 1 / (n : ℝ) ≤ min D 1 := by
        apply le_min
        · exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hn_pos)) hD_ge
        · have : min c₃ 1 ≤ 1 := min_le_right _ _
          exact (div_le_one hn_pos).mpr (by linarith)
      have hsec := hdiff_margin h hh_pos hh_le1
      rw [← hD_eq] at hsec
      have hfirst : 0 ≤ π.expect (fun i => deltaRho p q (rhoStar p q) (g i)) :=
        π.expect_nonneg fun i => hfeas.2 (g i) (hg_pos i)
      have h3 : c₄ * D / (n : ℝ) ≤ c₁ * D * min D 1 := by
        have hc4_le : c₄ ≤ c₁ * min c₃ 1 := min_le_right _ _
        calc c₄ * D / (n : ℝ) ≤ (c₁ * min c₃ 1) * D / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc4_le hD_nn) (le_of_lt hn_pos)
          _ = c₁ * D * (min c₃ 1 / (n : ℝ)) := by ring
          _ ≤ c₁ * D * min D 1 := mul_le_mul_of_nonneg_left hmin_ge (mul_nonneg (le_of_lt hc1_pos) hD_nn)
      linarith
  -- Step 2: Cost of increasing ρ_* to ρ = ρ_* + c/n is at most C * (c/n) * D!
  have hcost : ∀ i : Fin n,
      psiR q (1 + ρ * (g i - 1)) - psiR q (1 + rhoStar p q * (g i - 1)) ≤
        C * (c / (n : ℝ)) * psiR p (g i) := by
    intro i
    have hρ_gt : rhoStar p q < ρ := by simp only [ρ]; linarith [div_pos hc_pos hn_pos]
    have hd : ∀ r ∈ Set.Icc (rhoStar p q) ρ,
        HasDerivAt (fun s => psiR q (1 + s * (g i - 1)))
          ((g i - 1) * (1 - (1 + r * (g i - 1)) ^ (q - 1))) r := by
      intro r hr
      have hr1 : r < 1 := lt_of_le_of_lt (le_trans hr.2 hρ_le_ρ1) hρ1_lt1
      have hy : 0 < 1 + r * (g i - 1) := by
        have : 1 + r * (g i - 1) = (1 - r) + r * g i := by ring
        rw [this]; exact add_pos (sub_pos.mpr hr1) (mul_pos (lt_of_lt_of_le hρ_pos hr.1) (hg_pos i))
      have hlin : HasDerivAt (fun s : ℝ => 1 + s * (g i - 1)) (g i - 1) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_add ((hasDerivAt_id r).mul_const (g i - 1))
      have hcomp := (hasDerivAt_psiR q hy).comp r hlin
      have hsimp : (1 - (1 + r * (g i - 1)) ^ (q - 1)) * (g i - 1) =
          (g i - 1) * (1 - (1 + r * (g i - 1)) ^ (q - 1)) := by ring
      rwa [hsimp] at hcomp
    have hmvt : ∃ ξ ∈ Set.Ioo (rhoStar p q) ρ,
        deriv (fun s => psiR q (1 + s * (g i - 1))) ξ =
          (psiR q (1 + ρ * (g i - 1)) - psiR q (1 + rhoStar p q * (g i - 1))) / (ρ - rhoStar p q) := by
      apply exists_deriv_eq_slope (fun s => psiR q (1 + s * (g i - 1))) hρ_gt
      · intro r hr; exact (hd r hr).continuousAt.continuousWithinAt
      · intro r hr; exact (hd r ⟨le_of_lt hr.1, le_of_lt hr.2⟩).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨ξ, ⟨hξl, hξr⟩, hslope⟩
    rw [(hd ξ ⟨le_of_lt hξl, le_of_lt hξr⟩).deriv] at hslope
    have hξmem : ξ ∈ Set.Icc (rhoStar p q) ρ₁ := ⟨le_of_lt hξl, le_trans (le_of_lt hξr) hρ_le_ρ1⟩
    have hbd := (hderiv_cost ξ hξmem (g i) (hg_pos i)).2
    have hdiff : ρ - rhoStar p q = c / (n : ℝ) := by simp only [ρ]; ring
    rw [hdiff] at hslope
    have := mul_le_mul_of_nonneg_right hbd (le_of_lt (div_pos hc_pos hn_pos))
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt (div_pos hc_pos hn_pos))] at this
    linarith
  -- Step 3: Combine margin and cost to prove F_q(M_q(R_ρ g)) ≥ F_q(h) = F_q(M_p(g))!
  have hCc : C * c ≤ c₄ := by
    have : c ≤ c₄ / (2 * C) := min_le_left _ _
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 2 * C by linarith)).mp this
    linarith
  have hRg_eq : ∀ i, resamplingOp π ρ g i = 1 + ρ * (g i - 1) := fun i => by
    simp [resamplingOp, hg_mean]
  have hRg_pos : ∀ i, 0 < resamplingOp π ρ g i :=
    resamplingOp_pos π (by linarith [div_pos hc_pos hn_pos]) (le_trans hρ_le_ρ1 (le_of_lt hρ1_lt1)) hg_pos
  have hFq_identity : π.expect (fun i => powerF q (resamplingOp π ρ g i)) - powerF q h =
      π.expect (fun i => deltaRho p q (rhoStar p q) (g i)) + (powerF p h - powerF q h) -
        π.expect (fun i => psiR q (1 + ρ * (g i - 1)) - psiR q (1 + rhoStar p q * (g i - 1))) := by
    have h1 : π.expect (fun i => deltaRho p q (rhoStar p q) (g i)) -
        π.expect (fun i => psiR q (1 + ρ * (g i - 1)) - psiR q (1 + rhoStar p q * (g i - 1))) =
        π.expect (fun i => deltaRho p q ρ (g i)) := by
      rw [← π.expect_sub]
      congr 1; ext i; unfold deltaRho; ring
    have h2 : π.expect (fun i => deltaRho p q ρ (g i)) =
        π.expect (fun i => powerF q (resamplingOp π ρ g i)) - π.expect (fun i => powerF p (g i)) := by
      have hpt : (fun i => deltaRho p q ρ (g i)) =
          fun i => (1 - ρ) * (g i - 1) + (powerF q (resamplingOp π ρ g i) - powerF p (g i)) := by
        ext i; simp only [deltaRho, psiR, hRg_eq]; ring
      rw [hpt, π.expect_add, π.expect_smul, π.expect_sub, hg_mean, π.expect_const, sub_self,
        mul_zero, zero_add, π.expect_sub]
    rw [← powerF_powerMean π p hg_pos] at h2
    linarith
  have hcost_avg : π.expect (fun i => psiR q (1 + ρ * (g i - 1)) - psiR q (1 + rhoStar p q * (g i - 1))) ≤
      c₄ * D / (n : ℝ) := by
    calc π.expect (fun i => psiR q (1 + ρ * (g i - 1)) - psiR q (1 + rhoStar p q * (g i - 1)))
        ≤ π.expect (fun i => C * (c / (n : ℝ)) * psiR p (g i)) := π.expect_mono hcost
      _ = C * (c / (n : ℝ)) * D := by rw [π.expect_smul]
      _ = (C * c) * D / (n : ℝ) := by ring
      _ ≤ c₄ * D / (n : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hD_nn) (le_of_lt hn_pos)
  have hFq_ge : powerF q h ≤ powerF q (powerMean π q (resamplingOp π ρ g)) := by
    rw [powerF_powerMean π q hRg_pos]
    linarith
  have hMg : h ≤ powerMean π q (resamplingOp π ρ g) := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hFq_ge (powerF_strictMono q (powerMean_pos π q hRg_pos) hh_pos hlt)
  have hRscale : resamplingOp π ρ g = fun i => (π.expect f)⁻¹ * resamplingOp π ρ f i := by
    ext i; simp only [resamplingOp, g, π.expect_smul]; ring
  have hMg' : powerMean π p g ≤ powerMean π q (resamplingOp π ρ g) := hMg
  rw [hRscale, powerMean_smul π p (inv_pos.mpr hm_pos) hf,
    powerMean_smul π q (inv_pos.mpr hm_pos)
      (resamplingOp_pos π (by linarith [div_pos hc_pos hn_pos]) (le_trans hρ_le_ρ1 (le_of_lt hρ1_lt1)) hf)] at hMg'
  have := mul_le_mul_of_nonneg_left hMg' (le_of_lt hm_pos)
  simpa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_pos)] using this

/-- Proposition 5 (second half): for nonconjugate orders, `τ - T⁻_{p,q}(I - Π_n) = Θ_{p,q}(1/n)`. -/
theorem rank_one_time_gap {p q : ℝ} (hqp : q < p) (hp1 : p < 1) (hnc : ¬ IsConjugate p q) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
      let _ : Nonempty (Fin n) := ⟨⟨0, (Nat.le_succ 1).trans hn⟩⟩
      let T := (RevGenerator.resamplingGen (Law.uniform (Fin n))).revHyperTime p q
      T ≠ ⊤ ∧ c₁ / (n : ℝ) ≤ tau p q - T.toReal ∧ tau p q - T.toReal ≤ c₂ / (n : ℝ) := by
  have hρ_pos : 0 < rhoStar p q := rhoStar_pos hqp hp1
  have hρ_lt1 : rhoStar p q < 1 :=
    lt_of_le_of_lt (rhoStar_le_rhoZero hqp hp1) (rhoZero_pos_lt_one hqp hp1).2
  have hτ_pos : 0 < tau p q := by
    unfold tau; linarith [Real.log_neg hρ_pos hρ_lt1]
  rcases rank_one_margin hqp hp1 hnc with ⟨c, hc_pos, hmargin⟩
  rcases rare_event_upper hqp hp1 with ⟨C_rare, hCrare_pos, ε₀, ⟨hε0_pos, _⟩, hrare⟩
  let c₁ : ℝ := c
  let c₂ : ℝ := max (C_rare / rhoStar p q) (tau p q * (ε₀⁻¹ + 1))
  refine ⟨c₁, hc_pos, c₂, lt_of_lt_of_le (div_pos hCrare_pos hρ_pos) (le_max_left _ _), fun n hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let π := Law.uniform (Fin n)
  let L := RevGenerator.resamplingGen π
  let T := L.revHyperTime p q
  rcases hmargin n hn with ⟨hρ_le1, hadm_n⟩
  let ρ_n : ℝ := rhoStar p q + c / (n : ℝ)
  have hρn_pos : 0 < ρ_n := by simp only [ρ_n]; positivity
  let t_n : ℝ := -Real.log ρ_n
  have htn_nn : 0 ≤ t_n := by
    unfold t_n
    linarith [Real.log_nonpos (le_of_lt hρn_pos) hρ_le1]
  have hT_le : T ≤ ENNReal.ofReal t_n := by
    apply L.revHyperTime_le_ofReal htn_nn
    intro f hf
    rw [RevGenerator.resamplingGen_heatOp, show -t_n = Real.log ρ_n by simp [t_n],
      Real.exp_log hρn_pos]
    exact hadm_n f hf
  have hT_ne_top : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT_le
  have hT_toReal_le : T.toReal ≤ t_n := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT_le
    rwa [ENNReal.toReal_ofReal htn_nn] at this
  -- Lower bound on τ - T.toReal: τ - t_n = log(ρ_n) - log(ρ_*) ≥ (ρ_n - ρ_*) / ρ_n ≥ ρ_n - ρ_* = c / n!
  have hlow : c₁ / (n : ℝ) ≤ tau p q - T.toReal := by
    have hlog_ge : c / (n : ℝ) ≤ Real.log ρ_n - Real.log (rhoStar p q) := by
      have h1 : 1 - rhoStar p q / ρ_n ≤ Real.log (ρ_n / rhoStar p q) := by
        have := Real.add_one_le_exp (-Real.log (ρ_n / rhoStar p q))
        rw [Real.exp_neg, Real.exp_log (div_pos hρn_pos hρ_pos), inv_div] at this
        linarith
      rw [Real.log_div (ne_of_gt hρn_pos) (ne_of_gt hρ_pos)] at h1
      have h2 : 1 - rhoStar p q / ρ_n = (c / (n : ℝ)) / ρ_n := by
        simp only [ρ_n]; field_simp [ne_of_gt hρn_pos]; ring
      rw [h2] at h1
      have h3 : c / (n : ℝ) ≤ (c / (n : ℝ)) / ρ_n := by
        rw [le_div_iff₀ hρn_pos]
        exact mul_le_of_le_one_right (le_of_lt (div_pos hc_pos hn_pos)) hρ_le1
      linarith
    have : tau p q - t_n = Real.log ρ_n - Real.log (rhoStar p q) := by
      simp only [tau, t_n]; ring
    linarith
  -- Upper bound on τ - T.toReal:
  have hhi : tau p q - T.toReal ≤ c₂ / (n : ℝ) := by
    by_cases hsmall : (n : ℝ)⁻¹ < ε₀
    · -- Test on functions depending only on whether i = 0 (a two-point law with ε = 1/n)!
      have h0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
      have h1 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
      have hT_ge : ENNReal.ofReal (-Real.log (rhoStar p q + C_rare * (n : ℝ)⁻¹)) ≤ T := by
        apply L.ofReal_le_revHyperTime
        intro s hs hadm_s
        -- Restrict hadm_s to indicators of {0} on Fin n!
        have hadm_2 : ∀ g : Bool → ℝ, (∀ b, 0 < g b) →
            powerMean (Law.twoPoint (n : ℝ)⁻¹ h0 h1) p g ≤
              powerMean (Law.twoPoint (n : ℝ)⁻¹ h0 h1) q
                (resamplingOp (Law.twoPoint (n : ℝ)⁻¹ h0 h1) (Real.exp (-s)) g) := by
          intro g hg
          let f : Fin n → ℝ := fun i => g (i.val == 0)
          have hf : ∀ i, 0 < f i := fun i => hg _
          have hexp_eq : ∀ h_b : Bool → ℝ,
              π.expect (fun i => h_b (i.val == 0)) = (Law.twoPoint (n : ℝ)⁻¹ h0 h1).expect h_b := by
            intro h_b
            have hcard0 : (Finset.univ.filter (fun i : Fin n => (i.val == 0) = true)).card = 1 := by
              have : Finset.univ.filter (fun i : Fin n => (i.val == 0) = true) = {⟨0, by omega⟩} := by
                ext i; simp [Fin.ext_iff]
              rw [this, Finset.card_singleton]
            have hcard1 : (Finset.univ.filter (fun i : Fin n => (i.val == 0) = false)).card = n - 1 := by
              have : Finset.univ.filter (fun i : Fin n => (i.val == 0) = false) =
                  Finset.univ.erase ⟨0, by omega⟩ := by
                ext i; simp [Fin.ext_iff]
              rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            unfold Law.expect
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin n => (i.val == 0) = true)]
            have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i.val == 0) = true),
                π.prob i * h_b (i.val == 0) = (n : ℝ)⁻¹ * h_b true := by
              have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i.val == 0) = true),
                  π.prob i * h_b (i.val == 0) =
                  ∑ _i ∈ Finset.univ.filter (fun i : Fin n => (i.val == 0) = true),
                    (n : ℝ)⁻¹ * h_b true := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp only [Finset.mem_filter] at hi
                simp [π, Law.uniform, hi.2]
              rw [hcongr, Finset.sum_const, hcard0, one_smul]
            have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬((i.val == 0) = true)),
                π.prob i * h_b (i.val == 0) = (1 - (n : ℝ)⁻¹) * h_b false := by
              have hsame : Finset.univ.filter (fun i : Fin n => ¬((i.val == 0) = true)) =
                  Finset.univ.filter (fun i : Fin n => (i.val == 0) = false) := by ext i; simp
              rw [hsame]
              have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i.val == 0) = false),
                  π.prob i * h_b (i.val == 0) =
                  ∑ _i ∈ Finset.univ.filter (fun i : Fin n => (i.val == 0) = false),
                    (n : ℝ)⁻¹ * h_b false := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp only [Finset.mem_filter] at hi
                simp [π, Law.uniform, hi.2]
              rw [hcongr, Finset.sum_const, hcard1, nsmul_eq_mul]
              have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              rw [hcast]
              field_simp [ne_of_gt hn_pos]
            rw [hsum1, hsum2]
            simp [Law.twoPoint]
          have hMp : powerMean π p f = powerMean (Law.twoPoint (n : ℝ)⁻¹ h0 h1) p g := by
            by_cases hp0 : p = 0
            · simp only [powerMean, hp0, ↓reduceIte, f]; rw [hexp_eq (fun b => Real.log (g b))]
            · simp only [powerMean, hp0, ↓reduceIte, f]; rw [hexp_eq (fun b => (g b) ^ p)]
          have hR_eq : L.heatOp s f = fun i =>
              resamplingOp (Law.twoPoint (n : ℝ)⁻¹ h0 h1) (Real.exp (-s)) g (i.val == 0) := by
            rw [RevGenerator.resamplingGen_heatOp]
            ext i
            simp only [resamplingOp, f, hexp_eq g]
          have hMq : powerMean π q (L.heatOp s f) =
              powerMean (Law.twoPoint (n : ℝ)⁻¹ h0 h1) q
                (resamplingOp (Law.twoPoint (n : ℝ)⁻¹ h0 h1) (Real.exp (-s)) g) := by
            rw [hR_eq]
            by_cases hq0 : q = 0
            · simp only [powerMean, hq0, ↓reduceIte]
              rw [hexp_eq (fun b => Real.log (resamplingOp (Law.twoPoint (n : ℝ)⁻¹ h0 h1) (Real.exp (-s)) g b))]
            · simp only [powerMean, hq0, ↓reduceIte]
              rw [hexp_eq (fun b => (resamplingOp (Law.twoPoint (n : ℝ)⁻¹ h0 h1) (Real.exp (-s)) g b) ^ q)]
          rw [← hMp, ← hMq]
          exact hadm_s f hf
        have hexp_le := hrare (n : ℝ)⁻¹ h0 h1 hsmall (Real.exp (-s))
          ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩ hadm_2
        have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp] at hlog
        linarith
      have hT_toReal_ge : -Real.log (rhoStar p q + C_rare * (n : ℝ)⁻¹) ≤ T.toReal := by
        have hmono := ENNReal.toReal_mono hT_ne_top hT_ge
        by_cases hnn : 0 ≤ -Real.log (rhoStar p q + C_rare * (n : ℝ)⁻¹)
        · rwa [ENNReal.toReal_ofReal hnn] at hmono
        · push Not at hnn; linarith [ENNReal.toReal_nonneg (a := T)]
      -- Use log(ρ_* + C_rare / n) - log(ρ_*) = log(1 + C_rare / (n ρ_*)) ≤ C_rare / (n ρ_*)!
      have hlog_ub : Real.log (rhoStar p q + C_rare * (n : ℝ)⁻¹) - Real.log (rhoStar p q) ≤
          (C_rare / rhoStar p q) / (n : ℝ) := by
        have hpos : 0 < rhoStar p q + C_rare * (n : ℝ)⁻¹ := by positivity
        rw [← Real.log_div (ne_of_gt hpos) (ne_of_gt hρ_pos)]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hρ_pos)
        have h2 : (rhoStar p q + C_rare * (n : ℝ)⁻¹) / rhoStar p q - 1 =
            (C_rare / rhoStar p q) / (n : ℝ) := by
          field_simp [ne_of_gt hρ_pos, ne_of_gt hn_pos]
          ring
        linarith
      have hc2_ge : C_rare / rhoStar p q ≤ c₂ := le_max_left _ _
      have hdiv : (C_rare / rhoStar p q) / (n : ℝ) ≤ c₂ / (n : ℝ) :=
        div_le_div_of_nonneg_right hc2_ge (le_of_lt hn_pos)
      unfold tau
      linarith
    · -- Large ε = 1/n ≥ ε₀, so n ≤ ε₀⁻¹ and τ - T ≤ τ ≤ τ * (ε₀⁻¹ + 1) / n ≤ c₂ / n!
      push Not at hsmall
      have hn_le : (n : ℝ) ≤ ε₀⁻¹ := by
        have h1 := inv_anti₀ hε0_pos hsmall
        simpa using h1
      have hτ_le : tau p q ≤ c₂ / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hc2_ge : tau p q * (ε₀⁻¹ + 1) ≤ c₂ := le_max_right _ _
        nlinarith [hτ_pos]
      linarith [ENNReal.toReal_nonneg (a := T)]
  exact ⟨hT_ne_top, hlow, hhi⟩

end RankOne

end SliceRevHyper
