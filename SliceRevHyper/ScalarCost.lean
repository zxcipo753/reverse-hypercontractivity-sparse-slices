module

public import SliceRevHyper.Resampling
public import SliceRevHyper.Differential

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section ScalarCostDefinitions

/-- Denominator weight `W_r(x) = (x - 1)(1 - x^{r - 1})` from `(eq:J)`. -/
noncomputable def costW (r x : ℝ) : ℝ :=
  (x - 1) * (1 - x ^ (r - 1))

/-- Scalar power-entropy quotient `J_r(x)` from `(eq:J)`, extended continuously to `x = 1`
by `1 / (2(1 - r))` and to `r = 0` by `(log x)^2 / (2 W_0(x))`. -/
noncomputable def costJ (r x : ℝ) : ℝ :=
  if x = 1 then (((2 : ℕ) : ℝ) * (1 - r))⁻¹
  else if r = 0 then (Real.log x) ^ 2 / (((2 : ℕ) : ℝ) * costW 0 x)
  else psiEntropy (x ^ r) / (r ^ 2 * costW r x)

/-- Limiting scalar power-entropy cost `B(r) = sup_{x > 0} J_r(x)`. -/
noncomputable def scalarCostB (r : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x > 0, v = costJ r x}

/-- Integrated limiting cost `I_{p,q} = ∫_q^p B(r) dr`. -/
noncomputable def integratedCostI (p q : ℝ) : ℝ :=
  ∫ r in q..p, scalarCostB r

end ScalarCostDefinitions

section SmoothIntegralRepresentation

private lemma integral_id_zero_one : ∫ v in (0 : ℝ)..1, (v : ℝ) = 1 / 2 := by
  have hFd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2) v v := fun v _ => by
    have hd := ((hasDerivAt_id v).fun_pow 2).div_const 2
    have hsimp : (2 * v ^ (2 - 1) * 1) / 2 = v := by ring
    simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (continuous_id.intervalIntegrable 0 1)]
  norm_num

private lemma integral_sq_zero_one : ∫ v in (0 : ℝ)..1, (v : ℝ) * v = 1 / 3 := by
  have hFd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (v * v) v := fun v _ => by
    have hd := ((hasDerivAt_id v).fun_pow 3).div_const 3
    have hsimp : (3 * v ^ (3 - 1) * 1) / 3 = v * v := by ring
    simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd ((continuous_id.mul continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma poly_hasDerivAt (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => P.eval z) ((Polynomial.derivative P).eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, map_add] using hp.fun_add hq
  | monomial n a =>
    have h1 : (fun z : ℝ => (Polynomial.monomial n a).eval z) = fun z => a * z ^ n := by
      ext z; exact Polynomial.eval_monomial
    rw [h1, Polynomial.derivative_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, map_zero, Polynomial.eval_zero]
      exact hasDerivAt_const x a
    | succ m =>
      rw [Polynomial.eval_monomial]
      have hd := ((hasDerivAt_id x).fun_pow (m + 1)).const_mul a
      simpa only [id_eq, Nat.cast_succ, Nat.add_sub_cancel, mul_one, mul_assoc] using hd

/-- Exact integral formula `(eq:integral)`:
for `x > 0`, `ψ(x^r) / r^2 = (log x)^2 ∫_0^1 v x^{rv} dv` (with `(log x)^2 / 2` at `r = 0`). -/
theorem psiEntropy_div_sq_eq_integral (r : ℝ) {x : ℝ} (hx : 0 < x) :
    (if r = 0 then (Real.log x) ^ 2 / 2 else psiEntropy (x ^ r) / r ^ 2) =
      (Real.log x) ^ 2 * ∫ v in (0 : ℝ)..1, v * x ^ (r * v) := by
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, zero_mul, Real.rpow_zero, mul_one]
    rw [integral_id_zero_one]; ring
  · simp only [hr, ↓reduceIte]
    by_cases hx1 : x = 1
    · subst hx1; simp [psiEntropy]
    · set s := Real.log x
      have hs : s ≠ 0 := by
        intro h0
        have := congrArg Real.exp h0
        rw [Real.exp_log hx, Real.exp_zero] at this
        exact hx1 this
      have hrs : r * s ≠ 0 := mul_ne_zero hr hs
      let F : ℝ → ℝ := fun v => ((r * s * v - 1) * Real.exp (r * s * v)) / (r * s) ^ 2
      have hFd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (v * x ^ (r * v)) v := by
        intro v _
        have hlin : HasDerivAt (fun w : ℝ => r * s * w - 1) (r * s) v := by
          simpa using ((hasDerivAt_id v).const_mul (r * s)).sub_const 1
        have hexp : HasDerivAt (fun w : ℝ => Real.exp (r * s * w)) (Real.exp (r * s * v) * (r * s)) v := by
          have h1 : HasDerivAt (fun w : ℝ => r * s * w) (r * s) v := by
            simpa using (hasDerivAt_id v).const_mul (r * s)
          simpa [mul_comm] using h1.exp
        have hprod := (hlin.fun_mul hexp).div_const ((r * s) ^ 2)
        have hpow : Real.exp (r * s * v) = x ^ (r * v) := by
          rw [Real.rpow_def_of_pos hx]; congr 1; ring
        have hsimp : (r * s * Real.exp (r * s * v) + (r * s * v - 1) * (Real.exp (r * s * v) * (r * s))) /
            (r * s) ^ 2 = v * x ^ (r * v) := by
          rw [← hpow]; field_simp [hrs]; ring
        rwa [hsimp] at hprod
      have hcont : ContinuousOn (fun v : ℝ => v * x ^ (r * v)) (Set.uIcc 0 1) := by
        intro v _
        have h1 : ContinuousAt (fun w : ℝ => w * x ^ (r * w)) v :=
          continuousAt_id.mul (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id) (Or.inl (ne_of_gt hx)))
        exact h1.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hcont.intervalIntegrable)
      rw [hftc]
      have hxr : Real.exp (r * s) = x ^ r := by
        rw [Real.rpow_def_of_pos hx, mul_comm]
      have hlogxr : Real.log (x ^ r) = r * s := by rw [Real.log_rpow hx]
      simp only [F, mul_one, mul_zero, zero_sub, Real.exp_zero, hxr]
      unfold psiEntropy
      rw [hlogxr]
      field_simp [hr, hs]
      ring

/-- Exact integral formula for `x ^ a - 1`: `x ^ a - 1 = a * log x * ∫_0^1 x ^ (a * u) du`. -/
theorem rpow_sub_one_eq_integral (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ a - 1 = a * Real.log x * ∫ u in (0 : ℝ)..1, x ^ (a * u) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hx1 : x = 1
    · subst hx1; simp
    · set s := Real.log x
      have hs : s ≠ 0 := by
        intro h0
        have := congrArg Real.exp h0
        rw [Real.exp_log hx, Real.exp_zero] at this; exact hx1 this
      have has : a * s ≠ 0 := mul_ne_zero ha hs
      let F : ℝ → ℝ := fun u => Real.exp (a * s * u) / (a * s)
      have hFd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x ^ (a * u)) u := by
        intro u _
        have h1 : HasDerivAt (fun w : ℝ => a * s * w) (a * s) u := by
          simpa using (hasDerivAt_id u).const_mul (a * s)
        have h2 := h1.exp.div_const (a * s)
        have hpow : Real.exp (a * s * u) = x ^ (a * u) := by
          rw [Real.rpow_def_of_pos hx]; congr 1; ring
        have hsimp : Real.exp (a * s * u) * (a * s) / (a * s) = x ^ (a * u) := by
          rw [← hpow]; field_simp [has]
        rwa [hsimp] at h2
      have hcont : ContinuousOn (fun u : ℝ => x ^ (a * u)) (Set.uIcc 0 1) := by
        intro u _
        exact (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
          (Or.inl (ne_of_gt hx))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hcont.intervalIntegrable
      rw [hftc]
      have hxa : Real.exp (a * s) = x ^ a := by rw [Real.rpow_def_of_pos hx, mul_comm]
      simp only [F, mul_one, mul_zero, Real.exp_zero, hxa]
      field_simp [ha, hs]

/-- Exact smooth integral formula for `W_r(x)`:
`W_r(x) = (1 - r) * (log x)^2 * (∫_0^1 x^u du) * (∫_0^1 x^{(r-1)u} du)`. -/
theorem costW_eq_integral (r : ℝ) {x : ℝ} (hx : 0 < x) :
    costW r x = (1 - r) * (Real.log x) ^ 2 *
      (∫ u in (0 : ℝ)..1, x ^ u) * (∫ u in (0 : ℝ)..1, x ^ ((r - 1) * u)) := by
  unfold costW
  have h1 := rpow_sub_one_eq_integral 1 hx
  simp only [Real.rpow_one, one_mul] at h1
  have h2 := rpow_sub_one_eq_integral (r - 1) hx
  have h2' : 1 - x ^ (r - 1) = (1 - r) * Real.log x * ∫ u in (0 : ℝ)..1, x ^ ((r - 1) * u) := by
    linarith
  rw [h1, h2']
  ring

/-- Positivity of `W_r(x)` for `r < 1`, `x > 0`, `x ≠ 1`. -/
theorem costW_pos {r x : ℝ} (hr : r < 1) (hx : 0 < x) (hx1 : x ≠ 1) : 0 < costW r x := by
  unfold costW
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have h1 : 1 < x ^ (r - 1) := by
      have := Real.rpow_lt_rpow_of_neg hx hlt (sub_neg.mpr hr)
      simpa using this
    nlinarith
  · have h1 : x ^ (r - 1) < 1 := by
      have := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1) hgt (sub_neg.mpr hr)
      simpa using this
    nlinarith

/-- Nonnegativity of `W_r(x)` for `r < 1` and `x > 0`. -/
theorem costW_nonneg {r x : ℝ} (hr : r < 1) (hx : 0 < x) : 0 ≤ costW r x := by
  by_cases hx1 : x = 1
  · subst hx1; simp [costW]
  · exact le_of_lt (costW_pos hr hx hx1)

/-- Positivity of `∫_0^1 x^(a*u) du` for any `a : ℝ` and `x > 0`. -/
private lemma integral_rpow_pos (a : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < ∫ u in (0 : ℝ)..1, x ^ (a * u) := by
  have hcont : ContinuousOn (fun u : ℝ => x ^ (a * u)) (Set.Icc 0 1) := by
    intro u _
    exact (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
      (Or.inl (ne_of_gt hx))).continuousWithinAt
  exact intervalIntegral.integral_pos (by norm_num) hcont
    (fun u _ => le_of_lt (Real.rpow_pos_of_pos hx _))
    ⟨0, ⟨le_refl 0, by norm_num⟩, Real.rpow_pos_of_pos hx _⟩

/-- Exact smooth integral formula for `J_r(x)` valid for EVERY `r < 1` and EVERY `x > 0`
(including both `x = 1` and `r = 0` without any branch!). -/
theorem costJ_eq_integral {r x : ℝ} (hr : r < 1) (hx : 0 < x) :
    costJ r x = (∫ v in (0 : ℝ)..1, v * x ^ (r * v)) /
      ((1 - r) * (∫ u in (0 : ℝ)..1, x ^ u) * (∫ u in (0 : ℝ)..1, x ^ ((r - 1) * u))) := by
  by_cases hx1 : x = 1
  · subst hx1
    have hnum : ∫ v in (0 : ℝ)..1, v * (1 : ℝ) ^ (r * v) = 1 / 2 := by
      simp only [Real.one_rpow, mul_one]
      exact integral_id_zero_one
    have hden1 : ∫ u in (0 : ℝ)..1, (1 : ℝ) ^ u = 1 := by simp
    have hden2 : ∫ u in (0 : ℝ)..1, (1 : ℝ) ^ ((r - 1) * u) = 1 := by simp
    simp only [costJ, Nat.cast_ofNat, ↓reduceIte, hnum, hden1, hden2, mul_one]
    have h1r : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
    field_simp [h1r]
  · have hlog_ne : Real.log x ≠ 0 := by
      intro h0
      have := congrArg Real.exp h0
      rw [Real.exp_log hx, Real.exp_zero] at this; exact hx1 this
    have hW := costW_eq_integral r hx
    have hpsi := psiEntropy_div_sq_eq_integral r hx
    have h1r_ne : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
    have hI1_ne : ∫ u in (0 : ℝ)..1, x ^ u ≠ 0 := by
      have := integral_rpow_pos 1 hx; simpa using ne_of_gt this
    have hI2_ne : ∫ u in (0 : ℝ)..1, x ^ ((r - 1) * u) ≠ 0 := ne_of_gt (integral_rpow_pos (r - 1) hx)
    unfold costJ
    simp only [hx1, Nat.cast_ofNat, ↓reduceIte]
    have hlog2_ne : (Real.log x) ^ 2 ≠ 0 := pow_ne_zero 2 hlog_ne
    set I1 : ℝ := ∫ u in (0 : ℝ)..1, x ^ u
    set I2 : ℝ := ∫ u in (0 : ℝ)..1, x ^ ((r - 1) * u)
    set N : ℝ := ∫ v in (0 : ℝ)..1, v * x ^ (r * v)
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte] at hpsi ⊢
      rw [hW]
      have h1 : (Real.log x) ^ 2 / (2 * ((1 - 0) * (Real.log x) ^ 2 * I1 * I2)) =
          ((Real.log x) ^ 2 / 2) / ((1 - 0) * (Real.log x) ^ 2 * I1 * I2) := by ring
      rw [h1, hpsi]
      field_simp [hlog2_ne, hI1_ne, hI2_ne]
    · simp only [hr0, ↓reduceIte] at hpsi ⊢
      have h1 : psiEntropy (x ^ r) / (r ^ 2 * costW r x) = (psiEntropy (x ^ r) / r ^ 2) / costW r x := by
        ring
      rw [h1, hpsi, hW]
      field_simp [hlog2_ne, h1r_ne, hI1_ne, hI2_ne]

/-- Positivity of `J_r(x)` for all `r < 1` and `x > 0`. -/
theorem costJ_pos {r x : ℝ} (hr : r < 1) (hx : 0 < x) : 0 < costJ r x := by
  rw [costJ_eq_integral hr hx]
  have hnum : 0 < ∫ v in (0 : ℝ)..1, v * x ^ (r * v) := by
    have hcont : ContinuousOn (fun v : ℝ => v * x ^ (r * v)) (Set.Icc 0 1) := fun v _ =>
      (continuousAt_id.mul (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
        (Or.inl (ne_of_gt hx)))).continuousWithinAt
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun v hv => mul_nonneg (le_of_lt hv.1) (le_of_lt (Real.rpow_pos_of_pos hx _)))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _)⟩
  have hden1 : 0 < ∫ u in (0 : ℝ)..1, x ^ u := by
    have := integral_rpow_pos 1 hx; simpa using this
  have hden2 : 0 < ∫ u in (0 : ℝ)..1, x ^ ((r - 1) * u) := integral_rpow_pos (r - 1) hx
  exact div_pos hnum (mul_pos (mul_pos (sub_pos.mpr hr) hden1) hden2)

/-- Parametric continuity of `p ↦ ∫_0^1 F(p, v) dv` on a compact box `S`, derived elementarily
from uniform continuity of `F` on `S × [0, 1]`. -/
private lemma continuousOn_param_integral {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (F : (ℝ × ℝ) × ℝ → ℝ) (hF : ContinuousOn F (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..1, F (p, v)) S := by
  have huc := (hS.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith) with ⟨δ, hδ, hmod⟩
  refine ⟨δ, hδ, fun q hq hdist => ?_⟩
  have hint_p : IntervalIntegrable (fun v => F (p, v)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    intro v hv
    have hcomp : ContinuousWithinAt (fun w : ℝ => F (p, w)) (Set.Icc 0 1) v :=
      (hF (p, v) ⟨hp, hv⟩).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun w hw => ⟨hp, hw⟩)
    exact hcomp
  have hint_q : IntervalIntegrable (fun v => F (q, v)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    intro v hv
    exact (hF (q, v) ⟨hq, hv⟩).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun w hw => ⟨hq, hw⟩)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_q hint_p]
  have hbound : ∀ v ∈ Set.uIoc (0 : ℝ) 1, ‖F (q, v) - F (p, v)‖ ≤ ε / 2 := by
    intro v hv
    rw [Set.uIoc_of_le (by norm_num)] at hv
    have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hv.1, hv.2⟩
    have hdp : dist (q, v) (p, v) < δ := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hdist hδ
    have h := hmod (q, v) ⟨hq, hv'⟩ (p, v) ⟨hp, hv'⟩ hdp
    rw [Real.dist_eq] at h
    simpa [Real.norm_eq_abs] using le_of_lt h
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  linarith

/-- Joint continuity of `(r, x) ↦ J_r(x)` on `(-∞, 1) × (0, ∞)`. -/
theorem continuousOn_costJ :
    ContinuousOn (fun p : ℝ × ℝ => costJ p.1 p.2) (Set.Iio (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  intro ⟨r₀, x₀⟩ ⟨hr₀, hx₀⟩
  change r₀ < 1 at hr₀
  change 0 < x₀ at hx₀
  -- Work on a compact neighborhood [r₀ - δr, r₀ + δr] × [x₀ / 2, 2 x₀] ⊂ (-∞, 1) × (0, ∞)!
  let δr : ℝ := (1 - r₀) / 2
  have hδr : 0 < δr := by dsimp only [δr]; linarith
  let S : Set (ℝ × ℝ) := Set.Icc (r₀ - δr) (r₀ + δr) ×ˢ Set.Icc (x₀ / 2) (2 * x₀)
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_nhds : S ∈ nhds (r₀, x₀) := by
    have h1 : Set.Icc (r₀ - δr) (r₀ + δr) ∈ nhds r₀ := Icc_mem_nhds (by linarith) (by linarith)
    have h2 : Set.Icc (x₀ / 2) (2 * x₀) ∈ nhds x₀ := Icc_mem_nhds (by linarith) (by linarith)
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod h1 h2
  have hS_sub : S ⊆ Set.Iio (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := fun ⟨r, x⟩ ⟨hr, hx⟩ =>
    ⟨by dsimp only [δr] at hr; change r < 1; linarith [hr.2], by change 0 < x; linarith [hx.1]⟩
  have hnum_cont : ContinuousOn (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..1, v * p.2 ^ (p.1 * v)) S := by
    refine continuousOn_param_integral hS_comp (fun q => q.2 * q.1.2 ^ (q.1.1 * q.2)) ?_
    intro ⟨⟨r, x⟩, v⟩ ⟨hSmem, _⟩
    have hx_pos : 0 < x := (hS_sub hSmem).2
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.2) ((r, x), v) :=
      continuous_snd.continuousAt.comp continuous_fst.continuousAt
    have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.1 * q.2) ((r, x), v) :=
      (continuous_fst.continuousAt.comp continuous_fst.continuousAt).mul continuous_snd.continuousAt
    exact (continuous_snd.continuousAt.mul (h1.rpow h2 (Or.inl (ne_of_gt hx_pos)))).continuousWithinAt
  have hI1_cont : ContinuousOn (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..1, p.2 ^ u) S := by
    refine continuousOn_param_integral hS_comp (fun q => q.1.2 ^ q.2) ?_
    intro ⟨⟨r, x⟩, u⟩ ⟨hSmem, _⟩
    have hx_pos : 0 < x := (hS_sub hSmem).2
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.2) ((r, x), u) :=
      continuous_snd.continuousAt.comp continuous_fst.continuousAt
    exact (h1.rpow continuous_snd.continuousAt (Or.inl (ne_of_gt hx_pos))).continuousWithinAt
  have hI2_cont : ContinuousOn (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..1, p.2 ^ ((p.1 - 1) * u)) S := by
    refine continuousOn_param_integral hS_comp (fun q => q.1.2 ^ ((q.1.1 - 1) * q.2)) ?_
    intro ⟨⟨r, x⟩, u⟩ ⟨hSmem, _⟩
    have hx_pos : 0 < x := (hS_sub hSmem).2
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.2) ((r, x), u) :=
      continuous_snd.continuousAt.comp continuous_fst.continuousAt
    have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => (q.1.1 - 1) * q.2) ((r, x), u) :=
      ((continuous_fst.continuousAt.comp continuous_fst.continuousAt).sub continuousAt_const).mul
        continuous_snd.continuousAt
    exact (h1.rpow h2 (Or.inl (ne_of_gt hx_pos))).continuousWithinAt
  have hquot_cont : ContinuousOn (fun p : ℝ × ℝ =>
      (∫ v in (0 : ℝ)..1, v * p.2 ^ (p.1 * v)) /
        ((1 - p.1) * (∫ u in (0 : ℝ)..1, p.2 ^ u) * (∫ u in (0 : ℝ)..1, p.2 ^ ((p.1 - 1) * u)))) S := by
    refine hnum_cont.div (((continuousOn_const.sub continuous_fst.continuousOn).mul hI1_cont).mul hI2_cont) ?_
    intro ⟨r, x⟩ hmem
    have ⟨hr, hx⟩ := hS_sub hmem
    have hI1 : 0 < ∫ u in (0 : ℝ)..1, x ^ u := by simpa using integral_rpow_pos 1 hx
    have hI2 : 0 < ∫ u in (0 : ℝ)..1, x ^ ((r - 1) * u) := integral_rpow_pos (r - 1) hx
    exact ne_of_gt (mul_pos (mul_pos (sub_pos.mpr hr) hI1) hI2)
  have hS_eq : Set.EqOn (fun p : ℝ × ℝ => costJ p.1 p.2)
      (fun p : ℝ × ℝ => (∫ v in (0 : ℝ)..1, v * p.2 ^ (p.1 * v)) /
        ((1 - p.1) * (∫ u in (0 : ℝ)..1, p.2 ^ u) * (∫ u in (0 : ℝ)..1, p.2 ^ ((p.1 - 1) * u)))) S :=
    fun p hp => costJ_eq_integral (hS_sub hp).1 (hS_sub hp).2
  have hcont_S : ContinuousOn (fun p : ℝ × ℝ => costJ p.1 p.2) S := hquot_cont.congr hS_eq
  exact (hcont_S.continuousAt hS_nhds).continuousWithinAt

end SmoothIntegralRepresentation

section LemmaSeven

/-- Equation `(eq:localcost)` at `r = 0`: `B(0) = 1 / 2`, attained at `x = 1`. -/
theorem costJ_zero_le_half {x : ℝ} (hx : 0 < x) : costJ 0 x ≤ 1 / 2 := by
  by_cases hx1 : x = 1
  · subst hx1; simp [costJ]
  · unfold costJ
    simp only [hx1, Nat.cast_ofNat, ↓reduceIte]
    have hWpos : 0 < costW 0 x := costW_pos (by norm_num) hx hx1
    rw [div_le_iff₀ (by linarith)]
    -- Need (log x)^2 ≤ W_0(x) = (x - 1)(1 - x⁻¹) = x + x⁻¹ - 2 = (e^{s/2} - e^{-s/2})^2!
    set s := Real.log x
    have hW_eq : costW 0 x = (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 := by
      unfold costW
      rw [zero_sub, Real.rpow_neg_one]
      have hexp_s : Real.exp s = x := Real.exp_log hx
      have h1 : Real.exp (s / 2) * Real.exp (s / 2) = x := by
        rw [← Real.exp_add]; ring_nf; exact hexp_s
      have h2 : Real.exp (-(s / 2)) * Real.exp (-(s / 2)) = x⁻¹ := by
        rw [← Real.exp_add]; have : -(s / 2) + -(s / 2) = -s := by ring
        rw [this, Real.exp_neg, hexp_s]
      have h3 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hxne : x ≠ 0 := ne_of_gt hx
      calc (x - 1) * (1 - x⁻¹) = x + x⁻¹ - 2 := by field_simp [hxne]; ring
        _ = Real.exp (s / 2) * Real.exp (s / 2) + Real.exp (-(s / 2)) * Real.exp (-(s / 2)) -
              2 * (Real.exp (s / 2) * Real.exp (-(s / 2))) := by rw [h1, h2, h3]; ring
        _ = (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 := by ring
    -- Elementary inequality: 2 * u ≤ exp u - exp (-u) for all u ≥ 0!
    have hsinh : ∀ u : ℝ, 0 ≤ u → 2 * u ≤ Real.exp u - Real.exp (-u) := by
      intro u hu
      let φ : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hφ_d : ∀ t, HasDerivAt φ (Real.exp t + Real.exp (-t) - 2) t := by
        intro t
        have h1 := Real.hasDerivAt_exp t
        have h2 : HasDerivAt (fun w => Real.exp (-w)) (-Real.exp (-t)) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        have h3 : HasDerivAt (fun w => 2 * w) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have h4 := (h1.fun_sub h2).fun_sub h3
        have hsimp : Real.exp t - -Real.exp (-t) - 2 = Real.exp t + Real.exp (-t) - 2 := by ring
        rwa [hsimp] at h4
      have hmono : MonotoneOn φ (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro t _; exact (hφ_d t).continuousAt.continuousWithinAt
        · intro t _; exact (hφ_d t).differentiableAt.differentiableWithinAt
        · intro t _
          rw [(hφ_d t).deriv]
          have hsq : Real.exp t + Real.exp (-t) - 2 = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := by
            have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
              rw [← Real.exp_add]; congr 1; ring
            have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
              rw [← Real.exp_add]; congr 1; ring
            have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            nlinarith
          rw [hsq]; exact sq_nonneg _
      have := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
      dsimp only [φ] at this
      linarith [hφ0]
    have habs : |s| ≤ |Real.exp (s / 2) - Real.exp (-(s / 2))| := by
      rcases le_total 0 s with hs0 | hs0
      · have h1 := hsinh (s / 2) (by linarith)
        rw [abs_of_nonneg hs0, abs_of_nonneg (by linarith)]
        linarith
      · have h1 := hsinh (-s / 2) (by linarith)
        have hneg : -(s / 2) = -s / 2 := by ring
        have hneg2 : -(-s / 2) = s / 2 := by ring
        rw [hneg2] at h1
        rw [abs_of_nonpos hs0, abs_of_nonpos (by rw [hneg]; linarith)]
        rw [hneg]; linarith
    have hsq := sq_le_sq.mpr habs
    rw [hW_eq]
    linarith

theorem scalarCostB_zero : scalarCostB 0 = 1 / 2 := by
  unfold scalarCostB
  apply le_antisymm
  · refine csSup_le ⟨costJ 0 1, ⟨1, by norm_num, rfl⟩⟩ ?_
    rintro v ⟨x, hx, rfl⟩
    exact costJ_zero_le_half hx
  · have hbdd : BddAbove {v : ℝ | ∃ x > 0, v = costJ 0 x} :=
      ⟨1 / 2, fun v ⟨x, hx, hv⟩ => hv ▸ costJ_zero_le_half hx⟩
    have hmem : (1 / 2 : ℝ) ∈ {v : ℝ | ∃ x > 0, v = costJ 0 x} :=
      ⟨1, by norm_num, by simp [costJ]⟩
    exact le_csSup hbdd hmem

/-- Derivative of `s ↦ J_r(e^s)` at `s = 0` equals `r / (12 (1 - r))`. -/
theorem hasDerivAt_costJ_exp_zero {r : ℝ} (hr : r < 1) :
    HasDerivAt (fun s => costJ r (Real.exp s)) (r / (12 * (1 - r))) 0 := by
  -- Use the smooth integral representation:
  -- J_r(e^s) = N(s) / ((1 - r) * A(s) * C(s))!
  let N : ℝ → ℝ := fun s => ∫ v in (0 : ℝ)..1, v * Real.exp (r * s * v)
  let A : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..1, Real.exp (s * u)
  let C : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..1, Real.exp ((r - 1) * s * u)
  have hEq : (fun s => costJ r (Real.exp s)) = fun s => N s / ((1 - r) * A s * C s) := by
    ext s
    rw [costJ_eq_integral hr (Real.exp_pos s)]
    have h1 : ∀ v : ℝ, (Real.exp s) ^ (r * v) = Real.exp (r * s * v) := fun v => by
      rw [← Real.exp_mul]; congr 1; ring
    have h2 : ∀ u : ℝ, (Real.exp s) ^ u = Real.exp (s * u) := fun u => by
      rw [← Real.exp_mul]
    have h3 : ∀ u : ℝ, (Real.exp s) ^ ((r - 1) * u) = Real.exp ((r - 1) * s * u) := fun u => by
      rw [← Real.exp_mul]; congr 1; ring
    dsimp only [N, A, C]
    simp_rw [h1, h3, h2]
  rw [hEq]
  -- Helper: derivative at s = 0 of ∫_0^1 w(v) * exp(c * s * v) dv is c * ∫_0^1 w(v) * v dv!
  have hparam_d : ∀ (c : ℝ) (w : ℝ → ℝ), ContinuousOn w (Set.Icc 0 1) →
      HasDerivAt (fun s => ∫ v in (0 : ℝ)..1, w v * Real.exp (c * s * v))
        (c * ∫ v in (0 : ℝ)..1, w v * v) 0 := by
    intro c w hw
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    -- Bound |w v| ≤ M on [0, 1]
    rcases isCompact_Icc.exists_bound_of_continuousOn hw with ⟨M, hM⟩
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg (w 0)) (hM 0 ⟨le_refl 0, by norm_num⟩)
    -- For |s| ≤ 1 and v ∈ [0, 1], |(exp(c s v) - 1)/s - c v| ≤ |c|^2 * exp(|c|) * |s|!
    let K : ℝ := (M + 1) * ((|c| ^ 2 * Real.exp |c|) + 1)
    have hK_pos : 0 < K := mul_pos (by linarith) (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min 1 (ε / (2 * K)), lt_min (by norm_num) (by positivity),
      fun s hs_ball hs_ne => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_ne
    rw [Real.dist_eq, sub_zero] at hs_ball
    have hs1 : |s| < 1 := lt_of_lt_of_le hs_ball (min_le_left _ _)
    have hsε : |s| < ε / (2 * K) := lt_of_lt_of_le hs_ball (min_le_right _ _)
    have hcont_s : ContinuousOn (fun v : ℝ => w v * Real.exp (c * s * v)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact hw.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hcont_0 : ContinuousOn (fun v : ℝ => w v * (1 : ℝ)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num)]; exact hw.mul continuousOn_const
    have hcont_1 : ContinuousOn (fun v : ℝ => w v * v) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num)]; exact hw.mul continuousOn_id
    simp only [smul_eq_mul, zero_add, mul_zero, zero_mul, Real.exp_zero]
    rw [← intervalIntegral.integral_sub hcont_s.intervalIntegrable hcont_0.intervalIntegrable,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((hcont_s.intervalIntegrable.sub hcont_0.intervalIntegrable).const_mul s⁻¹)
      (hcont_1.intervalIntegrable.const_mul c)]
    have hpt : ∀ v ∈ Set.uIoc (0 : ℝ) 1,
        ‖s⁻¹ * (w v * Real.exp (c * s * v) - w v * 1) - c * (w v * v)‖ ≤ K * |s| := by
      intro v hv
      rw [Set.uIoc_of_le (by norm_num)] at hv
      have hv_icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hv.1, hv.2⟩
      have hrew : s⁻¹ * (w v * Real.exp (c * s * v) - w v * 1) - c * (w v * v) =
          w v * ((Real.exp (c * s * v) - 1 - c * s * v) / s) := by
        field_simp [hs_ne]
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_div]
      -- Elementary bound: |exp u - 1 - u| ≤ exp |u| * u^2 for all u ∈ ℝ!
      have hexp_rem : ∀ u : ℝ, |Real.exp u - 1 - u| ≤ Real.exp |u| * u ^ 2 := by
        intro u
        -- Since |exp t - 1| ≤ |t| * exp |u| for t between 0 and u, MVT gives |exp u - 1 - u| ≤ |u| * (|u| * exp |u|)!
        by_cases hu0 : u = 0
        · subst hu0; simp
        · let g : ℝ → ℝ := fun t => Real.exp t - 1 - t
          have hg0 : g 0 = 0 := by simp [g]
          have hg_d : ∀ t, HasDerivAt g (Real.exp t - 1) t := fun t => by
            simpa using ((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id t)
          have hex1 : ∃ t₁, |t₁| ≤ |u| ∧ g u = (Real.exp t₁ - 1) * u := by
            rcases lt_or_gt_of_ne hu0 with hneg | hpos
            · rcases exists_deriv_eq_slope g hneg
                (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
                (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt) with ⟨t₁, ⟨h1, h2⟩, hsl⟩
              rw [(hg_d t₁).deriv, hg0] at hsl
              refine ⟨t₁, by rw [abs_of_neg h2, abs_of_neg hneg]; linarith, ?_⟩
              have : (0 - g u) / (0 - u) = g u / u := by field_simp [hu0]; ring
              rw [this] at hsl; rw [hsl, div_mul_cancel₀ _ hu0]
            · rcases exists_deriv_eq_slope g hpos
                (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
                (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt) with ⟨t₁, ⟨h1, h2⟩, hsl⟩
              rw [(hg_d t₁).deriv, hg0, sub_zero, sub_zero] at hsl
              refine ⟨t₁, by rw [abs_of_pos h1, abs_of_pos hpos]; exact le_of_lt h2, ?_⟩
              rw [hsl, div_mul_cancel₀ _ hu0]
          rcases hex1 with ⟨t₁, ht1_le, hgu⟩
          have hex2 : |Real.exp t₁ - 1| ≤ Real.exp |u| * |u| := by
            by_cases ht10 : t₁ = 0
            · subst ht10; simp; positivity
            · rcases lt_or_gt_of_ne ht10 with hneg | hpos
              · rcases exists_deriv_eq_slope Real.exp hneg
                  (fun t _ => Real.continuous_exp.continuousAt.continuousWithinAt)
                  (fun t _ => (Real.hasDerivAt_exp t).differentiableAt.differentiableWithinAt) with ⟨t₂, ⟨h1, h2⟩, hsl⟩
                rw [(Real.hasDerivAt_exp t₂).deriv, Real.exp_zero] at hsl
                have heq : Real.exp t₁ - 1 = Real.exp t₂ * t₁ := by
                  have : (1 - Real.exp t₁) / (0 - t₁) = (Real.exp t₁ - 1) / t₁ := by field_simp [ht10]; ring
                  rw [this] at hsl; rw [hsl, div_mul_cancel₀ _ ht10]
                rw [heq, abs_mul, abs_of_pos (Real.exp_pos t₂)]
                have ht2_le : t₂ ≤ |u| := le_trans (le_of_lt h2) (abs_nonneg u)
                exact mul_le_mul (Real.exp_le_exp.mpr ht2_le) ht1_le (abs_nonneg _) (le_of_lt (Real.exp_pos _))
              · rcases exists_deriv_eq_slope Real.exp hpos
                  (fun t _ => Real.continuous_exp.continuousAt.continuousWithinAt)
                  (fun t _ => (Real.hasDerivAt_exp t).differentiableAt.differentiableWithinAt) with ⟨t₂, ⟨h1, h2⟩, hsl⟩
                rw [(Real.hasDerivAt_exp t₂).deriv, Real.exp_zero, sub_zero] at hsl
                have heq : Real.exp t₁ - 1 = Real.exp t₂ * t₁ := by rw [hsl, div_mul_cancel₀ _ ht10]
                rw [heq, abs_mul, abs_of_pos (Real.exp_pos t₂)]
                have ht2_le : t₂ ≤ |u| := le_trans (le_of_lt h2) (le_trans (le_abs_self t₁) ht1_le)
                exact mul_le_mul (Real.exp_le_exp.mpr ht2_le) ht1_le (abs_nonneg _) (le_of_lt (Real.exp_pos _))
          rw [show Real.exp u - 1 - u = g u from rfl, hgu, abs_mul]
          calc |Real.exp t₁ - 1| * |u| ≤ (Real.exp |u| * |u|) * |u| := mul_le_mul_of_nonneg_right hex2 (abs_nonneg u)
            _ = Real.exp |u| * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      have hrem := hexp_rem (c * s * v)
      have hcsv_abs : |c * s * v| ≤ |c| := by
        rw [abs_mul, abs_mul, abs_of_pos hv.1]
        calc |c| * |s| * v ≤ |c| * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_of_lt hs1) (abs_nonneg c)) hv.2 (le_of_lt hv.1) (by positivity)
          _ = |c| := by ring
      have hrem2 : |Real.exp (c * s * v) - 1 - c * s * v| / |s| ≤ |c| ^ 2 * Real.exp |c| * |s| := by
        rw [div_le_iff₀ (abs_pos.mpr hs_ne)]
        have hv_sq : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        have h1 : (c * s * v) ^ 2 ≤ |c| ^ 2 * |s| ^ 2 := by
          rw [sq_abs, sq_abs]; nlinarith [sq_nonneg (c * s)]
        calc |Real.exp (c * s * v) - 1 - c * s * v|
            ≤ Real.exp |c * s * v| * (c * s * v) ^ 2 := hrem
          _ ≤ Real.exp |c| * (|c| ^ 2 * |s| ^ 2) :=
              mul_le_mul (Real.exp_le_exp.mpr hcsv_abs) h1 (sq_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = |c| ^ 2 * Real.exp |c| * |s| * |s| := by ring
      have hw_le : |w v| ≤ M := by simpa [Real.norm_eq_abs] using hM v hv_icc
      calc |w v| * (|Real.exp (c * s * v) - 1 - c * s * v| / |s|)
          ≤ M * (|c| ^ 2 * Real.exp |c| * |s|) :=
            mul_le_mul hw_le hrem2 (div_nonneg (abs_nonneg _) (abs_nonneg _)) hM_nn
        _ ≤ K * |s| := by
            dsimp only [K]
            have h1 : M * (|c| ^ 2 * Real.exp |c|) ≤ (M + 1) * (|c| ^ 2 * Real.exp |c| + 1) := by
              nlinarith [Real.exp_pos |c|, sq_nonneg |c|]
            calc M * (|c| ^ 2 * Real.exp |c| * |s|) = (M * (|c| ^ 2 * Real.exp |c|)) * |s| := by ring
              _ ≤ ((M + 1) * (|c| ^ 2 * Real.exp |c| + 1)) * |s| := mul_le_mul_of_nonneg_right h1 (abs_nonneg s)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
    have hlt : K * |s| < ε := by
      have := mul_lt_mul_of_pos_left hsε hK_pos
      have hsimp : K * (ε / (2 * K)) = ε / 2 := by field_simp [ne_of_gt hK_pos]
      linarith
    exact lt_of_le_of_lt hle hlt
  have hN_d : HasDerivAt N (r / 3) 0 := by
    have h := hparam_d r (fun v => v) continuousOn_id
    rw [integral_sq_zero_one] at h
    have : r * (1 / 3) = r / 3 := by ring
    rwa [this] at h
  have hA_d : HasDerivAt A (1 / 2) 0 := by
    have h := hparam_d 1 (fun _ => 1) continuousOn_const
    simp only [one_mul] at h
    rw [integral_id_zero_one] at h
    exact h
  have hC_d : HasDerivAt C ((r - 1) / 2) 0 := by
    have h := hparam_d (r - 1) (fun _ => 1) continuousOn_const
    simp only [one_mul] at h
    rw [integral_id_zero_one] at h
    have : (r - 1) * (1 / 2) = (r - 1) / 2 := by ring
    rwa [this] at h
  have hN0 : N 0 = 1 / 2 := by
    simp only [N, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact integral_id_zero_one
  have hA0 : A 0 = 1 := by simp [A]
  have hC0 : C 0 = 1 := by simp [C]
  have hden_d : HasDerivAt (fun s => (1 - r) * A s * C s) ((1 - r) * (r / 2)) 0 := by
    have h1 := ((hA_d.const_mul (1 - r)).fun_mul hC_d)
    rw [hA0, hC0] at h1
    have hsimp : (1 - r) * (1 / 2) * 1 + (1 - r) * 1 * ((r - 1) / 2) = (1 - r) * (r / 2) := by ring
    rwa [hsimp] at h1
  have hden0_ne : (1 - r) * A 0 * C 0 ≠ 0 := by rw [hA0, hC0]; linarith
  have hquot := hN_d.fun_div hden_d hden0_ne
  rw [hN0, hA0, hC0] at hquot
  have h1r : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hsimp : (r / 3 * ((1 - r) * 1 * 1) - 1 / 2 * ((1 - r) * (r / 2))) / ((1 - r) * 1 * 1) ^ 2 =
      r / (12 * (1 - r)) := by
    field_simp [h1r]; ring
  rwa [hsimp] at hquot

/-- Strict local lower bound: for `r < 1` and `r ≠ 0`, there exists `x > 0` with `J_r(x) > 1 / (2(1 - r))`. -/
theorem exists_costJ_gt_local {r : ℝ} (hr : r < 1) (hr0 : r ≠ 0) :
    ∃ x > 0, (2 * (1 - r))⁻¹ < costJ r x := by
  have hd := hasDerivAt_costJ_exp_zero hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · have hd_neg : r / (12 * (1 - r)) < 0 := div_neg_of_neg_of_pos hneg (by linarith)
    have htend := hd.tendsto_slope_zero_left
    have hev := (tendsto_order.mp htend).2 0 hd_neg
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    have hmem : dist (-(δ / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
    have hspec := hball hmem (Set.mem_Iio.mpr (by linarith))
    simp only [smul_eq_mul, zero_add, Real.exp_zero] at hspec
    have hJ1 : costJ r 1 = (2 * (1 - r))⁻¹ := by simp [costJ]
    rw [hJ1] at hspec
    have hgt : (2 * (1 - r))⁻¹ < costJ r (Real.exp (-(δ / 2))) := by
      have hinv_neg : (-(δ / 2))⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      nlinarith
    exact ⟨Real.exp (-(δ / 2)), Real.exp_pos _, hgt⟩
  · have hd_pos : 0 < r / (12 * (1 - r)) := div_pos hpos (by linarith)
    have htend := hd.tendsto_slope_zero_right
    have hev := (tendsto_order.mp htend).1 0 hd_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    have hmem : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have hspec := hball hmem (Set.mem_Ioi.mpr (by linarith))
    simp only [smul_eq_mul, zero_add, Real.exp_zero] at hspec
    have hJ1 : costJ r 1 = (2 * (1 - r))⁻¹ := by simp [costJ]
    rw [hJ1] at hspec
    have hgt : (2 * (1 - r))⁻¹ < costJ r (Real.exp (δ / 2)) := by
      have hinv_pos : 0 < (δ / 2)⁻¹ := inv_pos.mpr (by linarith)
      nlinarith
    exact ⟨Real.exp (δ / 2), Real.exp_pos _, hgt⟩

/-- Uniform tail decay and common compact maximizer interval `[a, b] ⊂ (0, ∞)` on `[q, p] ⊂ (-∞, 1)`. -/
theorem costJ_common_compact_maximizers {p q : ℝ} (hqp : q ≤ p) (hp1 : p < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∀ r ∈ Set.Icc q p, ∀ x > 0, x ∉ Set.Icc a b → costJ r x < (2 * (1 - q))⁻¹ := by
  let α : ℝ := 1 - max p 0
  have hα_pos : 0 < α := by dsimp only [α]; linarith [max_lt hp1 (by norm_num : (0 : ℝ) < 1)]
  have hα_le1 : α ≤ 1 := by dsimp only [α]; linarith [le_max_right p 0]
  have h1q_pos : 0 < 1 - q := by linarith
  have h2α_lt1 : (2 : ℝ) ^ (-α) < 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (show -α < 0 by linarith)
    simpa using this
  let c₀ : ℝ := (1 - (2 : ℝ) ^ (-α)) / 2
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; linarith
  -- Elementary bound: (log y)^2 ≤ (16 / α^2) * y^(α / 2) for all y ≥ 1!
  have hlog_sq : ∀ y : ℝ, 1 ≤ y → (Real.log y) ^ 2 ≤ (16 / α ^ 2) * y ^ (α / 2) := by
    intro y hy
    have hy_pos : 0 < y := by linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
    have h1 : Real.log (y ^ (α / 4)) ≤ y ^ (α / 4) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (α / 4))
      linarith
    rw [Real.log_rpow hy_pos] at h1
    have h2 : Real.log y ≤ (4 / α) * y ^ (α / 4) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 4) hα_pos))
      have hsimp : 4 / α * (α / 4 * Real.log y) = Real.log y := by field_simp [ne_of_gt hα_pos]
      rwa [hsimp] at hmul
    have hsq : (Real.log y) ^ 2 ≤ ((4 / α) * y ^ (α / 4)) ^ 2 := by
      nlinarith [Real.rpow_pos_of_pos hy_pos (α / 4)]
    have hpow : (y ^ (α / 4)) ^ 2 = y ^ (α / 2) := by
      rw [sq, ← Real.rpow_add hy_pos]; congr 1; ring
    calc (Real.log y) ^ 2 ≤ ((4 / α) * y ^ (α / 4)) ^ 2 := hsq
      _ = (16 / α ^ 2) * (y ^ (α / 4)) ^ 2 := by field_simp [ne_of_gt hα_pos]; ring
      _ = (16 / α ^ 2) * y ^ (α / 2) := by rw [hpow]
  -- Choose b ≥ 2 large enough so (8 / (c₀ * α^2)) * b^(-α / 2) < (2 * (1 - q))⁻¹!
  let M : ℝ := (16 / (c₀ * α ^ 2)) * (2 * (1 - q)) + 2
  have hM_pos : 0 < M := by positivity
  let b : ℝ := max 2 (M ^ (2 / α))
  have hb_ge2 : 2 ≤ b := le_max_left _ _
  have hb_gt1 : 1 < b := by linarith
  have hb_pos : 0 < b := by linarith
  let a : ℝ := b⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hb_pos
  have ha_lt1 : a < 1 := inv_lt_one_of_one_lt₀ hb_gt1
  have hb_pow : M ≤ b ^ (α / 2) := by
    have h1 : M ^ (2 / α) ≤ b := le_max_right _ _
    have h2 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hM_pos _)) h1 (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul (le_of_lt hM_pos)] at h2
    have hexp : 2 / α * (α / 2) = 1 := by field_simp [ne_of_gt hα_pos]
    rwa [hexp, Real.rpow_one] at h2
  have htail_val : ∀ y : ℝ, b ≤ y → (8 / (c₀ * α ^ 2)) * y ^ (-(α / 2)) < (2 * (1 - q))⁻¹ := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hb_pos hy
    have hy_pow : M ≤ y ^ (α / 2) :=
      le_trans hb_pow (Real.rpow_le_rpow (le_of_lt hb_pos) hy (by positivity))
    rw [Real.rpow_neg (le_of_lt hy_pos), ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hy_pos _)]
    have h1 : 8 / (c₀ * α ^ 2) < (2 * (1 - q))⁻¹ * M := by
      dsimp only [M]
      have hmul : (2 * (1 - q))⁻¹ * (16 / (c₀ * α ^ 2) * (2 * (1 - q)) + 2) =
          16 / (c₀ * α ^ 2) + (1 - q)⁻¹ := by
        field_simp [ne_of_gt h1q_pos, ne_of_gt hc0_pos, ne_of_gt hα_pos]
      rw [hmul]
      have hpos1 : 0 < 8 / (c₀ * α ^ 2) := by positivity
      have hpos2 : 0 < (1 - q)⁻¹ := inv_pos.mpr h1q_pos
      have h16 : 16 / (c₀ * α ^ 2) = 2 * (8 / (c₀ * α ^ 2)) := by ring
      linarith
    have h2 : (2 * (1 - q))⁻¹ * M ≤ (2 * (1 - q))⁻¹ * y ^ (α / 2) :=
      mul_le_mul_of_nonneg_left hy_pow (inv_nonneg.mpr (by linarith))
    linarith
  refine ⟨a, b, ha_pos, ha_lt1, hb_gt1, fun r hr x hx hx_out => ?_⟩
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hp1
  have hr_le_1α : r ≤ 1 - α := by dsimp only [α]; linarith [hr.2, le_max_left p 0]
  have hx_cases : x < a ∨ b < x := by
    by_contra h; push Not at h; exact hx_out ⟨h.1, h.2⟩
  rcases hx_cases with hsmall | hlarge
  · -- Small x ∈ (0, a) ⊆ (0, 1/2]:
    have hx_le_half : x ≤ 1 / 2 := by
      have : a ≤ 1 / 2 := by dsimp only [a]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have hx_ne1 : x ≠ 1 := by linarith
    have hx_lt1 : x < 1 := by linarith
    -- W_r(x) = (1 - x) * (x^(r - 1) - 1) ≥ c₀ * x^(r - 1)
    have hW_lb : c₀ * x ^ (r - 1) ≤ costW r x := by
      have h1x : 1 / 2 ≤ 1 - x := by linarith
      have hpow_le : x ^ (1 - r) ≤ (2 : ℝ) ^ (-α) := by
        have h1 : x ^ (1 - r) ≤ (1 / 2 : ℝ) ^ (1 - r) :=
          Real.rpow_le_rpow (le_of_lt hx) hx_le_half (by linarith)
        have h2 : (1 / 2 : ℝ) ^ (1 - r) ≤ (1 / 2 : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have h3 : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        linarith
      have hxr1 : 1 - (2 : ℝ) ^ (-α) ≤ 1 - x ^ (1 - r) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hxr1 (le_of_lt (Real.rpow_pos_of_pos hx (r - 1)))
      have hsimp : (1 - x ^ (1 - r)) * x ^ (r - 1) = x ^ (r - 1) - 1 := by
        rw [sub_mul, one_mul, ← Real.rpow_add hx]; have : 1 - r + (r - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      rw [hsimp] at hmul
      have hW_eq : costW r x = (1 - x) * (x ^ (r - 1) - 1) := by unfold costW; ring
      rw [hW_eq]
      calc c₀ * x ^ (r - 1) = (1 / 2) * ((1 - (2 : ℝ) ^ (-α)) * x ^ (r - 1)) := by dsimp only [c₀]; ring
        _ ≤ (1 - x) * (x ^ (r - 1) - 1) :=
            mul_le_mul h1x hmul (mul_nonneg (by linarith) (le_of_lt (Real.rpow_pos_of_pos hx _))) (by linarith)
    -- Numerator: ∫_0^1 v x^(r v) dv ≤ (1 / 2) * x^(r - 1 + α)!
    have hnum_ub : ∫ v in (0 : ℝ)..1, v * x ^ (r * v) ≤ (1 / 2) * x ^ (r - 1 + α) := by
      have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 1, v * x ^ (r * v) ≤ v * x ^ (r - 1 + α) := by
        intro v hv
        refine mul_le_mul_of_nonneg_left ?_ hv.1
        refine Real.rpow_le_rpow_of_exponent_ge hx (le_of_lt hx_lt1) ?_
        by_cases hr0 : 0 ≤ r
        · have : r * v ≥ 0 := mul_nonneg hr0 hv.1
          linarith
        · have : r * v ≥ r := by nlinarith [hv.2]
          linarith
      have hcont1 : ContinuousOn (fun v : ℝ => v * x ^ (r * v)) (Set.uIcc 0 1) := fun v _ =>
        (continuousAt_id.mul (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
          (Or.inl (ne_of_gt hx)))).continuousWithinAt
      have hcont2 : ContinuousOn (fun v : ℝ => v * x ^ (r - 1 + α)) (Set.uIcc 0 1) :=
        (continuous_id.mul continuous_const).continuousOn
      have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num)
        hcont1.intervalIntegrable hcont2.intervalIntegrable hpt
      rw [intervalIntegral.integral_mul_const] at hle
      have hid : ∫ v in (0 : ℝ)..1, (v : ℝ) = 1 / 2 := integral_id_zero_one
      rwa [hid] at hle
    -- Combine numerator and denominator!
    have hJ_eq : costJ r x = ((Real.log x) ^ 2 * ∫ v in (0 : ℝ)..1, v * x ^ (r * v)) / costW r x := by
      have hpsi := psiEntropy_div_sq_eq_integral r hx
      unfold costJ; simp only [hx_ne1, Nat.cast_ofNat, ↓reduceIte]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte] at hpsi ⊢
        have : (Real.log x) ^ 2 / (2 * costW 0 x) = ((Real.log x) ^ 2 / 2) / costW 0 x := by ring
        rw [this, hpsi]
      · simp only [hr0, ↓reduceIte] at hpsi ⊢
        have : psiEntropy (x ^ r) / (r ^ 2 * costW r x) = (psiEntropy (x ^ r) / r ^ 2) / costW r x := by ring
        rw [this, hpsi]
    rw [hJ_eq]
    have hWpos : 0 < costW r x := costW_pos hr1 hx hx_ne1
    have hinv_ge : b ≤ x⁻¹ := (le_inv_comm₀ hb_pos hx).mpr (le_of_lt hsmall)
    have hinv_ge1 : 1 ≤ x⁻¹ := le_trans (le_of_lt hb_gt1) hinv_ge
    have hlogx : (Real.log x) ^ 2 ≤ (16 / α ^ 2) * (x⁻¹) ^ (α / 2) := by
      have h1 := hlog_sq x⁻¹ hinv_ge1
      rwa [Real.log_inv, neg_sq] at h1
    have hpow_div : x ^ (r - 1 + α) / x ^ (r - 1) = (x⁻¹) ^ (-α) := by
      rw [Real.rpow_add hx, mul_div_cancel_left₀ _ (ne_of_gt (Real.rpow_pos_of_pos hx _)),
        Real.inv_rpow (le_of_lt hx), Real.rpow_neg (le_of_lt hx), inv_inv]
    have hJ_ub : ((Real.log x) ^ 2 * ∫ v in (0 : ℝ)..1, v * x ^ (r * v)) / costW r x ≤
        (8 / (c₀ * α ^ 2)) * (x⁻¹) ^ (-(α / 2)) := by
      calc ((Real.log x) ^ 2 * ∫ v in (0 : ℝ)..1, v * x ^ (r * v)) / costW r x
          ≤ ((Real.log x) ^ 2 * ((1 / 2) * x ^ (r - 1 + α))) / (c₀ * x ^ (r - 1)) :=
            div_le_div₀ (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hx _))))
              (mul_le_mul_of_nonneg_left hnum_ub (sq_nonneg _))
              (mul_pos hc0_pos (Real.rpow_pos_of_pos hx _)) hW_lb
        _ = ((Real.log x) ^ 2 / (2 * c₀)) * (x ^ (r - 1 + α) / x ^ (r - 1)) := by
              field_simp [ne_of_gt hc0_pos, ne_of_gt (Real.rpow_pos_of_pos hx (r - 1))]
        _ = ((Real.log x) ^ 2 / (2 * c₀)) * (x⁻¹) ^ (-α) := by rw [hpow_div]
        _ ≤ (((16 / α ^ 2) * (x⁻¹) ^ (α / 2)) / (2 * c₀)) * (x⁻¹) ^ (-α) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlogx (by linarith))
              (le_of_lt (Real.rpow_pos_of_pos (inv_pos.mpr hx) _))
        _ = (8 / (c₀ * α ^ 2)) * ((x⁻¹) ^ (α / 2) * (x⁻¹) ^ (-α)) := by
              field_simp [ne_of_gt hc0_pos, ne_of_gt hα_pos]; ring
        _ = (8 / (c₀ * α ^ 2)) * (x⁻¹) ^ (-(α / 2)) := by
            rw [← Real.rpow_add (inv_pos.mpr hx)]; congr 2; ring
    exact lt_of_le_of_lt hJ_ub (htail_val x⁻¹ hinv_ge)
  · -- Large x > b ≥ 2:
    have hx_ge2 : 2 ≤ x := le_trans hb_ge2 (le_of_lt hlarge)
    have hx_gt1 : 1 < x := by linarith
    have hx_ne1 : x ≠ 1 := by linarith
    -- W_r(x) = (x - 1)(1 - x^(r - 1)) ≥ c₀ * x!
    have hW_lb : c₀ * x ≤ costW r x := by
      have hx1 : x / 2 ≤ x - 1 := by linarith
      have hpow_le : x ^ (r - 1) ≤ (2 : ℝ) ^ (-α) := by
        have h1 : x ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hx_ge2 (le_of_lt (sub_neg.mpr hr1))
        have h2 : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact le_trans h1 h2
      have h1 : 1 - (2 : ℝ) ^ (-α) ≤ 1 - x ^ (r - 1) := by linarith
      unfold costW
      calc c₀ * x = (x / 2) * (1 - (2 : ℝ) ^ (-α)) := by dsimp only [c₀]; ring
        _ ≤ (x - 1) * (1 - x ^ (r - 1)) := mul_le_mul hx1 h1 (by linarith) (by linarith)
    -- Numerator: ∫_0^1 v x^(r v) dv ≤ (1 / 2) * x^(1 - α)!
    have hnum_ub : ∫ v in (0 : ℝ)..1, v * x ^ (r * v) ≤ (1 / 2) * x ^ (1 - α) := by
      have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 1, v * x ^ (r * v) ≤ v * x ^ (1 - α) := by
        intro v hv
        refine mul_le_mul_of_nonneg_left ?_ hv.1
        refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) ?_
        have h1α_nn : 0 ≤ 1 - α := by dsimp only [α]; linarith [le_max_right p 0]
        calc r * v ≤ (1 - α) * v := mul_le_mul_of_nonneg_right hr_le_1α hv.1
          _ ≤ (1 - α) * 1 := mul_le_mul_of_nonneg_left hv.2 h1α_nn
          _ = 1 - α := mul_one _
      have hcont1 : ContinuousOn (fun v : ℝ => v * x ^ (r * v)) (Set.uIcc 0 1) := fun v _ =>
        (continuousAt_id.mul (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
          (Or.inl (ne_of_gt hx)))).continuousWithinAt
      have hcont2 : ContinuousOn (fun v : ℝ => v * x ^ (1 - α)) (Set.uIcc 0 1) :=
        (continuous_id.mul continuous_const).continuousOn
      have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num)
        hcont1.intervalIntegrable hcont2.intervalIntegrable hpt
      rw [intervalIntegral.integral_mul_const] at hle
      have hid : ∫ v in (0 : ℝ)..1, (v : ℝ) = 1 / 2 := integral_id_zero_one
      rwa [hid] at hle
    have hJ_eq : costJ r x = ((Real.log x) ^ 2 * ∫ v in (0 : ℝ)..1, v * x ^ (r * v)) / costW r x := by
      have hpsi := psiEntropy_div_sq_eq_integral r hx
      unfold costJ; simp only [hx_ne1, Nat.cast_ofNat, ↓reduceIte]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte] at hpsi ⊢
        have : (Real.log x) ^ 2 / (2 * costW 0 x) = ((Real.log x) ^ 2 / 2) / costW 0 x := by ring
        rw [this, hpsi]
      · simp only [hr0, ↓reduceIte] at hpsi ⊢
        have : psiEntropy (x ^ r) / (r ^ 2 * costW r x) = (psiEntropy (x ^ r) / r ^ 2) / costW r x := by ring
        rw [this, hpsi]
    rw [hJ_eq]
    have hlogx := hlog_sq x (le_of_lt hx_gt1)
    have hpow_div : x ^ (1 - α) / x = x ^ (-α) := by
      have hx1' : x ^ (1 - α) / x = x ^ (1 - α) / x ^ (1 : ℝ) := by rw [Real.rpow_one]
      rw [hx1', ← Real.rpow_sub hx]; congr 1; ring
    have hJ_ub : ((Real.log x) ^ 2 * ∫ v in (0 : ℝ)..1, v * x ^ (r * v)) / costW r x ≤
        (8 / (c₀ * α ^ 2)) * x ^ (-(α / 2)) := by
      calc ((Real.log x) ^ 2 * ∫ v in (0 : ℝ)..1, v * x ^ (r * v)) / costW r x
          ≤ ((Real.log x) ^ 2 * ((1 / 2) * x ^ (1 - α))) / (c₀ * x) :=
            div_le_div₀ (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hx _))))
              (mul_le_mul_of_nonneg_left hnum_ub (sq_nonneg _))
              (mul_pos hc0_pos hx) hW_lb
        _ = ((Real.log x) ^ 2 / (2 * c₀)) * (x ^ (1 - α) / x) := by
              field_simp [ne_of_gt hc0_pos, ne_of_gt hx]
        _ = ((Real.log x) ^ 2 / (2 * c₀)) * x ^ (-α) := by rw [hpow_div]
        _ ≤ (((16 / α ^ 2) * x ^ (α / 2)) / (2 * c₀)) * x ^ (-α) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlogx (by linarith))
              (le_of_lt (Real.rpow_pos_of_pos hx _))
        _ = (8 / (c₀ * α ^ 2)) * (x ^ (α / 2) * x ^ (-α)) := by
              field_simp [ne_of_gt hc0_pos, ne_of_gt hα_pos]; ring
        _ = (8 / (c₀ * α ^ 2)) * x ^ (-(α / 2)) := by
            rw [← Real.rpow_add hx]; congr 2; ring
    exact lt_of_le_of_lt hJ_ub (htail_val x (le_of_lt hlarge))

/-- For any `r < 1`, `J_r` is bounded above on `(0, ∞)` and attains its supremum `B(r)` at some `x > 0`. -/
theorem scalarCostB_attained {r : ℝ} (hr : r < 1) :
    BddAbove {v : ℝ | ∃ x > 0, v = costJ r x} ∧
    ∃ x > 0, costJ r x = scalarCostB r := by
  rcases costJ_common_compact_maximizers (le_refl r) hr with ⟨a, b, ha_pos, ha1, hb1, htail⟩
  have hcont_x : ContinuousOn (fun x => costJ r x) (Set.Icc a b) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    exact (continuousOn_costJ (r, x) ⟨hr, hx_pos⟩).comp
      (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun y hy => ⟨hr, lt_of_lt_of_le ha_pos hy.1⟩)
  rcases isCompact_Icc.exists_isMaxOn ⟨1, ⟨le_of_lt ha1, le_of_lt hb1⟩⟩ hcont_x with ⟨x₀, hx₀, hmax⟩
  have hge1 : (2 * (1 - r))⁻¹ ≤ costJ r x₀ := by
    have := hmax ⟨le_of_lt ha1, le_of_lt hb1⟩
    simpa [costJ] using this
  have hglobal : ∀ x > 0, costJ r x ≤ costJ r x₀ := by
    intro x hx
    by_cases hmem : x ∈ Set.Icc a b
    · exact hmax hmem
    · exact le_trans (le_of_lt (htail r ⟨le_refl r, le_refl r⟩ x hx hmem)) hge1
  have hbdd : BddAbove {v : ℝ | ∃ x > 0, v = costJ r x} :=
    ⟨costJ r x₀, fun v ⟨x, hx, hv⟩ => hv ▸ hglobal x hx⟩
  have hsup : scalarCostB r = costJ r x₀ := by
    unfold scalarCostB
    apply le_antisymm
    · exact csSup_le ⟨costJ r x₀, ⟨x₀, lt_of_lt_of_le ha_pos hx₀.1, rfl⟩⟩
        (fun v ⟨x, hx, hv⟩ => hv ▸ hglobal x hx)
    · exact le_csSup hbdd ⟨x₀, lt_of_lt_of_le ha_pos hx₀.1, rfl⟩
  exact ⟨hbdd, x₀, lt_of_lt_of_le ha_pos hx₀.1, hsup.symm⟩

/-- Pointwise bound `J_r(x) ≤ B(r)` for all `r < 1` and `x > 0`. -/
theorem costJ_le_scalarCostB {r x : ℝ} (hr : r < 1) (hx : 0 < x) :
    costJ r x ≤ scalarCostB r :=
  le_csSup (scalarCostB_attained hr).1 ⟨x, hx, rfl⟩

/-- Equation `(eq:localcost)`: `B(0) = 1 / 2` and `B(r) > 1 / (2(1 - r))` for `r < 1, r ≠ 0`. -/
theorem scalarCostB_gt_local {r : ℝ} (hr : r < 1) (hr0 : r ≠ 0) :
    (2 * (1 - r))⁻¹ < scalarCostB r := by
  rcases exists_costJ_gt_local hr hr0 with ⟨x, hx, hlt⟩
  exact lt_of_lt_of_le hlt (costJ_le_scalarCostB hr hx)

theorem scalarCostB_ge_local {r : ℝ} (hr : r < 1) :
    (2 * (1 - r))⁻¹ ≤ scalarCostB r := by
  have h := costJ_le_scalarCostB hr (show (0 : ℝ) < 1 by norm_num)
  simpa [costJ] using h

theorem scalarCostB_pos {r : ℝ} (hr : r < 1) : 0 < scalarCostB r :=
  lt_of_lt_of_le (inv_pos.mpr (by linarith)) (scalarCostB_ge_local hr)

/-- Lemma 7 (`lem:B`, continuity and common compact maximizer interval):
on each compact `[q, p] ⊂ (-∞, 1)`, `B` is continuous and all maximizers of `J_r`
lie in a common compact `[a, b] ⊂ (0, ∞)`. -/
theorem scalarCostB_continuousOn {p q : ℝ} (hqp : q ≤ p) (hp1 : p < 1) :
    ContinuousOn scalarCostB (Set.Icc q p) ∧
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∀ r ∈ Set.Icc q p, (∃ x ∈ Set.Icc a b, costJ r x = scalarCostB r) ∧
        ∀ x > 0, costJ r x = scalarCostB r → x ∈ Set.Icc a b := by
  rcases costJ_common_compact_maximizers hqp hp1 with ⟨a, b, ha_pos, ha1, hb1, htail⟩
  have hmax_in : ∀ r ∈ Set.Icc q p, ∀ x > 0, costJ r x = scalarCostB r → x ∈ Set.Icc a b := by
    intro r hr x hx hEq
    by_contra hnot
    have hlt := htail r hr x hx hnot
    have hge : (2 * (1 - q))⁻¹ ≤ scalarCostB r := by
      have h1 : (2 * (1 - q))⁻¹ ≤ (2 * (1 - r))⁻¹ :=
        inv_anti₀ (by linarith [hr.2]) (by linarith [hr.1])
      exact le_trans h1 (scalarCostB_ge_local (lt_of_le_of_lt hr.2 hp1))
    linarith
  have hex_in : ∀ r ∈ Set.Icc q p, ∃ x ∈ Set.Icc a b, costJ r x = scalarCostB r := by
    intro r hr
    rcases (scalarCostB_attained (lt_of_le_of_lt hr.2 hp1)).2 with ⟨x, hx, hEq⟩
    exact ⟨x, hmax_in r hr x hx hEq, hEq⟩
  -- Continuity of B on [q, p] from uniform continuity of J on [q, p] × [a, b]!
  have hcont : ContinuousOn scalarCostB (Set.Icc q p) := by
    let K : Set (ℝ × ℝ) := Set.Icc q p ×ˢ Set.Icc a b
    have hK_sub : K ⊆ Set.Iio (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := fun ⟨r, x⟩ ⟨hr, hx⟩ =>
      ⟨lt_of_le_of_lt hr.2 hp1, lt_of_lt_of_le ha_pos hx.1⟩
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_costJ.mono hK_sub)
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases Metric.uniformContinuousOn_iff.mp huc ε hε with ⟨δ, hδ, hmod⟩
    refine ⟨δ, hδ, fun r' hr' hdist => ?_⟩
    rcases hex_in r hr with ⟨x, hx, hxEq⟩
    rcases hex_in r' hr' with ⟨x', hx', hx'Eq⟩
    have hd1 : dist (r', x) (r, x) < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hdist hδ
    have hd2 : dist (r', x') (r, x') < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hdist hδ
    have h1 := hmod (r', x) ⟨hr', hx⟩ (r, x) ⟨hr, hx⟩ hd1
    have h2 := hmod (r', x') ⟨hr', hx'⟩ (r, x') ⟨hr, hx'⟩ hd2
    rw [Real.dist_eq] at h1 h2 ⊢
    have hle1 : costJ r' x ≤ scalarCostB r' :=
      costJ_le_scalarCostB (lt_of_le_of_lt hr'.2 hp1) (lt_of_lt_of_le ha_pos hx.1)
    have hle2 : costJ r x' ≤ scalarCostB r :=
      costJ_le_scalarCostB (lt_of_le_of_lt hr.2 hp1) (lt_of_lt_of_le ha_pos hx'.1)
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
  exact ⟨hcont, a, b, ha_pos, ha1, hb1, fun r hr => ⟨hex_in r hr, hmax_in r hr⟩⟩

/-- Lemma 7 (`lem:B`, independent resampling bound):
for every finite full-support law `π` and every `r < 1`, `B_r(I - Π) ≤ B(r)`. -/
theorem resampling_cost_le_B {α : Type*} [Fintype α] [DecidableEq α] (π : Law α)
    {r : ℝ} (hr : r < 1) :
    (RevGenerator.resamplingGen π).powerEntropyCost r ≤ ENNReal.ofReal (scalarCostB r) := by
  apply RevGenerator.powerEntropyCost_le_ofReal _ (le_of_lt (scalarCostB_pos hr))
  intro u hu hnc
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, scalarCostB_zero]
    -- Show Var_π(log u) ≤ -E_{I-Π}(u, 1/u)!
    have hdir : -(RevGenerator.resamplingGen π).dirichlet u (fun x => (u x)⁻¹) =
        (1 / 2) * ∑ x, ∑ y, π.prob x * π.prob y * (-(u x - u y) * ((u x)⁻¹ - (u y)⁻¹)) := by
      rw [(RevGenerator.resamplingGen π).dirichlet_eq_edge_sum]
      have hrew : -((1 / 2) * ∑ x, ∑ y, π.prob x * (-(RevGenerator.resamplingGen π).mat x y) *
          (u x - u y) * ((u x)⁻¹ - (u y)⁻¹)) =
          (1 / 2) * ∑ x, ∑ y, π.prob x * (-(RevGenerator.resamplingGen π).mat x y) *
            (-(u x - u y) * ((u x)⁻¹ - (u y)⁻¹)) := by
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrew]
      congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [RevGenerator.resamplingGen, hxy]
    have hvar : variance π (fun x => Real.log (u x)) =
        (1 / 2) * ∑ x, ∑ y, π.prob x * π.prob y * (Real.log (u x) - Real.log (u y)) ^ 2 := by
      unfold variance Law.expect
      set m := ∑ x, π.prob x * Real.log (u x)
      have hL : ∑ x, π.prob x * (Real.log (u x) - m) ^ 2 =
          (∑ x, π.prob x * (Real.log (u x)) ^ 2) - m ^ 2 := by
        have : ∀ x, π.prob x * (Real.log (u x) - m) ^ 2 =
            π.prob x * (Real.log (u x)) ^ 2 - 2 * m * (π.prob x * Real.log (u x)) + m ^ 2 * π.prob x :=
          fun x => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, π.sum_one]
        dsimp only [m]; ring
      have hR : ∑ x, ∑ y, π.prob x * π.prob y * (Real.log (u x) - Real.log (u y)) ^ 2 =
          2 * ((∑ x, π.prob x * (Real.log (u x)) ^ 2) - m ^ 2) := by
        have : ∀ x y, π.prob x * π.prob y * (Real.log (u x) - Real.log (u y)) ^ 2 =
            (π.prob x * (Real.log (u x)) ^ 2) * π.prob y +
            π.prob x * (π.prob y * (Real.log (u y)) ^ 2) -
            2 * ((π.prob x * Real.log (u x)) * (π.prob y * Real.log (u y))) := fun x y => by ring
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          π.sum_one, mul_one, one_mul]
        dsimp only [m]; ring
      rw [hL, hR]; ring
    rw [hvar, hdir]
    have hpt : ∀ x y : α, (Real.log (u x) - Real.log (u y)) ^ 2 ≤ -(u x - u y) * ((u x)⁻¹ - (u y)⁻¹) := by
      intro x y
      set z := u x / u y
      have hz : 0 < z := div_pos (hu x) (hu y)
      have hlogz : Real.log z = Real.log (u x) - Real.log (u y) :=
        Real.log_div (ne_of_gt (hu x)) (ne_of_gt (hu y))
      have hWz : costW 0 z = -(u x - u y) * ((u x)⁻¹ - (u y)⁻¹) := by
        unfold costW; rw [zero_sub, Real.rpow_neg_one]
        have hxne : u x ≠ 0 := ne_of_gt (hu x)
        have hyne : u y ≠ 0 := ne_of_gt (hu y)
        dsimp only [z]; field_simp [hxne, hyne]; ring
      rw [← hlogz, ← hWz]
      by_cases hz1 : z = 1
      · rw [hz1]; simp [costW]
      · have hJ := costJ_zero_le_half hz
        unfold costJ at hJ; simp only [hz1, Nat.cast_ofNat, ↓reduceIte] at hJ
        have hWpos : 0 < costW 0 z := costW_pos (by norm_num) hz hz1
        rw [div_le_iff₀ (by linarith)] at hJ
        linarith
    have hsum_le : ∑ x, ∑ y, π.prob x * π.prob y * (Real.log (u x) - Real.log (u y)) ^ 2 ≤
        ∑ x, ∑ y, π.prob x * π.prob y * (-(u x - u y) * ((u x)⁻¹ - (u y)⁻¹)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hpt x y) (mul_nonneg (π.nonneg x) (π.nonneg y))
    linarith
  · simp only [hr0, ↓reduceIte]
    -- Normalize h = u^r / π(u^r), mean 1!
    set Z := π.expect (fun x => (u x) ^ r)
    have hZ_pos : 0 < Z := π.expect_pos' fun x => Real.rpow_pos_of_pos (hu x) r
    let h : α → ℝ := fun x => (u x) ^ r / Z
    have hh_pos : ∀ x, 0 < h x := fun x => div_pos (Real.rpow_pos_of_pos (hu x) r) hZ_pos
    have hh_mean : π.expect h = 1 := by
      have hrew : h = fun x => Z⁻¹ * (u x) ^ r := by ext x; simp [h, div_eq_inv_mul]
      rw [hrew, π.expect_smul, inv_mul_cancel₀ (ne_of_gt hZ_pos)]
    -- Scaling identities:
    have hent_eq : entropy π (fun x => (u x) ^ r) = Z * π.expect (fun x => psiEntropy (h x)) := by
      have hrew : (fun x => (u x) ^ r) = fun x => Z * h x := by
        ext x; dsimp only [h]; rw [mul_div_cancel₀ _ (ne_of_gt hZ_pos)]
      rw [hrew, entropy_smul π hZ_pos hh_pos, entropy_eq_expect_psiEntropy π hh_mean]
    have hdir_eq : -(RevGenerator.resamplingGen π).dirichlet u (fun x => (u x) ^ (r - 1)) =
        Z * (π.expect (fun x => (h x) ^ r⁻¹) * π.expect (fun x => (h x) ^ (1 - r⁻¹)) - 1) := by
      have hdir_raw : -(RevGenerator.resamplingGen π).dirichlet u (fun x => (u x) ^ (r - 1)) =
          π.expect u * π.expect (fun x => (u x) ^ (r - 1)) - Z := by
        unfold RevGenerator.dirichlet Law.inner Law.expect RevGenerator.resamplingGen
        have hmul : ∀ x : α, ((Matrix.of fun i j => (if i = j then 1 else 0) - π.prob j) *ᵥ
            fun y => (u y) ^ (r - 1)) x =
            (u x) ^ (r - 1) - ∑ y, π.prob y * (u y) ^ (r - 1) := by
          intro x
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp_rw [hmul, mul_sub, Finset.sum_sub_distrib]
        have hprod : ∑ x, π.prob x * (u x * ∑ y, π.prob y * (u y) ^ (r - 1)) =
            (∑ x, π.prob x * u x) * (∑ y, π.prob y * (u y) ^ (r - 1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hprod]
        have hpow : ∀ x, u x * (u x) ^ (r - 1) = (u x) ^ r := fun x => by
          have h1 : u x * (u x) ^ (r - 1) = (u x) ^ (1 : ℝ) * (u x) ^ (r - 1) := by rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add (hu x)]; congr 1; ring
        simp_rw [hpow]
        dsimp only [Z, Law.expect]; ring
      rw [hdir_raw]
      have h1 : π.expect (fun x => (h x) ^ r⁻¹) = Z ^ (-r⁻¹) * π.expect u := by
        have hfun : (fun x => (h x) ^ r⁻¹) = fun x => Z ^ (-r⁻¹) * u x := by
          ext x
          dsimp only [h]
          rw [Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos (hu x) r)) (le_of_lt hZ_pos),
            ← Real.rpow_mul (le_of_lt (hu x)), mul_inv_cancel₀ hr0, Real.rpow_one,
            div_eq_inv_mul, ← Real.rpow_neg (le_of_lt hZ_pos)]
        rw [hfun, π.expect_smul]
      have h2 : π.expect (fun x => (h x) ^ (1 - r⁻¹)) = Z ^ (r⁻¹ - 1) * π.expect (fun x => (u x) ^ (r - 1)) := by
        have hfun : (fun x => (h x) ^ (1 - r⁻¹)) = fun x => Z ^ (r⁻¹ - 1) * (u x) ^ (r - 1) := by
          ext x
          dsimp only [h]
          rw [Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos (hu x) r)) (le_of_lt hZ_pos),
            ← Real.rpow_mul (le_of_lt (hu x)), div_eq_inv_mul, ← Real.rpow_neg (le_of_lt hZ_pos)]
          have e1 : r * (1 - r⁻¹) = r - 1 := by field_simp [hr0]
          have e2 : -(1 - r⁻¹) = r⁻¹ - 1 := by ring
          rw [e1, e2]
        rw [hfun, π.expect_smul]
      rw [h1, h2]
      have hZpow : Z * (Z ^ (-r⁻¹) * Z ^ (r⁻¹ - 1)) = 1 := by
        rw [← Real.rpow_add hZ_pos]
        have : -r⁻¹ + (r⁻¹ - 1) = -1 := by ring
        rw [this, Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hZ_pos)]
      calc π.expect u * π.expect (fun x => (u x) ^ (r - 1)) - Z
          = (Z * (Z ^ (-r⁻¹) * Z ^ (r⁻¹ - 1))) * (π.expect u * π.expect (fun x => (u x) ^ (r - 1))) - Z := by
              rw [hZpow, one_mul]
        _ = Z * (Z ^ (-r⁻¹) * π.expect u * (Z ^ (r⁻¹ - 1) * π.expect (fun x => (u x) ^ (r - 1))) - 1) := by ring
    -- Convexity of t ↦ t^s for s < 0 or s > 1 gives π(h^s) ≥ 1!
    have hpow_ge1 : ∀ s : ℝ, (s < 0 ∨ 1 < s) → 1 ≤ π.expect (fun x => (h x) ^ s) := by
      intro s hs
      have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ => t ^ s) := by
        apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
        · intro t ht; exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioi] at ht
          exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioi] at ht
          have hev : deriv (fun y : ℝ => y ^ s) =ᶠ[nhds t] fun y => s * y ^ (s - 1) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
            exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).deriv
          have hd := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (ne_of_gt ht))).const_mul s
          exact (hd.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioi] at ht
          have hev : deriv (fun y : ℝ => y ^ s) =ᶠ[nhds t] fun y => s * y ^ (s - 1) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
            exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).deriv
          have hd := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (ne_of_gt ht))).const_mul s
          change 0 ≤ deriv (deriv (fun y : ℝ => y ^ s)) t
          rw [hev.deriv_eq, hd.deriv]
          have hcoeff : 0 ≤ s * (s - 1) := by
            rcases hs with hneg | hgt
            · nlinarith
            · nlinarith
          have hpow : 0 ≤ t ^ (s - 1 - 1) := le_of_lt (Real.rpow_pos_of_pos ht _)
          nlinarith
      have hj := hconv.map_sum_le (t := Finset.univ) (w := π.prob) (p := h)
        (fun x _ => π.nonneg x) π.sum_one (fun x _ => hh_pos x)
      have hsum_eq : ∑ x : α, π.prob x • h x = 1 := by simpa [Law.expect, smul_eq_mul] using hh_mean
      rw [hsum_eq, Real.one_rpow] at hj
      simpa [Law.expect, smul_eq_mul] using hj
    have hA_ge1 : 1 ≤ π.expect (fun x => (h x) ^ r⁻¹) := by
      refine hpow_ge1 r⁻¹ ?_
      rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · exact Or.inl (inv_lt_zero.mpr hneg)
      · exact Or.inr (one_lt_inv₀ hpos |>.mpr hr)
    have hC_ge1 : 1 ≤ π.expect (fun x => (h x) ^ (1 - r⁻¹)) := by
      refine hpow_ge1 (1 - r⁻¹) ?_
      rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · exact Or.inr (by linarith [inv_lt_zero.mpr hneg])
      · exact Or.inl (by linarith [one_lt_inv₀ hpos |>.mpr hr])
    -- Hence A * C - 1 ≥ A + C - 2 = π(W_r(h^{1/r}))!
    have hW_le : π.expect (fun x => costW r ((h x) ^ r⁻¹)) ≤
        π.expect (fun x => (h x) ^ r⁻¹) * π.expect (fun x => (h x) ^ (1 - r⁻¹)) - 1 := by
      have hW_eq : π.expect (fun x => costW r ((h x) ^ r⁻¹)) =
          π.expect (fun x => (h x) ^ r⁻¹) + π.expect (fun x => (h x) ^ (1 - r⁻¹)) - 2 := by
        have hpt : ∀ x, costW r ((h x) ^ r⁻¹) = (h x) ^ r⁻¹ + (h x) ^ (1 - r⁻¹) - h x - 1 := by
          intro x
          unfold costW
          have h1 : ((h x) ^ r⁻¹) ^ (r - 1) = (h x) ^ (1 - r⁻¹) := by
            rw [← Real.rpow_mul (le_of_lt (hh_pos x))]; congr 1; field_simp [hr0]
          have h2 : (h x) ^ r⁻¹ * (h x) ^ (1 - r⁻¹) = h x := by
            rw [← Real.rpow_add (hh_pos x)]; have : r⁻¹ + (1 - r⁻¹) = 1 := by ring
            rw [this, Real.rpow_one]
          rw [h1]; linarith
        simp_rw [hpt]
        have hfun : (fun x => (h x) ^ r⁻¹ + (h x) ^ (1 - r⁻¹) - h x - 1) =
            fun x => ((h x) ^ r⁻¹ + (h x) ^ (1 - r⁻¹)) - (h x + 1) := by ext x; ring
        rw [hfun, π.expect_sub, π.expect_add, π.expect_add, hh_mean, π.expect_const]
        ring
      rw [hW_eq]; nlinarith
    -- Pointwise: ψ(h x) ≤ r^2 * B(r) * W_r(h(x)^{1/r})!
    have hpt_J : ∀ x, psiEntropy (h x) ≤ r ^ 2 * scalarCostB r * costW r ((h x) ^ r⁻¹) := by
      intro x
      set y := (h x) ^ r⁻¹
      have hy_pos : 0 < y := Real.rpow_pos_of_pos (hh_pos x) _
      have hyr : y ^ r = h x := by
        dsimp only [y]; rw [← Real.rpow_mul (le_of_lt (hh_pos x)), inv_mul_cancel₀ hr0, Real.rpow_one]
      rw [← hyr]
      by_cases hy1 : y = 1
      · rw [hy1]; simp [psiEntropy, costW]
      · have hJ := costJ_le_scalarCostB hr hy_pos
        unfold costJ at hJ; simp only [hy1, hr0, ↓reduceIte] at hJ
        have hden : 0 < r ^ 2 * costW r y := mul_pos (sq_pos_of_ne_zero hr0) (costW_pos hr hy_pos hy1)
        rw [div_le_iff₀ hden] at hJ
        linarith
    have hent_le : π.expect (fun x => psiEntropy (h x)) ≤
        r ^ 2 * scalarCostB r * π.expect (fun x => costW r ((h x) ^ r⁻¹)) := by
      rw [← π.expect_smul]
      exact π.expect_mono hpt_J
    rw [hent_eq, hdir_eq]
    have hcoeff_nn : 0 ≤ r ^ 2 * scalarCostB r := mul_nonneg (sq_nonneg r) (le_of_lt (scalarCostB_pos hr))
    calc Z * π.expect (fun x => psiEntropy (h x))
        ≤ Z * (r ^ 2 * scalarCostB r * π.expect (fun x => costW r ((h x) ^ r⁻¹))) :=
          mul_le_mul_of_nonneg_left hent_le (le_of_lt hZ_pos)
      _ ≤ Z * (r ^ 2 * scalarCostB r *
            (π.expect (fun x => (h x) ^ r⁻¹) * π.expect (fun x => (h x) ^ (1 - r⁻¹)) - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_le hcoeff_nn) (le_of_lt hZ_pos)
      _ = scalarCostB r * (r ^ 2 *
            (Z * (π.expect (fun x => (h x) ^ r⁻¹) * π.expect (fun x => (h x) ^ (1 - r⁻¹)) - 1))) := by ring

end LemmaSeven

section SectionFiveStrictGap

/-- Pure calculus + polynomial asymptotics impossibility: `log y` cannot equal a rational function
`P₁(y) / P₂(y)` on any nonempty open interval `(u₁, u₂) ⊂ (0, ∞)`. -/
private lemma not_log_eq_rat_on_Ioo (P₁ P₂ : Polynomial ℝ) {u₁ u₂ : ℝ} (hu1 : 0 < u₁) (h12 : u₁ < u₂)
    (heq : ∀ y ∈ Set.Ioo u₁ u₂, P₂.eval y ≠ 0 ∧ Real.log y = P₁.eval y / P₂.eval y) :
    False := by
  -- Step 1: Differentiate on (u₁, u₂) to get Q = X * (P₁' * P₂ - P₁ * P₂') - P₂^2 = 0.
  let Q : Polynomial ℝ :=
    Polynomial.X * (Polynomial.derivative P₁ * P₂ - P₁ * Polynomial.derivative P₂) - P₂ ^ 2
  have hQ_zero_on : ∀ y ∈ Set.Ioo u₁ u₂, Q.eval y = 0 := by
    intro y hy
    have hopen : Set.Ioo u₁ u₂ ∈ nhds y := isOpen_Ioo.mem_nhds hy
    have hev : Real.log =ᶠ[nhds y] fun z => P₁.eval z / P₂.eval z := by
      filter_upwards [hopen] with z hz; exact (heq z hz).2
    have hlog_d : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log (ne_of_gt (lt_trans hu1 hy.1))
    have hrat_d : HasDerivAt (fun z => P₁.eval z / P₂.eval z)
        (((Polynomial.derivative P₁).eval y * P₂.eval y - P₁.eval y * (Polynomial.derivative P₂).eval y) /
          (P₂.eval y) ^ 2) y :=
      (poly_hasDerivAt P₁ y).fun_div (poly_hasDerivAt P₂ y) (heq y hy).1
    have hsame := hlog_d.unique (hrat_d.congr_of_eventuallyEq hev)
    have hy_ne : y ≠ 0 := ne_of_gt (lt_trans hu1 hy.1)
    have hP2_ne : P₂.eval y ≠ 0 := (heq y hy).1
    have hmul : y * ((Polynomial.derivative P₁).eval y * P₂.eval y -
        P₁.eval y * (Polynomial.derivative P₂).eval y) = (P₂.eval y) ^ 2 := by
      have h1 := (eq_div_iff (pow_ne_zero 2 hP2_ne)).mp hsame
      have h2 := congrArg (fun z => y * z) h1
      have h3 : y * (y⁻¹ * P₂.eval y ^ 2) = P₂.eval y ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul]
      linarith
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
    linarith
  have hQ_eq0 : Q = 0 := by
    by_contra hQne
    have hinf : (Set.Ioo u₁ u₂).Infinite := Set.Ioo_infinite h12
    have hsub : Set.Ioo u₁ u₂ ⊆ (Q.roots.toFinset : Set ℝ) := fun y hy => by
      simp [Polynomial.mem_roots hQne, Polynomial.IsRoot.def, hQ_zero_on y hy]
    exact hinf ((Q.roots.toFinset.finite_toSet).subset hsub)
  have hP2_ne0 : P₂ ≠ 0 := by
    intro h0
    have hy : (u₁ + u₂) / 2 ∈ Set.Ioo u₁ u₂ := ⟨by linarith, by linarith⟩
    exact (heq _ hy).1 (by rw [h0, Polynomial.eval_zero])
  have hQ_all : ∀ y : ℝ,
      y * ((Polynomial.derivative P₁).eval y * P₂.eval y -
        P₁.eval y * (Polynomial.derivative P₂).eval y) = (P₂.eval y) ^ 2 := by
    intro y
    have h0 : Q.eval y = 0 := by rw [hQ_eq0, Polynomial.eval_zero]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow] at h0
    linarith
  -- Step 2: Above M = 1 + ∑_{r ∈ roots(P₂)} |r|, P₂(y) ≠ 0, so h(y) = log y - P₁(y) / P₂(y)
  -- has derivative 0 and is therefore constant C on [M, ∞).
  let M : ℝ := 1 + ∑ r ∈ P₂.roots.toFinset, |r|
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    linarith [Finset.sum_nonneg (s := P₂.roots.toFinset) (fun r _ => abs_nonneg r)]
  have hP2_nz : ∀ y : ℝ, M ≤ y → P₂.eval y ≠ 0 := by
    intro y hy h0
    have hmem : y ∈ P₂.roots.toFinset := by
      simp [Polynomial.mem_roots hP2_ne0, Polynomial.IsRoot.def, h0]
    have hle : |y| ≤ ∑ r ∈ P₂.roots.toFinset, |r| :=
      Finset.single_le_sum (fun r _ => abs_nonneg r) hmem
    have : y ≤ |y| := le_abs_self y
    dsimp only [M] at hy
    linarith
  let h : ℝ → ℝ := fun y => Real.log y - P₁.eval y / P₂.eval y
  have hh_deriv0 : ∀ y : ℝ, M ≤ y → HasDerivAt h 0 y := by
    intro y hy
    have hy_pos : 0 < y := by linarith
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    have hP2y : P₂.eval y ≠ 0 := hP2_nz y hy
    have hd := (Real.hasDerivAt_log hy_ne).fun_sub
      ((poly_hasDerivAt P₁ y).fun_div (poly_hasDerivAt P₂ y) hP2y)
    have hval : y⁻¹ - ((Polynomial.derivative P₁).eval y * P₂.eval y -
        P₁.eval y * (Polynomial.derivative P₂).eval y) / (P₂.eval y) ^ 2 = 0 := by
      have hall := hQ_all y
      field_simp [hy_ne, hP2y]
      linarith
    rwa [hval] at hd
  have hh_const : ∀ y : ℝ, M ≤ y → h y = h M := by
    have hmono : MonotoneOn h (Set.Ici M) :=
      monotoneOn_of_deriv_nonneg (convex_Ici M)
        (fun y hy => (hh_deriv0 y hy).continuousAt.continuousWithinAt)
        (fun y hy => by rw [interior_Ici] at hy; exact (hh_deriv0 y (le_of_lt hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [interior_Ici] at hy; rw [(hh_deriv0 y (le_of_lt hy)).deriv])
    have hanti : AntitoneOn h (Set.Ici M) :=
      antitoneOn_of_deriv_nonpos (convex_Ici M)
        (fun y hy => (hh_deriv0 y hy).continuousAt.continuousWithinAt)
        (fun y hy => by rw [interior_Ici] at hy; exact (hh_deriv0 y (le_of_lt hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [interior_Ici] at hy; rw [(hh_deriv0 y (le_of_lt hy)).deriv])
    intro y hy
    exact le_antisymm (hanti (Set.mem_Ici.mpr (le_refl M)) (Set.mem_Ici.mpr hy) hy)
      (hmono (Set.mem_Ici.mpr (le_refl M)) (Set.mem_Ici.mpr hy) hy)
  -- Step 3: Set R = P₁ + C(h M) * P₂; then P₂(y) * log y = R(y) for all y ≥ M.
  let R : Polynomial ℝ := P₁ + Polynomial.C (h M) * P₂
  have hlog_eq_R : ∀ y : ℝ, M ≤ y → P₂.eval y * Real.log y = R.eval y := by
    intro y hy
    have h1 := hh_const y hy
    have hP2y : P₂.eval y ≠ 0 := hP2_nz y hy
    have h2 : Real.log y = P₁.eval y / P₂.eval y + h M := by dsimp only [h] at h1; linarith
    simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [h2, mul_add, mul_div_cancel₀ _ hP2y]
    ring
  -- Helper: for any polynomial P and any d ≥ P.natDegree, P(y) / y^d → P.coeff d as y → ∞.
  have hpoly_lim : ∀ (P : Polynomial ℝ) (d : ℕ), P.natDegree ≤ d →
      Filter.Tendsto (fun y : ℝ => P.eval y / y ^ d) Filter.atTop (nhds (P.coeff d)) := by
    intro P d hd
    have hrew : ∀ y : ℝ, y ≠ 0 →
        P.eval y / y ^ d = ∑ i ∈ Finset.range (d + 1), P.coeff i * (y ^ i / y ^ d) := by
      intro y _
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hev : (fun y : ℝ => P.eval y / y ^ d) =ᶠ[Filter.atTop]
        fun y => ∑ i ∈ Finset.range (d + 1), P.coeff i * (y ^ i / y ^ d) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      exact hrew y (ne_of_gt hy)
    refine Filter.Tendsto.congr' hev.symm ?_
    have hsum : P.coeff d = ∑ i ∈ Finset.range (d + 1), if i = d then P.coeff d else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d]; simp
    rw [hsum]
    refine tendsto_finsetSum (Finset.range (d + 1)) fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hid : i = d
    · subst hid
      simp only [↓reduceIte]
      have hev1 : (fun y : ℝ => P.coeff i * (y ^ i / y ^ i)) =ᶠ[Filter.atTop] fun _ => P.coeff i := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        rw [div_self (pow_ne_zero i (ne_of_gt hy)), mul_one]
      exact tendsto_const_nhds.congr' hev1.symm
    · simp only [hid, ↓reduceIte]
      have hpos : 0 < d - i := by omega
      have hev0 : (fun y : ℝ => P.coeff i * (y ^ i / y ^ d)) =ᶠ[Filter.atTop]
          fun y => P.coeff i / y ^ (d - i) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        have hpow : y ^ d = y ^ i * y ^ (d - i) := by rw [← pow_add]; congr 1; omega
        rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero i (ne_of_gt hy)), one_div, div_eq_mul_inv]
      refine Filter.Tendsto.congr' hev0.symm ?_
      have hpow_top : Filter.Tendsto (fun y : ℝ => y ^ (d - i)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono' Filter.atTop
          (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
              exact le_self_pow₀ hy (Nat.ne_of_gt hpos))
          Filter.tendsto_id
      exact tendsto_const_nhds.div_atTop hpow_top
  -- Helper: log y / y → 0 as y → ∞ (from log √y ≤ √y, so log y / y ≤ 2 / √y).
  have hlog_div_y : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
    have hsqrt_top : Filter.Tendsto (fun y : ℝ => y ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      refine ⟨max 1 (B ^ 2), fun y hy => ?_⟩
      have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
      have hyB : B ^ 2 ≤ y := le_trans (le_max_right _ _) hy
      have hy_pos : 0 < y := by linarith
      have hsq : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
        rw [← Real.rpow_add hy_pos]; norm_num
      have hpos : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy_pos _
      nlinarith
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop hsqrt_top :
      Filter.Tendsto (fun y : ℝ => (2 : ℝ) / y ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0))
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      exact div_nonneg (Real.log_nonneg hy) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      have hy_pos : 0 < y := by linarith
      have h1 : Real.log (y ^ (1 / 2 : ℝ)) ≤ y ^ (1 / 2 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / 2))
        linarith
      rw [Real.log_rpow hy_pos] at h1
      have h2 : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by linarith
      have hsq : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
        rw [← Real.rpow_add hy_pos]; norm_num
      rw [div_le_div_iff₀ hy_pos (Real.rpow_pos_of_pos hy_pos (1 / 2))]
      nlinarith [h2, hsq, Real.rpow_pos_of_pos hy_pos (1 / 2)]
  -- Step 4: Degree dichotomy on R.natDegree vs P₂.natDegree!
  by_cases hdeg : P₂.natDegree < R.natDegree
  · -- Divide P₂(y) * log y = R(y) by y^(R.natDegree): LHS → 0, RHS → R.leadingCoeff ≠ 0!
    have hR_ne0 : R ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have hR_lim : Filter.Tendsto (fun y : ℝ => R.eval y / y ^ R.natDegree) Filter.atTop
        (nhds R.leadingCoeff) := hpoly_lim R R.natDegree (le_refl _)
    have hP2_lim : Filter.Tendsto (fun y : ℝ => P₂.eval y / y ^ (R.natDegree - 1)) Filter.atTop
        (nhds (P₂.coeff (R.natDegree - 1))) := hpoly_lim P₂ (R.natDegree - 1) (by omega)
    have hLHS_lim : Filter.Tendsto
        (fun y : ℝ => (P₂.eval y / y ^ (R.natDegree - 1)) * (Real.log y / y)) Filter.atTop (nhds 0) := by
      simpa using hP2_lim.mul hlog_div_y
    have hev : (fun y : ℝ => R.eval y / y ^ R.natDegree) =ᶠ[Filter.atTop]
        fun y => (P₂.eval y / y ^ (R.natDegree - 1)) * (Real.log y / y) := by
      filter_upwards [Filter.eventually_ge_atTop M] with y hy
      rw [← hlog_eq_R y hy]
      have hpow : y ^ R.natDegree = y ^ (R.natDegree - 1) * y := by
        have h1 : R.natDegree = (R.natDegree - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
      rw [hpow]; ring
    have h0 := tendsto_nhds_unique (hR_lim.congr' hev) hLHS_lim
    exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne0 h0
  · -- R.natDegree ≤ P₂.natDegree: log y = (R(y)/y^d) / (P₂(y)/y^d) converges to a finite limit,
    -- contradicting log y → +∞!
    have hle : R.natDegree ≤ P₂.natDegree := not_lt.mp hdeg
    have hR_lim := hpoly_lim R P₂.natDegree hle
    have hP2_lim : Filter.Tendsto (fun y : ℝ => P₂.eval y / y ^ P₂.natDegree) Filter.atTop
        (nhds P₂.leadingCoeff) := hpoly_lim P₂ P₂.natDegree (le_refl _)
    have hlog_lim : Filter.Tendsto Real.log Filter.atTop (nhds (R.coeff P₂.natDegree / P₂.leadingCoeff)) := by
      have hdiv := hR_lim.div hP2_lim (Polynomial.leadingCoeff_ne_zero.mpr hP2_ne0)
      have hev : (fun y : ℝ => (R.eval y / y ^ P₂.natDegree) / (P₂.eval y / y ^ P₂.natDegree)) =ᶠ[Filter.atTop]
          Real.log := by
        filter_upwards [Filter.eventually_ge_atTop M] with y hy
        have hy_pos : 0 < y := by linarith
        have hP2y : P₂.eval y ≠ 0 := hP2_nz y hy
        have hpow_ne : y ^ P₂.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt hy_pos)
        rw [← hlog_eq_R y hy]
        field_simp [hP2y, hpow_ne]
      exact hdiv.congr' hev
    set L : ℝ := R.coeff P₂.natDegree / P₂.leadingCoeff
    have hev_lt := (tendsto_order.mp hlog_lim).2 (L + 1) (by linarith)
    rcases Filter.eventually_atTop.mp hev_lt with ⟨B, hB⟩
    let y₀ : ℝ := max B (Real.exp (L + 2))
    have hlt := hB y₀ (le_max_left _ _)
    have hge : L + 2 ≤ Real.log y₀ := by
      have := Real.log_le_log (Real.exp_pos (L + 2)) (le_max_right B (Real.exp (L + 2)))
      rwa [Real.log_exp] at this
    linarith

/-- Section 5 strict separation: for every finite `q < p < 1`, `τ(p, q) < I_{p,q}`. -/
theorem integratedCostI_gt_tau {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    tau p q < integratedCostI p q := by
  have hB_cont : ContinuousOn scalarCostB (Set.Icc q p) := (scalarCostB_continuousOn (le_of_lt hqp) hp1).1
  by_cases hconj : IsConjugate p q
  · -- Conjugate case: B(r) > 1 / (2(1 - r)) for all r ≠ 0, and ∫_q^p dr / (2(1-r)) = τ(p, q)!
    have hρ_eq : rhoStar p q = rhoZero p q := (rhoStar_eq_rhoZero_iff_conjugate hqp hp1).mpr hconj
    have hlocal_int : ∫ r in q..p, (2 * (1 - r))⁻¹ = tau p q := by
      let F : ℝ → ℝ := fun r => -(1 / 2) * Real.log (1 - r)
      have hFd : ∀ r ∈ Set.uIcc q p, HasDerivAt F ((2 * (1 - r))⁻¹) r := by
        intro r hr
        rw [Set.uIcc_of_le (le_of_lt hqp)] at hr
        have h1r : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hr.2 hp1))
        have h1 : HasDerivAt (fun s => 1 - s) (-1) r := by
          simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
        have h2 := (h1.log h1r).const_mul (-(1 / 2 : ℝ))
        have hsimp : -(1 / 2) * (-1 / (1 - r)) = (2 * (1 - r))⁻¹ := by field_simp [h1r]
        rwa [hsimp] at h2
      have hcont : ContinuousOn (fun r : ℝ => (2 * (1 - r))⁻¹) (Set.uIcc q p) := by
        rw [Set.uIcc_of_le (le_of_lt hqp)]
        intro r hr
        exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).inv₀
          (ne_of_gt (show 0 < 2 * (1 - r) by linarith [hr.2])) |>.continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hcont.intervalIntegrable]
      simp only [F, tau, hρ_eq, rhoZero]
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have h1q : 0 < 1 - q := sub_pos.mpr (lt_trans hqp hp1)
      rw [Real.log_sqrt (le_of_lt (div_pos h1p h1q)), Real.log_div (ne_of_gt h1p) (ne_of_gt h1q)]
      ring
    have hdiff_cont : ContinuousOn (fun r => scalarCostB r - (2 * (1 - r))⁻¹) (Set.Icc q p) := by
      refine hB_cont.sub ?_
      intro r hr
      exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).inv₀
        (ne_of_gt (show 0 < 2 * (1 - r) by linarith [hr.2]))).continuousWithinAt
    have hdiff_nn : ∀ r ∈ Set.Icc q p, 0 ≤ scalarCostB r - (2 * (1 - r))⁻¹ := fun r hr =>
      sub_nonneg.mpr (scalarCostB_ge_local (lt_of_le_of_lt hr.2 hp1))
    -- Pick a nonzero point r₀ ∈ (q, p)!
    have hex_nz : ∃ r₀ ∈ Set.Icc q p, 0 < scalarCostB r₀ - (2 * (1 - r₀))⁻¹ := by
      let m := (q + p) / 2
      by_cases hm0 : m = 0
      · refine ⟨(m + p) / 2, ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩, ?_⟩
        exact sub_pos.mpr (scalarCostB_gt_local (by dsimp only [m]; linarith) (by dsimp only [m] at hm0 ⊢; linarith))
      · refine ⟨m, ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩, ?_⟩
        exact sub_pos.mpr (scalarCostB_gt_local (by dsimp only [m]; linarith) hm0)
    have hpos_int : 0 < ∫ r in q..p, (scalarCostB r - (2 * (1 - r))⁻¹) :=
      intervalIntegral.integral_pos hqp hdiff_cont (fun r hr => hdiff_nn r ⟨le_of_lt hr.1, hr.2⟩) hex_nz
    have hcont_loc : ContinuousOn (fun r : ℝ => (2 * (1 - r))⁻¹) (Set.uIcc q p) := by
      rw [Set.uIcc_of_le (le_of_lt hqp)]
      intro r hr
      exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).inv₀
        (ne_of_gt (show 0 < 2 * (1 - r) by linarith [hr.2]))).continuousWithinAt
    have hB_int : IntervalIntegrable scalarCostB MeasureTheory.volume q p := by
      apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le (le_of_lt hqp)]
    rw [intervalIntegral.integral_sub hB_int hcont_loc.intervalIntegrable, hlocal_int] at hpos_int
    unfold integratedCostI; linarith
  · -- Nonconjugate case: ρ_* < ρ₀!
    have hB_int : IntervalIntegrable scalarCostB MeasureTheory.volume q p := by
      apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le (le_of_lt hqp)]
    -- Helper: for any z > 0, z ≠ 1, the path x(r) = 1 + (z - 1) exp(-∫_r^p B(v) dv)
    -- has d/dr Ψ_r(x(r)) = W_r(x(r)) (B(r) - J_r(x(r))) ≥ 0 on [q, p] \ {0}!
    have hpath_props : ∀ z : ℝ, 0 < z → z ≠ 1 →
        let x : ℝ → ℝ := fun r => 1 + (z - 1) * Real.exp (-(∫ v in r..p, scalarCostB v))
        (∀ r ∈ Set.Icc q p, 0 < x r ∧ x r ≠ 1) ∧
        (∀ r ∈ Set.Ioo q p, HasDerivAt x ((x r - 1) * scalarCostB r) r) ∧
        (∀ r ∈ Set.Ioo q p, r ≠ 0 →
          HasDerivAt (fun s => psiR s (x s)) (costW r (x r) * (scalarCostB r - costJ r (x r))) r) ∧
        ContinuousOn (fun r => psiR r (x r)) (Set.Icc q p) ∧
        MonotoneOn (fun r => psiR r (x r)) (Set.Icc q p) := by
      intro z hz hz1 x
      have hx_dom : ∀ r ∈ Set.Icc q p, 0 < x r ∧ x r ≠ 1 := by
        intro r hr
        have hint_nn : 0 ≤ ∫ v in r..p, scalarCostB v :=
          intervalIntegral.integral_nonneg hr.2 (fun v hv => le_of_lt (scalarCostB_pos (lt_of_le_of_lt hv.2 hp1)))
        have hexp_pos : 0 < Real.exp (-(∫ v in r..p, scalarCostB v)) := Real.exp_pos _
        have hexp_le1 : Real.exp (-(∫ v in r..p, scalarCostB v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        refine ⟨?_, ?_⟩
        · dsimp only [x]
          have : 1 + (z - 1) * Real.exp (-(∫ v in r..p, scalarCostB v)) =
              (1 - Real.exp (-(∫ v in r..p, scalarCostB v))) +
                Real.exp (-(∫ v in r..p, scalarCostB v)) * z := by ring
          rw [this]; nlinarith
        · dsimp only [x]
          intro h1
          have hmul0 : (z - 1) * Real.exp (-(∫ v in r..p, scalarCostB v)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul0 with h | h
          · exact hz1 (by linarith)
          · exact ne_of_gt hexp_pos h
      have hx_deriv : ∀ r ∈ Set.Ioo q p, HasDerivAt x ((x r - 1) * scalarCostB r) r := by
        intro r hr
        have hr_icc : r ∈ Set.Icc q p := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
        have hint_eq : ∀ s ∈ Set.Icc q p, -(∫ v in s..p, scalarCostB v) =
            (∫ v in q..s, scalarCostB v) - integratedCostI p q := by
          intro s hs
          have hi1 : IntervalIntegrable scalarCostB MeasureTheory.volume q s :=
            hB_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hs.1 hs.2))
          have hi2 : IntervalIntegrable scalarCostB MeasureTheory.volume s p :=
            hB_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.1 hs.2) Set.right_mem_uIcc)
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          unfold integratedCostI; linarith
        have hprim_d : HasDerivAt (fun s => ∫ v in q..s, scalarCostB v) (scalarCostB r) r := by
          have hcont_r : ContinuousAt scalarCostB r :=
            hB_cont.continuousAt (Icc_mem_nhds hr.1 hr.2)
          exact intervalIntegral.integral_hasDerivAt_right
            (hB_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr_icc.1 hr_icc.2)))
            ((hB_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
            hcont_r
        have hexp_d : HasDerivAt (fun s => Real.exp ((∫ v in q..s, scalarCostB v) - integratedCostI p q))
            (Real.exp (-(∫ v in r..p, scalarCostB v)) * scalarCostB r) r := by
          have h1 := (hprim_d.sub_const (integratedCostI p q)).exp
          rwa [← hint_eq r hr_icc] at h1
        have hx_d0 := (hexp_d.const_mul (z - 1)).const_add 1
        have hev : x =ᶠ[nhds r] fun s => 1 + (z - 1) * Real.exp ((∫ v in q..s, scalarCostB v) - integratedCostI p q) := by
          filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
          simp only [x, hint_eq s hs]
        have hsimp : (z - 1) * (Real.exp (-(∫ v in r..p, scalarCostB v)) * scalarCostB r) =
            (x r - 1) * scalarCostB r := by dsimp only [x]; ring
        rw [hsimp] at hx_d0
        exact hx_d0.congr_of_eventuallyEq hev
      have hx_cont : ContinuousOn x (Set.Icc q p) := by
        have hint_eq : ∀ s ∈ Set.Icc q p, x s =
            1 + (z - 1) * Real.exp ((∫ v in q..s, scalarCostB v) - integratedCostI p q) := by
          intro s hs
          have hi1 : IntervalIntegrable scalarCostB MeasureTheory.volume q s :=
            hB_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hs.1 hs.2))
          have hi2 : IntervalIntegrable scalarCostB MeasureTheory.volume s p :=
            hB_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.1 hs.2) Set.right_mem_uIcc)
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          dsimp only [x, integratedCostI]; congr 3; linarith
        refine ContinuousOn.congr ?_ hint_eq
        have hprim := intervalIntegral.continuousOn_primitive_interval' hB_int Set.left_mem_uIcc
        have hsub : Set.Icc q p ⊆ Set.uIcc q p := by rw [Set.uIcc_of_le (le_of_lt hqp)]
        exact continuousOn_const.add
          (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ((hprim.mono hsub).sub continuousOn_const)))
      have hpsi_deriv : ∀ r ∈ Set.Ioo q p, r ≠ 0 →
          HasDerivAt (fun s => psiR s (x s)) (costW r (x r) * (scalarCostB r - costJ r (x r))) r := by
        intro r hr hr0
        have hr_icc : r ∈ Set.Icc q p := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
        have ⟨hxpos, hxne1⟩ := hx_dom r hr_icc
        have hxd := hx_deriv r hr
        -- Compute d/ds (x s)^s = (x r)^r * (log(x r) + r * x'(r) / x r)!
        have hpow_d : HasDerivAt (fun s => (x s) ^ s)
            ((x r) ^ r * (Real.log (x r) + r * ((x r - 1) * scalarCostB r) / x r)) r := by
          have hlog_d : HasDerivAt (fun s => s * Real.log (x s))
              (1 * Real.log (x r) + r * (((x r - 1) * scalarCostB r) / x r)) r :=
            (hasDerivAt_id r).fun_mul (hxd.log (ne_of_gt hxpos))
          have hexp_d := hlog_d.exp
          have hev : (fun s => (x s) ^ s) =ᶠ[nhds r] fun s => Real.exp (s * Real.log (x s)) := by
            filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
            rw [Real.rpow_def_of_pos (hx_dom s hs).1, mul_comm]
          have hval : Real.exp (r * Real.log (x r)) *
              (1 * Real.log (x r) + r * (((x r - 1) * scalarCostB r) / x r)) =
              (x r) ^ r * (Real.log (x r) + r * ((x r - 1) * scalarCostB r) / x r) := by
            rw [mul_comm r, ← Real.rpow_def_of_pos hxpos]; ring
          rw [hval] at hexp_d
          exact hexp_d.congr_of_eventuallyEq hev
        have hF_d : HasDerivAt (fun s => ((x s) ^ s - 1) / s)
            (((x r) ^ r * (Real.log (x r) + r * ((x r - 1) * scalarCostB r) / x r) * r -
              ((x r) ^ r - 1) * 1) / r ^ 2) r :=
          (hpow_d.sub_const 1).fun_div (hasDerivAt_id r) hr0
        have hev_psi : (fun s => psiR s (x s)) =ᶠ[nhds r] fun s => x s - 1 - ((x s) ^ s - 1) / s := by
          filter_upwards [isOpen_ne.mem_nhds hr0] with s hs
          simp [psiR, powerF, hs]
        have htot := (hxd.sub_const 1).fun_sub hF_d
        have hval : (x r - 1) * scalarCostB r -
            ((x r) ^ r * (Real.log (x r) + r * ((x r - 1) * scalarCostB r) / x r) * r -
              ((x r) ^ r - 1) * 1) / r ^ 2 =
            costW r (x r) * (scalarCostB r - costJ r (x r)) := by
          unfold costJ; simp only [hxne1, hr0, ↓reduceIte]
          have hWpos : 0 < costW r (x r) := costW_pos (lt_trans hr.2 hp1) hxpos hxne1
          have hWne : costW r (x r) ≠ 0 := ne_of_gt hWpos
          have hxne : x r ≠ 0 := ne_of_gt hxpos
          have hlogr : Real.log ((x r) ^ r) = r * Real.log (x r) := Real.log_rpow hxpos r
          have hRHS_simp : costW r (x r) * (scalarCostB r - psiEntropy ((x r) ^ r) / (r ^ 2 * costW r (x r))) =
              costW r (x r) * scalarCostB r - psiEntropy ((x r) ^ r) / r ^ 2 := by
            field_simp [hWne, hr0]
          rw [hRHS_simp]
          unfold psiEntropy costW
          rw [hlogr]
          have hpow2 : (x r) ^ (r - 1) * x r = (x r) ^ r := by
            rw [← Real.rpow_add_one hxne]; congr 1; ring
          field_simp [hr0, hxne]
          rw [← hpow2]
          ring
        rw [hval] at htot
        exact htot.congr_of_eventuallyEq hev_psi
      have hpsi_cont : ContinuousOn (fun r => psiR r (x r)) (Set.Icc q p) := by
        -- Use powerF r y = log y * ∫_0^1 y^(r u) du!
        have hrew : Set.EqOn (fun r => psiR r (x r))
            (fun r => x r - 1 - Real.log (x r) * ∫ u in (0 : ℝ)..1, (x r) ^ (r * u)) (Set.Icc q p) := by
          intro r hr
          have hxpos := (hx_dom r hr).1
          unfold psiR powerF
          by_cases hr0 : r = 0
          · subst hr0; simp
          · simp only [hr0, ↓reduceIte]
            have h1 := rpow_sub_one_eq_integral r hxpos
            rw [h1]; field_simp [hr0]
        refine ContinuousOn.congr ?_ hrew
        have hlogx : ContinuousOn (fun r => Real.log (x r)) (Set.Icc q p) :=
          fun r hr => ((hx_cont r hr).log (ne_of_gt (hx_dom r hr).1))
        -- Integral is continuous on [q, p]!
        have hxm : ∃ m M : ℝ, 0 < m ∧ ∀ r ∈ Set.Icc q p, x r ∈ Set.Icc m M := by
          rcases isCompact_Icc.exists_isMinOn ⟨q, ⟨le_refl q, le_of_lt hqp⟩⟩ hx_cont with ⟨r₁, hr₁, hmin⟩
          rcases isCompact_Icc.exists_isMaxOn ⟨q, ⟨le_refl q, le_of_lt hqp⟩⟩ hx_cont with ⟨r₂, hr₂, hmax⟩
          exact ⟨x r₁, x r₂, (hx_dom r₁ hr₁).1, fun r hr => ⟨hmin hr, hmax hr⟩⟩
        rcases hxm with ⟨m, M, hm_pos, hx_box⟩
        let S : Set (ℝ × ℝ) := Set.Icc q p ×ˢ Set.Icc m M
        have hI_cont : ContinuousOn (fun w : ℝ × ℝ => ∫ u in (0 : ℝ)..1, w.2 ^ (w.1 * u)) S := by
          refine continuousOn_param_integral (isCompact_Icc.prod isCompact_Icc)
            (fun q => q.1.2 ^ (q.1.1 * q.2)) ?_
          intro ⟨⟨r, y⟩, u⟩ ⟨hmem, _⟩
          have hy_pos : 0 < y := lt_of_lt_of_le hm_pos hmem.2.1
          have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.2) ((r, y), u) :=
            continuous_snd.continuousAt.comp continuous_fst.continuousAt
          have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.1 * q.2) ((r, y), u) :=
            (continuous_fst.continuousAt.comp continuous_fst.continuousAt).mul continuous_snd.continuousAt
          exact (h1.rpow h2 (Or.inl (ne_of_gt hy_pos))).continuousWithinAt
        have hI_comp : ContinuousOn (fun r => ∫ u in (0 : ℝ)..1, (x r) ^ (r * u)) (Set.Icc q p) :=
          hI_cont.comp (continuousOn_id.prodMk hx_cont) (fun r hr => ⟨hr, hx_box r hr⟩)
        exact (hx_cont.sub continuousOn_const).sub (hlogx.mul hI_comp)
      -- Monotonicity on [q, p] by splitting at 0 if 0 ∈ (q, p)!
      have hmono_sub : ∀ a b : ℝ, q ≤ a → a ≤ b → b ≤ p → (0 : ℝ) ∉ Set.Ioo a b →
          MonotoneOn (fun r => psiR r (x r)) (Set.Icc a b) := by
        intro a b ha hab hb hno0
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
        · exact hpsi_cont.mono (fun r hr => ⟨le_trans ha hr.1, le_trans hr.2 hb⟩)
        · intro r hr
          rw [interior_Icc] at hr
          have hr0 : r ≠ 0 := fun h0 => hno0 (h0 ▸ hr)
          exact (hpsi_deriv r ⟨lt_of_le_of_lt ha hr.1, lt_of_lt_of_le hr.2 hb⟩ hr0).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          have hr0 : r ≠ 0 := fun h0 => hno0 (h0 ▸ hr)
          have hr_qp : r ∈ Set.Ioo q p := ⟨lt_of_le_of_lt ha hr.1, lt_of_lt_of_le hr.2 hb⟩
          rw [(hpsi_deriv r hr_qp hr0).deriv]
          have hr1 : r < 1 := lt_trans hr_qp.2 hp1
          have hxpos := (hx_dom r ⟨le_of_lt hr_qp.1, le_of_lt hr_qp.2⟩).1
          exact mul_nonneg (costW_nonneg hr1 hxpos) (sub_nonneg.mpr (costJ_le_scalarCostB hr1 hxpos))
      have hmono : MonotoneOn (fun r => psiR r (x r)) (Set.Icc q p) := by
        by_cases h0 : (0 : ℝ) ∈ Set.Ioo q p
        · have hL := hmono_sub q 0 (le_refl q) (le_of_lt h0.1) (le_of_lt h0.2) (fun h => lt_irrefl 0 h.2)
          have hR := hmono_sub 0 p (le_of_lt h0.1) (le_of_lt h0.2) (le_refl p) (fun h => lt_irrefl 0 h.1)
          intro r₁ hr₁ r₂ hr₂ h12
          rcases le_total r₁ 0 with h1 | h1
          · rcases le_total r₂ 0 with h2 | h2
            · exact hL ⟨hr₁.1, h1⟩ ⟨hr₂.1, h2⟩ h12
            · exact le_trans (hL ⟨hr₁.1, h1⟩ ⟨le_of_lt h0.1, le_refl 0⟩ h1)
                (hR ⟨le_refl 0, le_of_lt h0.2⟩ ⟨h2, hr₂.2⟩ h2)
          · exact hR ⟨h1, hr₁.2⟩ ⟨le_trans h1 h12, hr₂.2⟩ h12
        · exact hmono_sub q p (le_refl q) (le_of_lt hqp) (le_refl p) h0
      exact ⟨hx_dom, hx_deriv, hpsi_deriv, hpsi_cont, hmono⟩
    -- Step 1: I_{p,q} ≥ τ(p, q) since exp(-I_{p,q}) ∈ feasibleSet p q!
    have hI_nn : 0 ≤ integratedCostI p q :=
      intervalIntegral.integral_nonneg (le_of_lt hqp) (fun v hv => le_of_lt (scalarCostB_pos (lt_of_le_of_lt hv.2 hp1)))
    have hfeas : Real.exp (-integratedCostI p q) ∈ feasibleSet p q := by
      refine ⟨⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩, fun z hz => ?_⟩
      by_cases hz1 : z = 1
      · subst hz1; simp [deltaRho, psiR_one]
      · have hmono := (hpath_props z hz hz1).2.2.2.2
        have hle := hmono ⟨le_refl q, le_of_lt hqp⟩ ⟨le_of_lt hqp, le_refl p⟩ (le_of_lt hqp)
        simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, add_sub_cancel] at hle
        rw [mul_comm (z - 1)] at hle
        unfold deltaRho integratedCostI
        linarith
    have hexp_le : Real.exp (-integratedCostI p q) ≤ rhoStar p q :=
      ((mem_feasibleSet_iff hqp hp1).mp hfeas).2
    have hI_ge_τ : tau p q ≤ integratedCostI p q := by
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at hlog
      unfold tau; linarith
    -- Step 2: Exclude equality I_{p,q} = τ(p, q)!
    rcases eq_or_lt_of_le hI_ge_τ with hEq | hStrict
    · exfalso
      rcases exists_unique_contact hqp hp1 hconj with ⟨xstar, ⟨hxstar_pos, hxstar_ne1, hΔ0, _⟩, _⟩
      let x : ℝ → ℝ := fun r => 1 + (xstar - 1) * Real.exp (-(∫ v in r..p, scalarCostB v))
      have ⟨hx_dom, hx_deriv, hpsi_deriv, hpsi_cont, hmono⟩ := hpath_props xstar hxstar_pos hxstar_ne1
      -- Endpoints coincide: psiR q (x q) = psiR p (x p)!
      have hend : psiR q (x q) = psiR p (x p) := by
        have hxp : x p = xstar := by simp [x]
        have hxq : x q = 1 + rhoStar p q * (xstar - 1) := by
          dsimp only [x]
          have h1 : Real.exp (-(∫ v in q..p, scalarCostB v)) = rhoStar p q := by
            have : ∫ v in q..p, scalarCostB v = tau p q := hEq.symm
            rw [this]; unfold tau; rw [neg_neg, Real.exp_log (rhoStar_pos hqp hp1)]
          rw [h1]; ring
        rw [hxp, hxq]
        unfold deltaRho at hΔ0; linarith
      set C : ℝ := psiR p (x p)
      have hpsi_const : ∀ r ∈ Set.Icc q p, psiR r (x r) = C := fun r hr =>
        le_antisymm (hmono hr ⟨le_of_lt hqp, le_refl p⟩ hr.2)
          (hend ▸ hmono ⟨le_refl q, le_of_lt hqp⟩ hr hr.1)
      -- Pick a nonempty open subinterval (a₀, b₀) ⊆ (q, p) avoiding 0!
      have hex_sub : ∃ a₀ b₀ : ℝ, q < a₀ ∧ a₀ < b₀ ∧ b₀ < p ∧ (0 : ℝ) ∉ Set.Icc a₀ b₀ := by
        by_cases hp0 : 0 < p
        · let s := max q 0
          have hsp : s < p := max_lt hqp hp0
          refine ⟨s + (p - s) / 3, s + 2 * (p - s) / 3, ?_, ?_, ?_, ?_⟩
          · linarith [le_max_left q 0]
          · linarith
          · linarith
          · intro h; linarith [le_max_right q 0, h.1]
        · refine ⟨q + (p - q) / 3, q + 2 * (p - q) / 3, by linarith, by linarith, by linarith, ?_⟩
          intro h; linarith [h.2]
      rcases hex_sub with ⟨a₀, b₀, hqa0, ha0b0, hb0p, hno0⟩
      -- On (a₀, b₀): J_r(x r) = B(r), ∂_y J_r(x r) = 0, and d/dr W_r(x r) = 0!
      have hJ_eq_B : ∀ r ∈ Set.Ioo a₀ b₀, costJ r (x r) = scalarCostB r := by
        intro r hr
        have hr_qp : r ∈ Set.Ioo q p := ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩
        have hr0 : r ≠ 0 := fun h0 => hno0 ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hd0 : HasDerivAt (fun s => psiR s (x s)) 0 r := by
          have hev : (fun s => psiR s (x s)) =ᶠ[nhds r] fun _ => C := by
            filter_upwards [Icc_mem_nhds hr_qp.1 hr_qp.2] with s hs; exact hpsi_const s hs
          exact (hasDerivAt_const r C).congr_of_eventuallyEq hev
        have hzero := (hpsi_deriv r hr_qp hr0).unique hd0
        have hWpos : 0 < costW r (x r) :=
          costW_pos (lt_trans hr_qp.2 hp1) (hx_dom r ⟨le_of_lt hr_qp.1, le_of_lt hr_qp.2⟩).1
            (hx_dom r ⟨le_of_lt hr_qp.1, le_of_lt hr_qp.2⟩).2
        rcases mul_eq_zero.mp hzero with hW0 | hB0
        · exact absurd hW0 (ne_of_gt hWpos)
        · linarith
      have hW_deriv0 : ∀ r ∈ Set.Ioo a₀ b₀, HasDerivAt (fun s => costW s (x s)) 0 r := by
        intro r hr
        have hr_qp : r ∈ Set.Ioo q p := ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩
        have hr_icc : r ∈ Set.Icc q p := ⟨le_of_lt hr_qp.1, le_of_lt hr_qp.2⟩
        have hr0 : r ≠ 0 := fun h0 => hno0 ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hr1 : r < 1 := lt_trans hr_qp.2 hp1
        have ⟨hxpos, hxne1⟩ := hx_dom r hr_icc
        -- Compute ∂_y W_r(y) = (1 - y^(r - 1)) - (y - 1)(r - 1) y^(r - 2)
        let dWy : ℝ := (1 - (x r) ^ (r - 1)) - (x r - 1) * ((r - 1) * (x r) ^ (r - 2))
        have hWy_d : HasDerivAt (fun y => costW r y) dWy (x r) := by
          have h1 : HasDerivAt (fun y => y - 1) 1 (x r) := by simpa using (hasDerivAt_id (x r)).sub_const 1
          have h2 : HasDerivAt (fun y => 1 - y ^ (r - 1)) (-((r - 1) * (x r) ^ (r - 2))) (x r) := by
            have hrp : HasDerivAt (fun y => y ^ (r - 1)) ((r - 1) * (x r) ^ (r - 1 - 1)) (x r) :=
              Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
            have hsub := (hasDerivAt_const (x r) (1 : ℝ)).fun_sub hrp
            have he : r - 1 - 1 = r - 2 := by ring
            have hsimp : 0 - (r - 1) * (x r) ^ (r - 1 - 1) = -((r - 1) * (x r) ^ (r - 2)) := by rw [he]; ring
            rwa [hsimp] at hsub
          have hprod := h1.fun_mul h2
          have hsimp : 1 * (1 - (x r) ^ (r - 1)) + (x r - 1) * -((r - 1) * (x r) ^ (r - 2)) = dWy := by
            dsimp only [dWy]; ring
          rwa [hsimp] at hprod
        -- Differentiate y ↦ psiEntropy(y^r) - r^2 * B(r) * W_r(y) at the interior maximizer y = x r!
        have hmax_y : IsLocalMax (fun y => psiEntropy (y ^ r) - r ^ 2 * scalarCostB r * costW r y) (x r) := by
          filter_upwards [isOpen_Ioi.mem_nhds hxpos] with y hy
          have hval_xr : psiEntropy ((x r) ^ r) - r ^ 2 * scalarCostB r * costW r (x r) = 0 := by
            have hJ := hJ_eq_B r hr
            have hxne1' : x r ≠ 1 := hxne1
            unfold costJ at hJ; simp only [hxne1', hr0, ↓reduceIte] at hJ
            have hden : r ^ 2 * costW r (x r) ≠ 0 :=
              mul_ne_zero (pow_ne_zero 2 hr0) (ne_of_gt (costW_pos hr1 hxpos hxne1'))
            have h1 := (div_eq_iff hden).mp hJ
            linarith
          rw [hval_xr]
          by_cases hy1 : y = 1
          · subst hy1; simp [psiEntropy, costW]
          · have hJ := costJ_le_scalarCostB hr1 hy
            unfold costJ at hJ; simp only [hy1, hr0, ↓reduceIte] at hJ
            have hden : 0 < r ^ 2 * costW r y := mul_pos (sq_pos_of_ne_zero hr0) (costW_pos hr1 hy hy1)
            rw [div_le_iff₀ hden] at hJ
            linarith
        have hpsi_y_d : HasDerivAt (fun y => psiEntropy (y ^ r)) (r ^ 2 * (x r) ^ (r - 1) * Real.log (x r)) (x r) := by
          have hpow : HasDerivAt (fun y => y ^ r) (r * (x r) ^ (r - 1)) (x r) :=
            Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
          have hpsi_v : HasDerivAt psiEntropy (Real.log ((x r) ^ r)) ((x r) ^ r) := by
            unfold psiEntropy
            have h1 := (hasDerivAt_id ((x r) ^ r)).fun_mul (Real.hasDerivAt_log (ne_of_gt (Real.rpow_pos_of_pos hxpos r)))
            have h2 := (h1.fun_sub (hasDerivAt_id ((x r) ^ r))).add_const 1
            have hsimp : 1 * Real.log ((x r) ^ r) + (x r) ^ r * ((x r) ^ r)⁻¹ - 1 = Real.log ((x r) ^ r) := by
              rw [mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hxpos r))]; ring
            simpa only [id_eq, hsimp] using h2
          have hcomp : HasDerivAt (fun y => psiEntropy (y ^ r))
              (Real.log ((x r) ^ r) * (r * (x r) ^ (r - 1))) (x r) := by
            simpa only [Function.comp_def] using hpsi_v.comp (x r) hpow
          rw [Real.log_rpow hxpos] at hcomp
          have hsimp : r * Real.log (x r) * (r * (x r) ^ (r - 1)) = r ^ 2 * (x r) ^ (r - 1) * Real.log (x r) := by ring
          rwa [hsimp] at hcomp
        have hdiff_d := hpsi_y_d.fun_sub (hWy_d.const_mul (r ^ 2 * scalarCostB r))
        have hderiv_zero := hmax_y.hasDerivAt_eq_zero hdiff_d
        have hrel : (x r) ^ (r - 1) * Real.log (x r) = scalarCostB r * dWy := by
          have hfac : r ^ 2 * ((x r) ^ (r - 1) * Real.log (x r) - scalarCostB r * dWy) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with hr2 | h0
          · exact absurd (sq_eq_zero_iff.mp hr2) hr0
          · linarith
        -- Now compute d/dr [costW r (x r)] directly!
        have hxd := hx_deriv r hr_qp
        have hpow_d : HasDerivAt (fun s => (x s) ^ (s - 1))
            ((x r) ^ (r - 1) * (Real.log (x r) + (r - 1) * ((x r - 1) * scalarCostB r) / x r)) r := by
          have h1 : HasDerivAt (fun s => (s - 1) * Real.log (x s))
              (1 * Real.log (x r) + (r - 1) * (((x r - 1) * scalarCostB r) / x r)) r :=
            ((hasDerivAt_id r).sub_const 1).fun_mul (hxd.log (ne_of_gt hxpos))
          have hexp_d := h1.exp
          have hev : (fun s => (x s) ^ (s - 1)) =ᶠ[nhds r] fun s => Real.exp ((s - 1) * Real.log (x s)) := by
            filter_upwards [Icc_mem_nhds hr_qp.1 hr_qp.2] with s hs
            rw [Real.rpow_def_of_pos (hx_dom s hs).1, mul_comm]
          have hval : Real.exp ((r - 1) * Real.log (x r)) *
              (1 * Real.log (x r) + (r - 1) * (((x r - 1) * scalarCostB r) / x r)) =
              (x r) ^ (r - 1) * (Real.log (x r) + (r - 1) * ((x r - 1) * scalarCostB r) / x r) := by
            rw [mul_comm (r - 1), ← Real.rpow_def_of_pos hxpos]; ring
          rw [hval] at hexp_d
          exact hexp_d.congr_of_eventuallyEq hev
        have hW_d := (hxd.sub_const 1).fun_mul ((hasDerivAt_const r (1 : ℝ)).fun_sub hpow_d)
        have hzero_val : (x r - 1) * scalarCostB r * (1 - (x r) ^ (r - 1)) +
            (x r - 1) * (0 - (x r) ^ (r - 1) * (Real.log (x r) + (r - 1) * ((x r - 1) * scalarCostB r) / x r)) = 0 := by
          have hpow2 : (x r) ^ (r - 1) / x r = (x r) ^ (r - 2) := by
            have h1 : (x r) ^ (r - 1) / x r = (x r) ^ (r - 1) / (x r) ^ (1 : ℝ) := by rw [Real.rpow_one]
            rw [h1, ← Real.rpow_sub hxpos]; congr 1; ring
          have h2 : (x r) ^ (r - 1) * ((r - 1) * ((x r - 1) * scalarCostB r) / x r) =
              (x r - 1) * scalarCostB r * ((r - 1) * (x r) ^ (r - 2)) := by
            rw [← hpow2]; ring
          calc (x r - 1) * scalarCostB r * (1 - (x r) ^ (r - 1)) +
                (x r - 1) * (0 - (x r) ^ (r - 1) * (Real.log (x r) + (r - 1) * ((x r - 1) * scalarCostB r) / x r))
              = (x r - 1) * (scalarCostB r * (1 - (x r) ^ (r - 1)) -
                  (x r) ^ (r - 1) * Real.log (x r) -
                  (x r) ^ (r - 1) * ((r - 1) * ((x r - 1) * scalarCostB r) / x r)) := by ring
            _ = (x r - 1) * (scalarCostB r * (1 - (x r) ^ (r - 1)) -
                  scalarCostB r * dWy -
                  (x r - 1) * scalarCostB r * ((r - 1) * (x r) ^ (r - 2))) := by rw [hrel, h2]
            _ = 0 := by dsimp only [dWy]; ring
        rwa [hzero_val] at hW_d
      -- Therefore W_r(x r) = D is constant on (a₀, b₀)!
      let r_mid := (a₀ + b₀) / 2
      have hrmid : r_mid ∈ Set.Ioo a₀ b₀ := ⟨by dsimp only [r_mid]; linarith, by dsimp only [r_mid]; linarith⟩
      let D : ℝ := costW r_mid (x r_mid)
      have hW_const : ∀ r ∈ Set.Ioo a₀ b₀, costW r (x r) = D := by
        have hW_mono : MonotoneOn (fun s => costW s (x s)) (Set.Ioo a₀ b₀) :=
          monotoneOn_of_deriv_nonneg (convex_Ioo a₀ b₀)
            (fun s hs => (hW_deriv0 s hs).continuousAt.continuousWithinAt)
            (fun s hs => by rw [interior_Ioo] at hs; exact (hW_deriv0 s hs).differentiableAt.differentiableWithinAt)
            (fun s hs => by rw [interior_Ioo] at hs; rw [(hW_deriv0 s hs).deriv])
        have hW_anti : AntitoneOn (fun s => costW s (x s)) (Set.Ioo a₀ b₀) :=
          antitoneOn_of_deriv_nonpos (convex_Ioo a₀ b₀)
            (fun s hs => (hW_deriv0 s hs).continuousAt.continuousWithinAt)
            (fun s hs => by rw [interior_Ioo] at hs; exact (hW_deriv0 s hs).differentiableAt.differentiableWithinAt)
            (fun s hs => by rw [interior_Ioo] at hs; rw [(hW_deriv0 s hs).deriv])
        intro r hr
        rcases le_total r r_mid with hle | hle
        · exact le_antisymm (hW_mono hr hrmid hle) (hW_anti hr hrmid hle)
        · exact le_antisymm (hW_anti hrmid hr hle) (hW_mono hrmid hr hle)
      -- Image of (a₀, b₀) under x contains a nonempty open interval (u₁, u₂) ⊂ (0, ∞)!
      have hx_strict : StrictMonoOn x (Set.Ioo a₀ b₀) ∨ StrictAntiOn x (Set.Ioo a₀ b₀) := by
        rcases lt_or_gt_of_ne hxstar_ne1 with hlt | hgt
        · right
          apply strictAntiOn_of_deriv_neg (convex_Ioo a₀ b₀)
          · intro r hr; exact (hx_deriv r ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩).continuousAt.continuousWithinAt
          · intro r hr
            rw [interior_Ioo] at hr
            have hr_qp : r ∈ Set.Ioo q p := ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩
            rw [(hx_deriv r hr_qp).deriv]
            have hx_lt1 : x r < 1 := by
              dsimp only [x]; nlinarith [Real.exp_pos (-(∫ v in r..p, scalarCostB v))]
            exact mul_neg_of_neg_of_pos (by linarith) (scalarCostB_pos (lt_trans hr_qp.2 hp1))
        · left
          apply strictMonoOn_of_deriv_pos (convex_Ioo a₀ b₀)
          · intro r hr; exact (hx_deriv r ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩).continuousAt.continuousWithinAt
          · intro r hr
            rw [interior_Ioo] at hr
            have hr_qp : r ∈ Set.Ioo q p := ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩
            rw [(hx_deriv r hr_qp).deriv]
            have hx_gt1 : 1 < x r := by
              dsimp only [x]; nlinarith [Real.exp_pos (-(∫ v in r..p, scalarCostB v))]
            exact mul_pos (by linarith) (scalarCostB_pos (lt_trans hr_qp.2 hp1))
      -- Pick a₁ < b₁ strictly inside (a₀, b₀) so x([a₁, b₁]) is a nondegenerate interval [u₁, u₂]!
      let a₁ := a₀ + (b₀ - a₀) / 3
      let b₁ := a₀ + 2 * (b₀ - a₀) / 3
      have ha1_mem : a₁ ∈ Set.Ioo a₀ b₀ := ⟨by dsimp only [a₁]; linarith, by dsimp only [a₁]; linarith⟩
      have hb1_mem : b₁ ∈ Set.Ioo a₀ b₀ := ⟨by dsimp only [b₁]; linarith, by dsimp only [b₁]; linarith⟩
      have ha1b1 : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
      let u₁ := min (x a₁) (x b₁)
      let u₂ := max (x a₁) (x b₁)
      have hu1_pos : 0 < u₁ := lt_min (hx_dom a₁ ⟨le_of_lt (lt_trans hqa0 ha1_mem.1), le_of_lt (lt_trans ha1_mem.2 hb0p)⟩).1
        (hx_dom b₁ ⟨le_of_lt (lt_trans hqa0 hb1_mem.1), le_of_lt (lt_trans hb1_mem.2 hb0p)⟩).1
      have hu12 : u₁ < u₂ := by
        rcases hx_strict with hm | ha
        · have hlt := hm ha1_mem hb1_mem ha1b1
          simp [u₁, u₂, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
        · have hlt := ha ha1_mem hb1_mem ha1b1
          simp [u₁, u₂, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), hlt]
      have hsurj : ∀ y ∈ Set.Ioo u₁ u₂, ∃ r ∈ Set.Ioo a₀ b₀, x r = y := by
        intro y hy
        have hcont_ab : ContinuousOn x (Set.uIcc a₁ b₁) := by
          rw [Set.uIcc_of_le (le_of_lt ha1b1)]
          exact fun r hr =>
            (hx_deriv r ⟨lt_trans hqa0 (lt_of_lt_of_le ha1_mem.1 hr.1),
              lt_trans (lt_of_le_of_lt hr.2 hb1_mem.2) hb0p⟩).continuousAt.continuousWithinAt
        have hy_mem : y ∈ Set.uIcc (x a₁) (x b₁) := by
          rw [Set.uIcc]; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        rcases intermediate_value_uIcc hcont_ab hy_mem with ⟨r, hr, hxr⟩
        rw [Set.uIcc_of_le (le_of_lt ha1b1)] at hr
        exact ⟨r, ⟨lt_of_lt_of_le ha1_mem.1 hr.1, lt_of_le_of_lt hr.2 hb1_mem.2⟩, hxr⟩
      -- Construct explicit rational functions S = N_S / D_S and R = N_R / D_R!
      -- S(y) = y * (y - 1 - D) / (y - 1), R(y) = (y^2 - (2 + D) y + 1) / ((y - 1)(y - 1 - C))
      let NS : Polynomial ℝ := Polynomial.X * (Polynomial.X - Polynomial.C (1 + D))
      let DS : Polynomial ℝ := Polynomial.X - Polynomial.C 1
      let NR : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (2 + D) * Polynomial.X + Polynomial.C 1
      let DR : Polynomial ℝ := (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (1 + C))
      have hRS : ∀ y ∈ Set.Ioo u₁ u₂,
          ∃ r ∈ Set.Ioo a₀ b₀, x r = y ∧ DS.eval y ≠ 0 ∧ DR.eval y ≠ 0 ∧ NS.eval y ≠ 0 ∧
            0 < NS.eval y / DS.eval y ∧
            y ^ r = NS.eval y / DS.eval y ∧ r = NR.eval y / DR.eval y := by
        intro y hy
        rcases hsurj y hy with ⟨r, hr, hxr⟩
        have hr_qp : r ∈ Set.Ioo q p := ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩
        have hr0 : r ≠ 0 := fun h0 => hno0 ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have ⟨hy_pos, hy_ne1⟩ := hx_dom r ⟨le_of_lt hr_qp.1, le_of_lt hr_qp.2⟩
        change 0 < x r at hy_pos
        change x r ≠ 1 at hy_ne1
        rw [hxr] at hy_pos hy_ne1
        have hW_r : costW r y = D := by rw [← hxr]; exact hW_const r hr
        have hpsi_r : psiR r y = C := by rw [← hxr]; exact hpsi_const r ⟨le_of_lt hr_qp.1, le_of_lt hr_qp.2⟩
        have hDS_ne : DS.eval y ≠ 0 := by simp [DS]; exact sub_ne_zero.mpr hy_ne1
        have hS_eq : y ^ r = NS.eval y / DS.eval y := by
          unfold costW at hW_r
          have hpow : y ^ r = y * y ^ (r - 1) := by
            have h1 : y * y ^ (r - 1) = y ^ (1 : ℝ) * y ^ (r - 1) := by rw [Real.rpow_one]
            rw [h1, ← Real.rpow_add hy_pos]; congr 1; ring
          have h1 : (y - 1) * (y - y ^ r) = D * y := by rw [hpow]; nlinarith
          simp only [NS, DS, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [eq_div_iff (sub_ne_zero.mpr hy_ne1)]
          linarith
        have hS_pos : 0 < NS.eval y / DS.eval y := by rw [← hS_eq]; exact Real.rpow_pos_of_pos hy_pos r
        have hNS_ne : NS.eval y ≠ 0 := fun h0 => by rw [h0, zero_div] at hS_pos; exact lt_irrefl 0 hS_pos
        have hF_ne : y - 1 - C ≠ 0 := by
          have hF_eq : y - 1 - C = powerF r y := by unfold psiR at hpsi_r; linarith
          rw [hF_eq]
          rcases lt_or_gt_of_ne hy_ne1 with hlt | hgt
          · exact ne_of_lt (by simpa [powerF_one] using powerF_strictMono r hy_pos (by norm_num) hlt)
          · exact ne_of_gt (by simpa [powerF_one] using powerF_strictMono r (by norm_num) hy_pos hgt)
        have hDR_ne : DR.eval y ≠ 0 := by
          simp only [DR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact mul_ne_zero (sub_ne_zero.mpr hy_ne1) (fun h => hF_ne (by linarith))
        have hR_eq : r = NR.eval y / DR.eval y := by
          unfold psiR powerF at hpsi_r
          simp only [hr0, ↓reduceIte] at hpsi_r
          have h1 : y ^ r - 1 = r * (y - 1 - C) := by
            have := (div_eq_iff hr0).mp (show (y ^ r - 1) / r = y - 1 - C by linarith)
            linarith
          rw [hS_eq] at h1
          simp only [NR, DR, NS, DS, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h1 hDR_ne ⊢
          rw [eq_div_iff hDR_ne]
          have h1' : y * (y - (1 + D)) - (y - 1) = r * (y - 1 - C) * (y - 1) := by
            have := congrArg (fun w => w * (y - 1)) h1
            rw [sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hy_ne1), one_mul] at this
            linarith
          linarith
        exact ⟨r, hr, hxr, hDS_ne, hDR_ne, hNS_ne, hS_pos, hS_eq, hR_eq⟩
      -- Differentiate R(y) * log y = log(S(y)) on (u₁, u₂) to express log y = P₁(y) / P₂(y)!
      let R'num : Polynomial ℝ := Polynomial.derivative NR * DR - NR * Polynomial.derivative DR
      let S'num : Polynomial ℝ := Polynomial.derivative NS * DS - NS * Polynomial.derivative DS
      let P₁ : Polynomial ℝ :=
        DR ^ 2 * (Polynomial.X * S'num * DR - NR * NS * DS)
      let P₂ : Polynomial ℝ :=
        Polynomial.X * NS * DS * DR * R'num
      -- Verify R'num.eval y ≠ 0 on (u₁, u₂) using R(x r) = r!
      have hR'_ne : ∀ y ∈ Set.Ioo u₁ u₂, R'num.eval y ≠ 0 := by
        intro y hy
        rcases hRS y hy with ⟨r, hr, hxr, _, hDR_ne, _, _, _, hR_eq⟩
        have hr_qp : r ∈ Set.Ioo q p := ⟨lt_trans hqa0 hr.1, lt_trans hr.2 hb0p⟩
        have hRd : HasDerivAt (fun z => NR.eval z / DR.eval z) (R'num.eval y / (DR.eval y) ^ 2) y := by
          simpa [R'num] using (poly_hasDerivAt NR y).fun_div (poly_hasDerivAt DR y) hDR_ne
        have hxd : HasDerivAt x ((x r - 1) * scalarCostB r) r := hx_deriv r hr_qp
        have hcomp : HasDerivAt (fun s => NR.eval (x s) / DR.eval (x s))
            ((R'num.eval y / (DR.eval y) ^ 2) * ((x r - 1) * scalarCostB r)) r := by
          rw [← hxr] at hRd ⊢
          simpa only [Function.comp_def] using hRd.comp r hxd
        -- On a neighborhood of r, x s ∈ (u₁, u₂) so NR(x s) / DR(x s) = s!
        have hev : (fun s => NR.eval (x s) / DR.eval (x s)) =ᶠ[nhds r] id := by
          have hx_cont_r : ContinuousAt x r := hxd.continuousAt
          have hpre : x ⁻¹' Set.Ioo u₁ u₂ ∈ nhds r :=
            hx_cont_r.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hxr ▸ hy))
          filter_upwards [hpre, isOpen_Ioo.mem_nhds hr] with s hs_img hs_ab
          rcases hRS (x s) hs_img with ⟨r', hr', hxr', _, _, _, _, _, hR'⟩
          -- Since x is strictly monotone/antitone on (a₀, b₀), x r' = x s → r' = s!
          have hr'_eq : r' = s := by
            rcases hx_strict with hm | ha
            · exact hm.injOn hr' hs_ab hxr'
            · exact ha.injOn hr' hs_ab hxr'
          rw [← hR', hr'_eq]; rfl
        have h1 := hcomp.unique ((hasDerivAt_id r).congr_of_eventuallyEq hev)
        intro h0
        rw [h0, zero_div, zero_mul] at h1
        norm_num at h1
      -- Apply not_log_eq_rat_on_Ioo!
      refine not_log_eq_rat_on_Ioo P₁ P₂ hu1_pos hu12 fun y hy => ?_
      rcases hRS y hy with ⟨r, hr, _, hDS_ne, hDR_ne, hNS_ne, hS_pos, hS_eq, hR_eq⟩
      have hy_pos : 0 < y := lt_trans hu1_pos hy.1
      have hy_ne : y ≠ 0 := ne_of_gt hy_pos
      have hR'_ne_y := hR'_ne y hy
      have hP2_ne : P₂.eval y ≠ 0 := by
        simp only [P₂, Polynomial.eval_mul, Polynomial.eval_X]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hy_ne hNS_ne) hDS_ne) hDR_ne) hR'_ne_y
      refine ⟨hP2_ne, ?_⟩
      -- Differentiate (NR/DR) * log z = log(NS/DS) at y!
      have hev_log : (fun z => (NR.eval z / DR.eval z) * Real.log z) =ᶠ[nhds y]
          fun z => Real.log (NS.eval z / DS.eval z) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        rcases hRS z hz with ⟨rz, _, _, _, _, _, _, hSz, hRz⟩
        rw [← hRz, ← hSz, Real.log_rpow (lt_trans hu1_pos hz.1)]
      have hRd : HasDerivAt (fun z => NR.eval z / DR.eval z) (R'num.eval y / (DR.eval y) ^ 2) y := by
        simpa [R'num] using (poly_hasDerivAt NR y).fun_div (poly_hasDerivAt DR y) hDR_ne
      have hSd : HasDerivAt (fun z => NS.eval z / DS.eval z) (S'num.eval y / (DS.eval y) ^ 2) y := by
        simpa [S'num] using (poly_hasDerivAt NS y).fun_div (poly_hasDerivAt DS y) hDS_ne
      have hLHS_d := hRd.fun_mul (Real.hasDerivAt_log hy_ne)
      have hRHS_d := hSd.log (ne_of_gt hS_pos)
      have hderiv_eq := hLHS_d.unique (hRHS_d.congr_of_eventuallyEq hev_log)
      rw [eq_div_iff hP2_ne]
      simp only [P₁, P₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hstep : (R'num.eval y / (DR.eval y) ^ 2) * Real.log y =
          (S'num.eval y / (DS.eval y) ^ 2) / (NS.eval y / DS.eval y) -
          (NR.eval y / DR.eval y) * y⁻¹ := by linarith
      have hmul := congrArg (fun w => y * NS.eval y * DS.eval y * (DR.eval y) ^ 3 * w) hstep
      have hL_simp : y * NS.eval y * DS.eval y * (DR.eval y) ^ 3 *
          (R'num.eval y / (DR.eval y) ^ 2 * Real.log y) =
          Real.log y * (y * NS.eval y * DS.eval y * DR.eval y * R'num.eval y) := by
        field_simp [hDR_ne]
      have hR_simp : y * NS.eval y * DS.eval y * (DR.eval y) ^ 3 *
          (S'num.eval y / (DS.eval y) ^ 2 / (NS.eval y / DS.eval y) - NR.eval y / DR.eval y * y⁻¹) =
          (DR.eval y) ^ 2 * (y * S'num.eval y * DR.eval y - NR.eval y * NS.eval y * DS.eval y) := by
        field_simp [hy_ne, hNS_ne, hDS_ne, hDR_ne]
      linarith
    · exact hStrict

end SectionFiveStrictGap

end SliceRevHyper
