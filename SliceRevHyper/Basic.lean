module

public import SliceRevHyper.Library

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix

namespace SliceRevHyper

/-- A probability distribution of full support on a finite state space. -/
structure Law (α : Type*) [Fintype α] where
  prob : α → ℝ
  pos : ∀ x, 0 < prob x
  sum_one : ∑ x, prob x = 1

namespace Law

variable {α : Type*} [Fintype α]

theorem nonneg (π : Law α) (x : α) : 0 ≤ π.prob x :=
  le_of_lt (π.pos x)

theorem le_one (π : Law α) (x : α) : π.prob x ≤ 1 := by
  have h : π.prob x ≤ ∑ y, π.prob y :=
    Finset.single_le_sum (fun y _ => π.nonneg y) (Finset.mem_univ x)
  linarith [π.sum_one]

/-- Expectation under a finite full-support probability law. -/
def expect (π : Law α) (f : α → ℝ) : ℝ :=
  ∑ x, π.prob x * f x

/-- L² inner product under `π`. -/
def inner (π : Law α) (f g : α → ℝ) : ℝ :=
  π.expect (fun x => f x * g x)

theorem expect_const (π : Law α) (c : ℝ) : π.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, π.sum_one]

theorem expect_add (π : Law α) (f g : α → ℝ) :
    π.expect (fun x => f x + g x) = π.expect f + π.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (π : Law α) (f g : α → ℝ) :
    π.expect (fun x => f x - g x) = π.expect f - π.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_smul (π : Law α) (c : ℝ) (f : α → ℝ) :
    π.expect (fun x => c * f x) = c * π.expect f := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem expect_nonneg (π : Law α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ π.expect f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (hf x)

theorem expect_pos (π : Law α) [Nonempty α] {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < π.expect f :=
  Finset.sum_pos (fun x _ => mul_pos (π.pos x) (hf x)) Finset.univ_nonempty

theorem expect_mono (π : Law α) {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x) :
    π.expect f ≤ π.expect g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (π.nonneg x)

theorem nonempty (π : Law α) : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have h0 : (∑ x : α, π.prob x) = 0 := by simp
  linarith [π.sum_one]

theorem expect_pos' (π : Law α) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < π.expect f := by
  have : Nonempty α := π.nonempty
  exact π.expect_pos hf

theorem inner_comm (π : Law α) (f g : α → ℝ) : π.inner f g = π.inner g f := by
  simp only [inner, expect]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Uniform masses sum to one on any nonempty finite type. -/
theorem uniform_sum (α : Type*) [Fintype α] [Nonempty α] :
    (∑ _ : α, (Fintype.card α : ℝ)⁻¹) = 1 := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hcard]

/-- The uniform probability law on a finite nonempty type. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : Law α :=
  ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos),
    uniform_sum α⟩

/-- Both binary masses are positive. -/
theorem twoPoint_pos (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (b : Bool) :
    0 < (if b then ε else 1 - ε) := by cases b <;> simp <;> linarith

/-- The complementary masses sum to one. -/
theorem twoPoint_sum (ε : ℝ) : (∑ b : Bool, if b then ε else 1 - ε) = 1 := by simp

/-- A two-point probability law with masses `ε` on `true` and `1 - ε` on `false`. -/
def twoPoint (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : Law Bool :=
  ⟨fun b => if b then ε else 1 - ε, twoPoint_pos ε h0 h1, twoPoint_sum ε⟩

lemma sigmaLaw_sum {β : α → Type*} [∀ a, Fintype (β a)]
    (πA : Law α) (πB : ∀ a, Law (β a)) :
    (∑ p : (Σ a, β a), πA.prob p.1 * (πB p.1).prob p.2) = 1 := by
  rw [Fintype.sum_sigma]
  simp_rw [← Finset.mul_sum, (πB _).sum_one, mul_one]
  exact πA.sum_one

/-- Product / semidirect joint law on `Σ a, β a`. -/
def sigmaLaw {β : α → Type*} [∀ a, Fintype (β a)]
    (πA : Law α) (πB : ∀ a, Law (β a)) : Law (Σ a, β a) where
  prob p := πA.prob p.1 * (πB p.1).prob p.2
  pos p := mul_pos (πA.pos p.1) ((πB p.1).pos p.2)
  sum_one := sigmaLaw_sum πA πB

/-- Reindex a law along an equivalence. -/
def reindex {β : Type*} [Fintype β] (e : α ≃ β) (π : Law α) : Law β where
  prob b := π.prob (e.symm b)
  pos b := π.pos (e.symm b)
  sum_one := (Equiv.sum_comp e.symm π.prob).trans π.sum_one

theorem expect_reindex {β : Type*} [Fintype β] (e : α ≃ β) (π : Law α) (f : β → ℝ) :
    (π.reindex e).expect f = π.expect (fun a => f (e a)) := by
  simp only [expect, reindex]
  rw [← Equiv.sum_comp e]
  simp

end Law

section PowerMean

variable {α : Type*} [Fintype α]

/-- Power mean `M_r(f)` for a positive function `f` under `π`, with `M_0(f) = exp(π log f)`. -/
noncomputable def powerMean (π : Law α) (r : ℝ) (f : α → ℝ) : ℝ :=
  if r = 0 then Real.exp (π.expect (fun x => Real.log (f x)))
  else (π.expect (fun x => (f x) ^ r)) ^ r⁻¹

theorem powerMean_zero (π : Law α) (f : α → ℝ) :
    powerMean π 0 f = Real.exp (π.expect (fun x => Real.log (f x))) := by
  simp [powerMean]

theorem powerMean_ne_zero (π : Law α) {r : ℝ} (hr : r ≠ 0) (f : α → ℝ) :
    powerMean π r f = (π.expect (fun x => (f x) ^ r)) ^ r⁻¹ := by
  simp [powerMean, hr]

theorem powerMean_pos (π : Law α) (r : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < powerMean π r f := by
  by_cases hr : r = 0
  · simp [powerMean, hr, Real.exp_pos]
  · simp only [powerMean, hr, ↓reduceIte]
    exact Real.rpow_pos_of_pos (π.expect_pos' fun x => Real.rpow_pos_of_pos (hf x) r) r⁻¹

theorem powerMean_const (π : Law α) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    powerMean π r (fun _ => c) = c := by
  by_cases hr : r = 0
  · simp [powerMean, hr, Law.expect_const, Real.exp_log hc]
  · simp only [powerMean, hr, ↓reduceIte, Law.expect_const]
    rw [← Real.rpow_mul (le_of_lt hc), mul_inv_cancel₀ hr, Real.rpow_one]

theorem powerMean_smul (π : Law α) (r : ℝ) {c : ℝ} (hc : 0 < c) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) :
    powerMean π r (fun x => c * f x) = c * powerMean π r f := by
  by_cases hr : r = 0
  · simp only [powerMean, hr, ↓reduceIte]
    have hlog : π.expect (fun x => Real.log (c * f x)) =
        Real.log c + π.expect (fun x => Real.log (f x)) := by
      have : (fun x => Real.log (c * f x)) = (fun x => Real.log c + Real.log (f x)) := by
        ext x; exact Real.log_mul (ne_of_gt hc) (ne_of_gt (hf x))
      rw [this, π.expect_add, π.expect_const]
    rw [hlog, Real.exp_add, Real.exp_log hc]
  · simp only [powerMean, hr, ↓reduceIte]
    have hmul : π.expect (fun x => (c * f x) ^ r) = c ^ r * π.expect (fun x => (f x) ^ r) := by
      have : (fun x => (c * f x) ^ r) = (fun x => c ^ r * (f x) ^ r) := by
        ext x; exact Real.mul_rpow (le_of_lt hc) (le_of_lt (hf x))
      rw [this, π.expect_smul]
    rw [hmul, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hc r))
      (le_of_lt (π.expect_pos' fun x => Real.rpow_pos_of_pos (hf x) r))]
    rw [← Real.rpow_mul (le_of_lt hc), mul_inv_cancel₀ hr, Real.rpow_one]

theorem powerMean_mono (π : Law α) (r : ℝ) {f g : α → ℝ}
    (hf : ∀ x, 0 < f x) (hfg : ∀ x, f x ≤ g x) :
    powerMean π r f ≤ powerMean π r g := by
  have hg : ∀ x, 0 < g x := fun x => lt_of_lt_of_le (hf x) (hfg x)
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp only [powerMean, ne_of_lt hr, ↓reduceIte]
    have hexp : π.expect (fun x => (g x) ^ r) ≤ π.expect (fun x => (f x) ^ r) :=
      π.expect_mono fun x => Real.rpow_le_rpow_of_nonpos (hf x) (hfg x) (le_of_lt hr)
    exact Real.rpow_le_rpow_of_nonpos
      (π.expect_pos' fun x => Real.rpow_pos_of_pos (hg x) r)
      hexp (le_of_lt (inv_lt_zero.mpr hr))
  · simp only [powerMean, ↓reduceIte]
    exact Real.exp_le_exp.mpr (π.expect_mono fun x => Real.log_le_log (hf x) (hfg x))
  · simp only [powerMean, ne_of_gt hr, ↓reduceIte]
    have hexp : π.expect (fun x => (f x) ^ r) ≤ π.expect (fun x => (g x) ^ r) :=
      π.expect_mono fun x => Real.rpow_le_rpow (le_of_lt (hf x)) (hfg x) (le_of_lt hr)
    exact Real.rpow_le_rpow
      (le_of_lt (π.expect_pos' fun x => Real.rpow_pos_of_pos (hf x) r))
      hexp (le_of_lt (inv_pos.mpr hr))

theorem powerMean_reindex {β : Type*} [Fintype β] (e : α ≃ β) (π : Law α) (r : ℝ) (f : β → ℝ) :
    powerMean (π.reindex e) r f = powerMean π r (fun a => f (e a)) := by
  by_cases hr : r = 0
  · simp [powerMean, hr, Law.expect_reindex]
  · simp [powerMean, hr, Law.expect_reindex]

theorem powerMean_nested {β : α → Type*} [∀ a, Fintype (β a)]
    (πA : Law α) (πB : ∀ a, Law (β a)) (r : ℝ) {f : (Σ a, β a) → ℝ}
    (hf : ∀ p, 0 < f p) :
    powerMean (πA.sigmaLaw πB) r f =
      powerMean πA r (fun a => powerMean (πB a) r (fun b => f ⟨a, b⟩)) := by
  by_cases hr : r = 0
  · simp only [powerMean, hr, ↓reduceIte]
    congr 1
    simp only [Law.expect, Law.sigmaLaw, Fintype.sum_sigma, Real.log_exp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  · simp only [powerMean, hr, ↓reduceIte]
    congr 1
    simp only [Law.expect, Law.sigmaLaw, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpos : 0 < ∑ x, (πB a).prob x * (f ⟨a, x⟩) ^ r :=
      (πB a).expect_pos' fun b => Real.rpow_pos_of_pos (hf ⟨a, b⟩) r
    rw [← Real.rpow_mul (le_of_lt hpos), inv_mul_cancel₀ hr, Real.rpow_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- Scalar power-mean helper `F_r(x)` for `x > 0` and `r < 1`. -/
noncomputable def powerF (r x : ℝ) : ℝ :=
  if r = 0 then Real.log x else (x ^ r - 1) / r

/-- Bregman divergence `Ψ_r(x) = x - 1 - F_r(x)`. -/
noncomputable def psiR (r x : ℝ) : ℝ :=
  x - 1 - powerF r x

/-- Resampling comparison function `Δ_ρ(x) = Ψ_p(x) - Ψ_q(1 + ρ(x - 1))`. -/
noncomputable def deltaRho (p q ρ x : ℝ) : ℝ :=
  psiR p x - psiR q (1 + ρ * (x - 1))

/-- Spectral resampling threshold `ρ₀ = √((1 - p)/(1 - q))`. -/
noncomputable def rhoZero (p q : ℝ) : ℝ :=
  Real.sqrt ((1 - p) / (1 - q))

/-- Feasible correlation set `{ρ ∈ [0, 1] : ∀ x > 0, Δ_ρ(x) ≥ 0}`. -/
def feasibleSet (p q : ℝ) : Set ℝ :=
  {ρ ∈ Set.Icc (0 : ℝ) 1 | ∀ x > 0, 0 ≤ deltaRho p q ρ x}

/-- Sharp uniform resampling correlation `ρ_*`. -/
noncomputable def rhoStar (p q : ℝ) : ℝ :=
  sSup (feasibleSet p q)

/-- Sharp uniform resampling time `τ(p, q) = -log ρ_*`. -/
noncomputable def tau (p q : ℝ) : ℝ :=
  -Real.log (rhoStar p q)

/-- Conjugate orders satisfy `(1 - p)(1 - q) = 1`. -/
def IsConjugate (p q : ℝ) : Prop :=
  (1 - p) * (1 - q) = 1

/-- Independent resampling operator `R_ρ f = π f + ρ (f - π f)`. -/
def resamplingOp (π : Law α) (ρ : ℝ) (f : α → ℝ) : α → ℝ :=
  fun x => π.expect f + ρ * (f x - π.expect f)

/-- Elementary entropy function `ψ(v) = v log v - v + 1`. -/
noncomputable def psiEntropy (v : ℝ) : ℝ :=
  v * Real.log v - v + 1

/-- Entropy functional `Ent_π(h) = π(h log h) - (π h) log(π h)`. -/
noncomputable def entropy (π : Law α) (h : α → ℝ) : ℝ :=
  π.expect (fun x => h x * Real.log (h x)) - π.expect h * Real.log (π.expect h)

/-- Variance functional `Var_π(g) = π((g - π g)²)`. -/
def variance (π : Law α) (g : α → ℝ) : ℝ :=
  π.expect (fun x => (g x - π.expect g) ^ 2)

theorem powerF_one (r : ℝ) : powerF r 1 = 0 := by
  by_cases hr : r = 0 <;> simp [powerF, hr]

theorem psiR_one (r : ℝ) : psiR r 1 = 0 := by
  simp [psiR, powerF_one]

theorem hasDerivAt_powerF (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerF r) (x ^ (r - 1)) x := by
  by_cases hr : r = 0
  · subst hr
    have h : powerF 0 = Real.log := by ext y; simp [powerF]
    rw [h]
    have hd := Real.hasDerivAt_log (ne_of_gt hx)
    have hpow : x ^ ((0 : ℝ) - 1) = x⁻¹ := by rw [zero_sub, Real.rpow_neg_one]
    rw [hpow]
    exact hd
  · have h : powerF r = fun y => (y ^ r - 1) / r := by ext y; simp [powerF, hr]
    rw [h]
    have hd1 : HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
    have hd2 : HasDerivAt (fun y : ℝ => (y ^ r - 1) / r) ((r * x ^ (r - 1)) / r) x :=
      (hd1.sub_const 1).div_const r
    have hsimp : (r * x ^ (r - 1)) / r = x ^ (r - 1) := by
      field_simp [hr]
    rwa [hsimp] at hd2

theorem hasDerivAt_psiR (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (psiR r) (1 - x ^ (r - 1)) x := by
  have h : psiR r = fun y => y - 1 - powerF r y := rfl
  rw [h]
  exact ((hasDerivAt_id x).sub_const 1).fun_sub (hasDerivAt_powerF r hx)

theorem hasDerivAt_psiR_deriv (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => 1 - y ^ (r - 1)) ((1 - r) * x ^ (r - 2)) x := by
  have hd1 : HasDerivAt (fun y : ℝ => y ^ (r - 1)) ((r - 1) * x ^ (r - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hd2 := (hasDerivAt_const x (1 : ℝ)).fun_sub hd1
  have hsimp : 0 - (r - 1) * x ^ (r - 1 - 1) = (1 - r) * x ^ (r - 2) := by
    have : r - 1 - 1 = r - 2 := by ring
    rw [this]; ring
  rwa [hsimp] at hd2

theorem powerF_strictMono (r : ℝ) : StrictMonoOn (powerF r) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_powerF r hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_powerF r hx).deriv]
    exact Real.rpow_pos_of_pos hx (r - 1)

theorem powerF_powerMean (π : Law α) (r : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    powerF r (powerMean π r f) = π.expect (fun x => powerF r (f x)) := by
  by_cases hr : r = 0
  · simp [powerF, powerMean, hr]
  · simp only [powerF, powerMean, hr, ↓reduceIte]
    have hpos : 0 < π.expect (fun x => (f x) ^ r) :=
      π.expect_pos' fun x => Real.rpow_pos_of_pos (hf x) r
    rw [← Real.rpow_mul (le_of_lt hpos), inv_mul_cancel₀ hr, Real.rpow_one]
    simp only [Law.expect]
    have h1 : (∑ x, π.prob x * (f x) ^ r) - 1 = ∑ x, π.prob x * ((f x) ^ r - 1) := by
      have : ∑ x, π.prob x * ((f x) ^ r - 1) =
          (∑ x, π.prob x * (f x) ^ r) - ∑ x, π.prob x := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [this, π.sum_one]
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring

theorem strictConvexOn_psiR {r : ℝ} (hr : r < 1) :
    StrictConvexOn ℝ (Set.Ioi 0) (psiR r) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_psiR r hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have h1 : deriv (psiR r) =ᶠ[nhds x] fun y => 1 - y ^ (r - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (hasDerivAt_psiR r hy).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [h1.deriv_eq, (hasDerivAt_psiR_deriv r hx).deriv]
    exact mul_pos (sub_pos.mpr hr) (Real.rpow_pos_of_pos hx (r - 2))

theorem convexOn_psiR {r : ℝ} (hr : r < 1) :
    ConvexOn ℝ (Set.Ioi 0) (psiR r) :=
  (strictConvexOn_psiR hr).convexOn

theorem psiR_nonneg {r : ℝ} (hr : r < 1) {x : ℝ} (hx : 0 < x) :
    0 ≤ psiR r x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hmvt : ∃ c ∈ Set.Ioo x 1, deriv (psiR r) c = (psiR r 1 - psiR r x) / (1 - x) := by
      apply exists_deriv_eq_slope (psiR r) hlt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_trans hx hy.1)).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨c, ⟨hxc, hc1⟩, hslope⟩
    have hcpos : 0 < c := lt_trans hx hxc
    rw [(hasDerivAt_psiR r hcpos).deriv, psiR_one, zero_sub] at hslope
    have hpow : 1 < c ^ (r - 1) := by
      have hr1 : r - 1 < 0 := sub_neg.mpr hr
      have : (1 : ℝ) ^ (r - 1) < c ^ (r - 1) :=
        Real.rpow_lt_rpow_of_neg hcpos hc1 hr1
      simpa using this
    have hnum : 1 - c ^ (r - 1) < 0 := sub_neg.mpr hpow
    have hden : 0 < 1 - x := sub_pos.mpr hlt
    have : -psiR r x < 0 := by
      have := mul_neg_of_neg_of_pos hnum hden
      rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
      exact this
    linarith
  · simp [psiR_one]
  · have hmvt : ∃ c ∈ Set.Ioo 1 x, deriv (psiR r) c = (psiR r x - psiR r 1) / (x - 1) := by
      apply exists_deriv_eq_slope (psiR r) hgt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_of_lt_of_le (by norm_num) hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_trans (by norm_num) hy.1)).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨c, ⟨h1c, hcx⟩, hslope⟩
    have hcpos : 0 < c := lt_trans (by norm_num) h1c
    rw [(hasDerivAt_psiR r hcpos).deriv, psiR_one, sub_zero] at hslope
    have hpow : c ^ (r - 1) < 1 := by
      have hr1 : r - 1 < 0 := sub_neg.mpr hr
      have : c ^ (r - 1) < (1 : ℝ) ^ (r - 1) :=
        Real.rpow_lt_rpow_of_neg (by norm_num) h1c hr1
      simpa using this
    have hnum : 0 < 1 - c ^ (r - 1) := sub_pos.mpr hpow
    have hden : 0 < x - 1 := sub_pos.mpr hgt
    have := mul_pos hnum hden
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
    exact le_of_lt this

theorem psiR_pos {r : ℝ} (hr : r < 1) {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    0 < psiR r x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmvt : ∃ c ∈ Set.Ioo x 1, deriv (psiR r) c = (psiR r 1 - psiR r x) / (1 - x) := by
      apply exists_deriv_eq_slope (psiR r) hlt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_trans hx hy.1)).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨c, ⟨hxc, hc1⟩, hslope⟩
    have hcpos : 0 < c := lt_trans hx hxc
    rw [(hasDerivAt_psiR r hcpos).deriv, psiR_one, zero_sub] at hslope
    have hpow : 1 < c ^ (r - 1) := by
      simpa using Real.rpow_lt_rpow_of_neg hcpos hc1 (sub_neg.mpr hr)
    have hden : 0 < 1 - x := sub_pos.mpr hlt
    have := mul_neg_of_neg_of_pos (sub_neg.mpr hpow) hden
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this
    linarith
  · have hmvt : ∃ c ∈ Set.Ioo 1 x, deriv (psiR r) c = (psiR r x - psiR r 1) / (x - 1) := by
      apply exists_deriv_eq_slope (psiR r) hgt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_of_lt_of_le (by norm_num) hy.1)).continuousAt.continuousWithinAt
      · intro y hy
        exact (hasDerivAt_psiR r (lt_trans (by norm_num) hy.1)).differentiableAt.differentiableWithinAt
    rcases hmvt with ⟨c, ⟨h1c, _⟩, hslope⟩
    have hcpos : 0 < c := lt_trans (by norm_num) h1c
    rw [(hasDerivAt_psiR r hcpos).deriv, psiR_one, sub_zero] at hslope
    have hpow : c ^ (r - 1) < 1 := by
      simpa using Real.rpow_lt_rpow_of_neg (by norm_num) h1c (sub_neg.mpr hr)
    have hden : 0 < x - 1 := sub_pos.mpr hgt
    have := mul_pos (sub_pos.mpr hpow) hden
    rwa [hslope, div_mul_cancel₀ _ (ne_of_gt hden)] at this

/-- For `x > 0` and `x ≠ 1`, `r ↦ F_r(x)` is strictly increasing. -/
theorem powerF_strictMono_order {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) {q p : ℝ} (hqp : q < p) :
    powerF q x < powerF p x := by
  -- Use F_r(x) = ∫_0^(log x) exp(r s) ds, or elementary derivative in r!
  let s : ℝ := Real.log x
  have hs : s ≠ 0 := by
    intro h0
    apply hne
    have := congrArg Real.exp h0
    simpa [s, Real.exp_log hx] using this
  have hF : ∀ r : ℝ, powerF r x = if r = 0 then s else (Real.exp (r * s) - 1) / r := by
    intro r
    by_cases hr : r = 0
    · simp [powerF, hr, s]
    · simp only [powerF, hr, ↓reduceIte, s]
      rw [Real.rpow_def_of_pos hx, mul_comm]
  -- Define g(r) = (exp(r s) - 1)/r (extended by s at 0) and prove g'(r) > 0 for all r ≠ 0,
  -- and continuity at 0!
  let g : ℝ → ℝ := fun r => if r = 0 then s else (Real.exp (r * s) - 1) / r
  have hge : ∀ r, powerF r x = g r := hF
  rw [hge q, hge p]
  have hpos_deriv : ∀ r : ℝ, r ≠ 0 →
      HasDerivAt g ((Real.exp (r * s) * (r * s - 1) + 1) / r ^ 2) r := by
    intro r hr
    have heq : g =ᶠ[nhds r] fun t => (Real.exp (t * s) - 1) / t := by
      filter_upwards [isOpen_ne.mem_nhds hr] with t ht
      simp [g, ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * s) - 1) (Real.exp (r * s) * s) r := by
      have := ((hasDerivAt_id r).mul_const s).exp.sub_const 1
      simpa using this
    have h2 := h1.fun_div (hasDerivAt_id r) hr
    have hsimp : (Real.exp (r * s) * s * r - (Real.exp (r * s) - 1) * 1) / r ^ 2 =
        (Real.exp (r * s) * (r * s - 1) + 1) / r ^ 2 := by ring
    simpa only [id_eq, hsimp] using h2
  have hnum_pos : ∀ u : ℝ, u ≠ 0 → 0 < Real.exp u * (u - 1) + 1 := by
    intro u hu
    have hlt : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (neg_ne_zero.mpr hu)
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos u)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hcont0 : ContinuousAt g 0 := by
    rw [ContinuousAt]
    have h0 : g 0 = s := by simp [g]
    rw [h0]
    have hd : HasDerivAt (fun t : ℝ => Real.exp (t * s)) s 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const s).exp
      simpa using this
    have htend := hd.tendsto_slope_zero
    rw [Metric.tendsto_nhds] at htend ⊢
    intro ε hε
    have hev := htend ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
    by_cases ht0 : t = 0
    · simp [g, ht0, hε]
    · have hspec := hball ht ht0
      simp only [g, ht0, ↓reduceIte]
      simpa [smul_eq_mul, div_eq_inv_mul] using hspec
  have hstrict_pos : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro r hr
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ r from hr) with rfl | hpos
      · exact hcont0.continuousWithinAt
      · exact (hpos_deriv r (ne_of_gt hpos)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hpos_deriv r (ne_of_gt hr)).deriv]
      exact div_pos (hnum_pos (r * s) (mul_ne_zero (ne_of_gt hr) hs)) (sq_pos_of_pos hr)
  have hstrict_neg : StrictMonoOn g (Set.Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 0)
    · intro r hr
      rcases eq_or_lt_of_le (show r ≤ (0 : ℝ) from hr) with rfl | hneg
      · exact hcont0.continuousWithinAt
      · exact (hpos_deriv r (ne_of_lt hneg)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Iic] at hr
      rw [(hpos_deriv r (ne_of_lt hr)).deriv]
      exact div_pos (hnum_pos (r * s) (mul_ne_zero (ne_of_lt hr) hs)) (sq_pos_of_ne_zero (ne_of_lt hr))
  rcases le_total p 0 with hp0 | hp0
  · exact hstrict_neg (le_trans (le_of_lt hqp) hp0) hp0 hqp
  · rcases le_total 0 q with hq0 | hq0
    · exact hstrict_pos hq0 (le_trans hq0 (le_of_lt hqp)) hqp
    · rcases eq_or_lt_of_le hq0 with rfl | hqlt
      · exact hstrict_pos (by simp) hp0 hqp
      · rcases eq_or_lt_of_le hp0 with rfl | hplt
        · exact hstrict_neg hq0 (by simp) hqp
        · exact lt_trans (hstrict_neg hq0 (by simp) hqlt)
            (hstrict_pos (by simp) hp0 hplt)

theorem powerF_mono_order {x : ℝ} (hx : 0 < x) {q p : ℝ} (hqp : q ≤ p) :
    powerF q x ≤ powerF p x := by
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · exact le_refl _
  · by_cases hx1 : x = 1
    · subst hx1; simp [powerF_one]
    · exact le_of_lt (powerF_strictMono_order hx hx1 hlt)

theorem powerMean_mono_order (π : Law α) {q p : ℝ} (hqp : q ≤ p) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) :
    powerMean π q f ≤ powerMean π p f := by
  have hMp : 0 < powerMean π p f := powerMean_pos π p hf
  let g : α → ℝ := fun x => (powerMean π p f)⁻¹ * f x
  have hg : ∀ x, 0 < g x := fun x => mul_pos (inv_pos.mpr hMp) (hf x)
  have hMpg : powerMean π p g = 1 := by
    rw [powerMean_smul π p (inv_pos.mpr hMp) hf, inv_mul_cancel₀ (ne_of_gt hMp)]
  have hMqg_pos : 0 < powerMean π q g := powerMean_pos π q hg
  have hFq_le : powerF q (powerMean π q g) ≤ powerF q 1 := by
    calc powerF q (powerMean π q g)
        = π.expect (fun x => powerF q (g x)) := powerF_powerMean π q hg
      _ ≤ π.expect (fun x => powerF p (g x)) :=
          π.expect_mono fun x => powerF_mono_order (hg x) hqp
      _ = powerF p (powerMean π p g) := (powerF_powerMean π p hg).symm
      _ = 0 := by rw [hMpg, powerF_one]
      _ = powerF q 1 := (powerF_one q).symm
  have hMqg_le : powerMean π q g ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge hFq_le (powerF_strictMono q (by norm_num) hMqg_pos hgt)
  rw [powerMean_smul π q (inv_pos.mpr hMp) hf] at hMqg_le
  have := mul_le_mul_of_nonneg_left hMqg_le (le_of_lt hMp)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hMp), one_mul, mul_one] at this

theorem powerMean_strictMono_order (π : Law α) {q p : ℝ} (hqp : q < p) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) (hnc : ∃ x y, f x ≠ f y) :
    powerMean π q f < powerMean π p f := by
  have hMp : 0 < powerMean π p f := powerMean_pos π p hf
  let g : α → ℝ := fun x => (powerMean π p f)⁻¹ * f x
  have hg : ∀ x, 0 < g x := fun x => mul_pos (inv_pos.mpr hMp) (hf x)
  have hMpg : powerMean π p g = 1 := by
    rw [powerMean_smul π p (inv_pos.mpr hMp) hf, inv_mul_cancel₀ (ne_of_gt hMp)]
  have hMqg_pos : 0 < powerMean π q g := powerMean_pos π q hg
  have hex : ∃ x0, g x0 ≠ 1 := by
    rcases hnc with ⟨x, y, hxy⟩
    by_cases hx : g x = 1
    · refine ⟨y, fun hy => hxy ?_⟩
      have hgx : g x = g y := by rw [hx, hy]
      exact mul_left_cancel₀ (ne_of_gt (inv_pos.mpr hMp)) hgx
    · exact ⟨x, hx⟩
  rcases hex with ⟨x0, hx0⟩
  have hstrict : π.expect (fun x => powerF q (g x)) < π.expect (fun x => powerF p (g x)) := by
    unfold Law.expect
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x0, Finset.mem_univ x0, ?_⟩
    · exact mul_le_mul_of_nonneg_left (powerF_mono_order (hg x) (le_of_lt hqp)) (π.nonneg x)
    · exact mul_lt_mul_of_pos_left (powerF_strictMono_order (hg x0) hx0 hqp) (π.pos x0)
  have hFq_lt : powerF q (powerMean π q g) < powerF q 1 := by
    calc powerF q (powerMean π q g)
        = π.expect (fun x => powerF q (g x)) := powerF_powerMean π q hg
      _ < π.expect (fun x => powerF p (g x)) := hstrict
      _ = powerF p (powerMean π p g) := (powerF_powerMean π p hg).symm
      _ = 0 := by rw [hMpg, powerF_one]
      _ = powerF q 1 := (powerF_one q).symm
  have hMqg_lt : powerMean π q g < 1 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at hFq_lt; exact lt_irrefl _ hFq_lt
    · exact lt_asymm hFq_lt (powerF_strictMono q (by norm_num) hMqg_pos hgt)
  rw [powerMean_smul π q (inv_pos.mpr hMp) hf] at hMqg_lt
  have := mul_lt_mul_of_pos_left hMqg_lt hMp
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hMp), one_mul, mul_one] at this

theorem powerMean_one (π : Law α) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    powerMean π 1 f = π.expect f := by
  have _ := hf
  simp [powerMean]

theorem powerMean_le_expect (π : Law α) {r : ℝ} (hr : r ≤ 1) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) :
    powerMean π r f ≤ π.expect f := by
  calc powerMean π r f ≤ powerMean π 1 f := powerMean_mono_order π hr hf
    _ = π.expect f := powerMean_one π hf

/-- Stationary stochastic averaging does not decrease `M_r` for `r ≤ 1`. -/
theorem powerMean_le_of_stochastic {β : Type*} [Fintype β]
    (πA : Law α) (πB : Law β) (V : Matrix α β ℝ)
    (hV_nonneg : ∀ x y, 0 ≤ V x y)
    (hV_row : ∀ x, ∑ y, V x y = 1)
    (hV_col : ∀ y, ∑ x, πA.prob x * V x y = πB.prob y)
    {r : ℝ} (hr : r ≤ 1) {f : β → ℝ} (hf : ∀ y, 0 < f y) :
    powerMean πB r f ≤ powerMean πA r (V *ᵥ f) := by
  have hVf_pos : ∀ x, 0 < (V *ᵥ f) x := by
    intro x
    have hex : ∃ y, 0 < V x y := by
      by_contra h
      push Not at h
      have h0 : ∑ y, V x y = 0 :=
        Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hV_nonneg x y)
      linarith [hV_row x]
    rcases hex with ⟨y0, hy0⟩
    show 0 < ∑ y, V x y * f y
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hV_nonneg x y) (le_of_lt (hf y)))
      ⟨y0, Finset.mem_univ y0, mul_pos hy0 (hf y0)⟩
  -- Compare via F_r: F_r is concave on (0, ∞) since F_r''(x) = (r - 1) x^(r - 2) ≤ 0.
  have hFr_conc : ConcaveOn ℝ (Set.Ioi 0) (powerF r) := by
    apply concaveOn_of_deriv2_nonpos (convex_Ioi 0)
    · intro x hx; exact (hasDerivAt_powerF r hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hasDerivAt_powerF r hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have h1 : deriv (powerF r) =ᶠ[nhds x] fun y => y ^ (r - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact (hasDerivAt_powerF r hy).deriv
      have hd : HasDerivAt (fun y : ℝ => y ^ (r - 1)) ((r - 1) * x ^ (r - 1 - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
      exact (hd.congr_of_eventuallyEq h1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have h1 : deriv (powerF r) =ᶠ[nhds x] fun y => y ^ (r - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact (hasDerivAt_powerF r hy).deriv
      have hd : HasDerivAt (fun y : ℝ => y ^ (r - 1)) ((r - 1) * x ^ (r - 1 - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
      change deriv (deriv (powerF r)) x ≤ 0
      rw [h1.deriv_eq, hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
        (le_of_lt (Real.rpow_pos_of_pos hx (r - 1 - 1)))
  have hpoint : ∀ x, ∑ y, V x y * powerF r (f y) ≤ powerF r ((V *ᵥ f) x) := by
    intro x
    have h := hFr_conc.le_map_sum (t := Finset.univ) (w := fun y => V x y) (p := f)
      (fun y _ => hV_nonneg x y) (hV_row x) (fun y _ => hf y)
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using h
  have hF_le : powerF r (powerMean πB r f) ≤ powerF r (powerMean πA r (V *ᵥ f)) := by
    rw [powerF_powerMean πB r hf, powerF_powerMean πA r hVf_pos]
    calc πB.expect (fun y => powerF r (f y))
        = ∑ y, (∑ x, πA.prob x * V x y) * powerF r (f y) := by
            simp only [Law.expect]; refine Finset.sum_congr rfl fun y _ => by rw [hV_col y]
      _ = ∑ x, πA.prob x * ∑ y, V x y * powerF r (f y) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x, πA.prob x * powerF r ((V *ᵥ f) x) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (πA.nonneg x)
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hF_le
    (powerF_strictMono r (powerMean_pos πA r hVf_pos) (powerMean_pos πB r hf) hlt)

/-- One-dimensional concavity of `t ↦ M_r((1 - t) f + t g)` for `r < 1`. -/
private lemma powerMean_segment_concave (π : Law α) {r : ℝ} (hr : r < 1)
    {f g : α → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t => powerMean π r (fun x => (1 - t) * f x + t * g x)) := by
  let z : ℝ → α → ℝ := fun t x => (1 - t) * f x + t * g x
  let v : α → ℝ := fun x => g x - f x
  have hz_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 < z t x := by
    intro t ht x
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [z, hf x]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp [z, hg x]
      · exact add_pos (mul_pos (sub_pos.mpr ht1) (hf x)) (mul_pos ht0 (hg x))
  have hz_deriv : ∀ t x, HasDerivAt (fun s => z s x) (v x) t := by
    intro t x
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * f x) (-1 * f x) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (f x)
    have h2 : HasDerivAt (fun s : ℝ => s * g x) (1 * g x) t :=
      (hasDerivAt_id t).mul_const (g x)
    have h3 := h1.fun_add h2
    have hsimp : -1 * f x + 1 * g x = v x := by simp [v]; ring
    rwa [hsimp] at h3
  by_cases hr0 : r = 0
  · subst hr0
    let φ : ℝ → ℝ := fun t => Real.exp (π.expect (fun x => Real.log (z t x)))
    have hφ_eq : (fun t => powerMean π 0 (z t)) = φ := by
      ext t; simp [powerMean, φ]
    rw [hφ_eq]
    have hL1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => π.expect (fun x => Real.log (z s x)))
          (π.expect (fun x => v x / z t x)) t := by
      intro t ht
      unfold Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s => π.prob x * Real.log (z s x))
            (π.prob x * (v x / z t x)) t := by
        intro x _
        have hlog : HasDerivAt (fun s => Real.log (z s x)) (v x / z t x) t :=
          (hz_deriv t x).log (ne_of_gt (hz_pos t ht x))
        exact hlog.const_mul (π.prob x)
      exact HasDerivAt.fun_sum hterm
    have hφ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ (φ t * π.expect (fun x => v x / z t x)) t := by
      intro t ht
      simpa [φ] using (hL1 t ht).exp
    have hL2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => π.expect (fun x => v x / z s x))
          (-π.expect (fun x => (v x / z t x) ^ 2)) t := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      unfold Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s => π.prob x * (v x / z s x))
            (π.prob x * (-(v x / z t x) ^ 2)) t := by
        intro x _
        have hq : HasDerivAt (fun s => v x / z s x) (-(v x * v x) / (z t x) ^ 2) t := by
          have := (hasDerivAt_const t (v x)).fun_div (hz_deriv t x) (ne_of_gt (hz_pos t ht' x))
          simpa [zero_mul, zero_sub] using this
        have hsimp : -(v x * v x) / (z t x) ^ 2 = -(v x / z t x) ^ 2 := by
          rw [div_pow, sq]; ring
        rw [hsimp] at hq
        exact hq.const_mul (π.prob x)
      have hsum := HasDerivAt.fun_sum hterm
      have hneg : ∑ x : α, π.prob x * -(v x / z t x) ^ 2 =
          -∑ x : α, π.prob x * (v x / z t x) ^ 2 := by
        simp [mul_neg, Finset.sum_neg_distrib]
      rwa [hneg] at hsum
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
    · intro t ht; exact (hφ1 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hev : deriv φ =ᶠ[nhds t] fun s => φ s * π.expect (fun x => v x / z s x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (hφ1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv
      exact (((hφ1 t ht').fun_mul (hL2 t ht)).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hev : deriv φ =ᶠ[nhds t] fun s => φ s * π.expect (fun x => v x / z s x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (hφ1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv
      change deriv (deriv φ) t ≤ 0
      rw [hev.deriv_eq]
      have hd2 := (hφ1 t ht').fun_mul (hL2 t ht)
      rw [hd2.deriv]
      have hcs : (π.expect (fun x => v x / z t x)) ^ 2 ≤
          π.expect (fun x => (v x / z t x) ^ 2) := by
        have hvar : 0 ≤ π.expect (fun x => (v x / z t x - π.expect (fun y => v y / z t y)) ^ 2) :=
          π.expect_nonneg fun x => sq_nonneg _
        have hexp : π.expect (fun x => (v x / z t x - π.expect (fun y => v y / z t y)) ^ 2) =
            π.expect (fun x => (v x / z t x) ^ 2) - (π.expect (fun x => v x / z t x)) ^ 2 := by
          set m := π.expect (fun y => v y / z t y)
          have : (fun x => (v x / z t x - m) ^ 2) =
              fun x => (v x / z t x) ^ 2 - (2 * m) * (v x / z t x) + m ^ 2 := by
            ext x; ring
          rw [this, π.expect_add, π.expect_sub, π.expect_smul, π.expect_const]
          ring
        linarith
      have hφpos : 0 < φ t := Real.exp_pos _
      nlinarith
  · -- Case r ≠ 0, r < 1
    let S : ℝ → ℝ := fun t => π.expect (fun x => (z t x) ^ r)
    let φ : ℝ → ℝ := fun t => (S t) ^ r⁻¹
    have hφ_eq : (fun t => powerMean π r (z t)) = φ := by
      ext t; simp [powerMean, hr0, φ, S]
    rw [hφ_eq]
    have hS_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < S t := fun t ht =>
      π.expect_pos' fun x => Real.rpow_pos_of_pos (hz_pos t ht x) r
    have hS1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt S (r * π.expect (fun x => (z t x) ^ (r - 1) * v x)) t := by
      intro t ht
      unfold S Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s => π.prob x * (z s x) ^ r)
            (π.prob x * (r * (z t x) ^ (r - 1) * v x)) t := by
        intro x _
        have hrp : HasDerivAt (fun s => (z s x) ^ r) (v x * r * (z t x) ^ (r - 1)) t :=
          (hz_deriv t x).rpow_const (Or.inl (ne_of_gt (hz_pos t ht x)))
        have hsimp : v x * r * (z t x) ^ (r - 1) = r * (z t x) ^ (r - 1) * v x := by ring
        rw [hsimp] at hrp
        exact hrp.const_mul (π.prob x)
      have hsum := HasDerivAt.fun_sum hterm
      have hfac : ∑ x : α, π.prob x * (r * (z t x) ^ (r - 1) * v x) =
          r * ∑ x : α, π.prob x * ((z t x) ^ (r - 1) * v x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rwa [hfac] at hsum
    have hφ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((S t) ^ (r⁻¹ - 1) * π.expect (fun x => (z t x) ^ (r - 1) * v x)) t := by
      intro t ht
      have h := (hS1 t ht).rpow_const (p := r⁻¹) (Or.inl (ne_of_gt (hS_pos t ht)))
      have hsimp : (r * π.expect (fun x => (z t x) ^ (r - 1) * v x)) * r⁻¹ * (S t) ^ (r⁻¹ - 1) =
          (S t) ^ (r⁻¹ - 1) * π.expect (fun x => (z t x) ^ (r - 1) * v x) := by
        have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
        calc (r * π.expect (fun x => (z t x) ^ (r - 1) * v x)) * r⁻¹ * (S t) ^ (r⁻¹ - 1)
            = (r * r⁻¹) * ((S t) ^ (r⁻¹ - 1) * π.expect (fun x => (z t x) ^ (r - 1) * v x)) := by ring
          _ = (S t) ^ (r⁻¹ - 1) * π.expect (fun x => (z t x) ^ (r - 1) * v x) := by rw [hr', one_mul]
      rwa [hsimp] at h
    have hA1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => π.expect (fun x => (z s x) ^ (r - 1) * v x))
          ((r - 1) * π.expect (fun x => (z t x) ^ (r - 2) * (v x) ^ 2)) t := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      unfold Law.expect
      have hterm : ∀ x ∈ (Finset.univ : Finset α),
          HasDerivAt (fun s => π.prob x * ((z s x) ^ (r - 1) * v x))
            (π.prob x * ((r - 1) * (z t x) ^ (r - 2) * (v x) ^ 2)) t := by
        intro x _
        have hrp : HasDerivAt (fun s => (z s x) ^ (r - 1))
            (v x * (r - 1) * (z t x) ^ (r - 1 - 1)) t :=
          (hz_deriv t x).rpow_const (Or.inl (ne_of_gt (hz_pos t ht' x)))
        have hmul := (hrp.mul_const (v x)).const_mul (π.prob x)
        have hsimp : π.prob x * (v x * (r - 1) * (z t x) ^ (r - 1 - 1) * v x) =
            π.prob x * ((r - 1) * (z t x) ^ (r - 2) * (v x) ^ 2) := by
          have : r - 1 - 1 = r - 2 := by ring
          rw [this]; ring
        rwa [hsimp] at hmul
      have hsum := HasDerivAt.fun_sum hterm
      have hfac : ∑ x : α, π.prob x * ((r - 1) * (z t x) ^ (r - 2) * (v x) ^ 2) =
          (r - 1) * ∑ x : α, π.prob x * ((z t x) ^ (r - 2) * (v x) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rwa [hfac] at hsum
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
    · intro t ht; exact (hφ1 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hev : deriv φ =ᶠ[nhds t]
          fun s => (S s) ^ (r⁻¹ - 1) * π.expect (fun x => (z s x) ^ (r - 1) * v x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (hφ1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv
      have hB1 : HasDerivAt (fun s => (S s) ^ (r⁻¹ - 1))
          ((r * π.expect (fun x => (z t x) ^ (r - 1) * v x)) * (r⁻¹ - 1) *
            (S t) ^ (r⁻¹ - 1 - 1)) t :=
        (hS1 t ht').rpow_const (Or.inl (ne_of_gt (hS_pos t ht')))
      exact ((hB1.fun_mul (hA1 t ht)).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hev : deriv φ =ᶠ[nhds t]
          fun s => (S s) ^ (r⁻¹ - 1) * π.expect (fun x => (z s x) ^ (r - 1) * v x) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (hφ1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv
      change deriv (deriv φ) t ≤ 0
      rw [hev.deriv_eq]
      have hB1 : HasDerivAt (fun s => (S s) ^ (r⁻¹ - 1))
          ((r * π.expect (fun x => (z t x) ^ (r - 1) * v x)) * (r⁻¹ - 1) *
            (S t) ^ (r⁻¹ - 1 - 1)) t :=
        (hS1 t ht').rpow_const (Or.inl (ne_of_gt (hS_pos t ht')))
      have hd2 := hB1.fun_mul (hA1 t ht)
      rw [hd2.deriv]
      -- Simplify using (r⁻¹ - 1) * r = 1 - r and (S t)^(r⁻¹ - 1) = (S t)^(r⁻¹ - 2) * S t
      set A := π.expect (fun x => (z t x) ^ (r - 1) * v x)
      set C := π.expect (fun x => (z t x) ^ (r - 2) * (v x) ^ 2)
      have hStpos : 0 < S t := hS_pos t ht'
      have hpow_rel : (S t) ^ (r⁻¹ - 1) = (S t) ^ (r⁻¹ - 1 - 1) * S t := by
        rw [← Real.rpow_add_one (ne_of_gt hStpos)]
        congr 1; ring
      have hrr : (r⁻¹ - 1) * r = -(r - 1) := by field_simp [hr0]; ring
      have hval : (r * A) * (r⁻¹ - 1) * (S t) ^ (r⁻¹ - 1 - 1) * A +
          (S t) ^ (r⁻¹ - 1) * ((r - 1) * C) =
          (r - 1) * (S t) ^ (r⁻¹ - 1 - 1) * (S t * C - A ^ 2) := by
        rw [hpow_rel]
        calc (r * A) * (r⁻¹ - 1) * (S t) ^ (r⁻¹ - 1 - 1) * A +
              (S t) ^ (r⁻¹ - 1 - 1) * S t * ((r - 1) * C)
            = ((r⁻¹ - 1) * r) * (S t) ^ (r⁻¹ - 1 - 1) * A ^ 2 +
              (r - 1) * (S t) ^ (r⁻¹ - 1 - 1) * (S t * C) := by ring
          _ = -(r - 1) * (S t) ^ (r⁻¹ - 1 - 1) * A ^ 2 +
              (r - 1) * (S t) ^ (r⁻¹ - 1 - 1) * (S t * C) := by rw [hrr]
          _ = (r - 1) * (S t) ^ (r⁻¹ - 1 - 1) * (S t * C - A ^ 2) := by ring
      rw [hval]
      -- Cauchy-Schwarz: A^2 ≤ S t * C
      have hcs : A ^ 2 ≤ S t * C := by
        have hsum_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
          (fun x => Real.sqrt (π.prob x * (z t x) ^ r))
          (fun x => Real.sqrt (π.prob x * (z t x) ^ (r - 2)) * v x)
        have hLHS : ∑ x : α, Real.sqrt (π.prob x * (z t x) ^ r) *
            (Real.sqrt (π.prob x * (z t x) ^ (r - 2)) * v x) = A := by
          unfold A Law.expect
          refine Finset.sum_congr rfl fun x _ => ?_
          have hp0 : 0 ≤ π.prob x := π.nonneg x
          have hz0 : 0 < z t x := hz_pos t ht' x
          have hmul_sqrt : Real.sqrt (π.prob x * (z t x) ^ r) *
              Real.sqrt (π.prob x * (z t x) ^ (r - 2)) = π.prob x * (z t x) ^ (r - 1) := by
            rw [← Real.sqrt_mul (mul_nonneg hp0 (le_of_lt (Real.rpow_pos_of_pos hz0 r)))]
            have hprod : π.prob x * (z t x) ^ r * (π.prob x * (z t x) ^ (r - 2)) =
                (π.prob x * (z t x) ^ (r - 1)) ^ 2 := by
              have hpow : (z t x) ^ r * (z t x) ^ (r - 2) = ((z t x) ^ (r - 1)) ^ 2 := by
                rw [← Real.rpow_add hz0, sq, ← Real.rpow_add hz0]
                congr 1; ring
              calc π.prob x * (z t x) ^ r * (π.prob x * (z t x) ^ (r - 2))
                  = (π.prob x) ^ 2 * ((z t x) ^ r * (z t x) ^ (r - 2)) := by ring
                _ = (π.prob x) ^ 2 * ((z t x) ^ (r - 1)) ^ 2 := by rw [hpow]
                _ = (π.prob x * (z t x) ^ (r - 1)) ^ 2 := by ring
            rw [hprod, Real.sqrt_sq (mul_nonneg hp0 (le_of_lt (Real.rpow_pos_of_pos hz0 (r - 1))))]
          calc Real.sqrt (π.prob x * (z t x) ^ r) *
                (Real.sqrt (π.prob x * (z t x) ^ (r - 2)) * v x)
              = (Real.sqrt (π.prob x * (z t x) ^ r) *
                Real.sqrt (π.prob x * (z t x) ^ (r - 2))) * v x := by ring
            _ = π.prob x * ((z t x) ^ (r - 1) * v x) := by rw [hmul_sqrt]; ring
        have hRHS1 : ∑ x : α, (Real.sqrt (π.prob x * (z t x) ^ r)) ^ 2 = S t := by
          unfold S Law.expect
          refine Finset.sum_congr rfl fun x _ =>
            Real.sq_sqrt (mul_nonneg (π.nonneg x) (le_of_lt (Real.rpow_pos_of_pos (hz_pos t ht' x) r)))
        have hRHS2 : ∑ x : α, (Real.sqrt (π.prob x * (z t x) ^ (r - 2)) * v x) ^ 2 = C := by
          unfold C Law.expect
          refine Finset.sum_congr rfl fun x _ => by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (π.nonneg x)
              (le_of_lt (Real.rpow_pos_of_pos (hz_pos t ht' x) (r - 2))))]
            ring
        rw [hLHS, hRHS1, hRHS2] at hsum_sq
        exact hsum_sq
      have hfac1 : (r - 1) * (S t) ^ (r⁻¹ - 1 - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (sub_neg.mpr hr))
          (le_of_lt (Real.rpow_pos_of_pos hStpos _))
      exact mul_nonpos_of_nonpos_of_nonneg hfac1 (sub_nonneg.mpr hcs)

/-- `M_r` is concave on positive vectors for every `r < 1`. -/
theorem powerMean_concaveOn (π : Law α) {r : ℝ} (hr : r < 1) :
    ConcaveOn ℝ {f : α → ℝ | ∀ x, 0 < f x} (powerMean π r) := by
  refine ⟨?_, ?_⟩
  · intro f hf g hg a b ha hb hab x
    rcases eq_or_lt_of_le ha with rfl | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hg x
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hf x
      · exact add_pos (mul_pos ha0 (hf x)) (mul_pos hb0 (hg x))
  · intro f hf g hg a b ha hb hab
    have ha' : a = 1 - b := by linarith
    subst ha'
    have hseg := powerMean_segment_concave π hr hf hg
    have h := hseg.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
      (by linarith : 0 ≤ 1 - b) hb (by ring : (1 - b) + b = 1)
    have h0 : (fun x => (1 - (0 : ℝ)) * f x + 0 * g x) = f := by ext x; ring
    have h1 : (fun x => (1 - (1 : ℝ)) * f x + 1 * g x) = g := by ext x; ring
    have hcomb : (fun x => (1 - ((1 - b) * 0 + b * 1)) * f x + ((1 - b) * 0 + b * 1) * g x) =
        (1 - b) • f + b • g := by ext x; simp
    simpa only [h0, h1, hcomb, smul_eq_mul] using h

/-- Finite Jensen inequality for the concave power mean `M_r` (`r < 1`). -/
theorem powerMean_convex_comb {ι : Type*} (π : Law α) {r : ℝ} (hr : r < 1)
    (s : Finset ι) (w : ι → ℝ) (f : ι → α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, ∀ x, 0 < f i x) :
    ∑ i ∈ s, w i * powerMean π r (f i) ≤
      powerMean π r (fun x => ∑ i ∈ s, w i * f i x) := by
  have h := (powerMean_concaveOn π hr).le_map_sum hw hsum hf
  have heq : (∑ i ∈ s, w i • f i) = (fun x => ∑ i ∈ s, w i * f i x) := by
    ext x; simp [Finset.sum_apply, smul_eq_mul]
  simpa only [smul_eq_mul, heq] using h

theorem resamplingOp_expect (π : Law α) (ρ : ℝ) (f : α → ℝ) :
    π.expect (resamplingOp π ρ f) = π.expect f := by
  unfold resamplingOp
  rw [π.expect_add, π.expect_const, π.expect_smul, π.expect_sub, π.expect_const]
  ring

theorem resamplingOp_pos (π : Law α) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) (x : α) :
    0 < resamplingOp π ρ f x := by
  have h1 : resamplingOp π ρ f x = (1 - ρ) * π.expect f + ρ * f x := by
    unfold resamplingOp; ring
  rw [h1]
  have he : 0 < π.expect f := π.expect_pos' hf
  rcases eq_or_lt_of_le hρ0 with rfl | hρ0'
  · simpa using he
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hρ1) (le_of_lt he))
      (mul_pos hρ0' (hf x))

theorem resamplingOp_comp (π : Law α) (σ ρ : ℝ) (f : α → ℝ) :
    resamplingOp π σ (resamplingOp π ρ f) = resamplingOp π (σ * ρ) f := by
  ext x
  change π.expect (resamplingOp π ρ f) + σ * (resamplingOp π ρ f x - π.expect (resamplingOp π ρ f)) =
    π.expect f + σ * ρ * (f x - π.expect f)
  rw [resamplingOp_expect]
  unfold resamplingOp
  ring

theorem psiEntropy_one : psiEntropy 1 = 0 := by
  simp [psiEntropy]

theorem psiEntropy_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ psiEntropy v := by
  have h : 1 - v⁻¹ ≤ Real.log v := by
    have := Real.add_one_le_exp (-Real.log v)
    rw [Real.exp_neg, Real.exp_log hv] at this
    linarith
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hv)
  rw [mul_sub, mul_one, mul_inv_cancel₀ (ne_of_gt hv)] at hmul
  unfold psiEntropy; linarith

theorem psiEntropy_pos {v : ℝ} (hv : 0 < v) (hne : v ≠ 1) : 0 < psiEntropy v := by
  have hlog_ne : -Real.log v ≠ 0 := by
    intro h0
    apply hne
    have : Real.log v = 0 := by linarith
    have := congrArg Real.exp this
    simpa [Real.exp_log hv] using this
  have h := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_neg, Real.exp_log hv] at h
  have hmul := mul_lt_mul_of_pos_left (show 1 - v⁻¹ < Real.log v by linarith) hv
  rw [mul_sub, mul_one, mul_inv_cancel₀ (ne_of_gt hv)] at hmul
  unfold psiEntropy; linarith

theorem entropy_eq_expect_psiEntropy (π : Law α) {h : α → ℝ} (hmean : π.expect h = 1) :
    entropy π h = π.expect (fun x => psiEntropy (h x)) := by
  unfold entropy psiEntropy
  rw [hmean, Real.log_one, mul_zero, sub_zero]
  rw [π.expect_add, π.expect_sub, hmean, π.expect_const]
  ring

theorem entropy_smul (π : Law α) {c : ℝ} (hc : 0 < c) {h : α → ℝ} (hh : ∀ x, 0 < h x) :
    entropy π (fun x => c * h x) = c * entropy π h := by
  unfold entropy
  have hmean : π.expect (fun x => c * h x) = c * π.expect h := π.expect_smul c h
  have hpos : 0 < π.expect h := π.expect_pos' hh
  have h1 : π.expect (fun x => c * h x * Real.log (c * h x)) =
      c * Real.log c * π.expect h + c * π.expect (fun x => h x * Real.log (h x)) := by
    have : (fun x => c * h x * Real.log (c * h x)) =
        fun x => (c * Real.log c) * h x + c * (h x * Real.log (h x)) := by
      ext x
      rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (hh x))]
      ring
    rw [this, π.expect_add, π.expect_smul, π.expect_smul]
  rw [h1, hmean, Real.log_mul (ne_of_gt hc) (ne_of_gt hpos)]
  ring

theorem entropy_nonneg (π : Law α) {h : α → ℝ} (hh : ∀ x, 0 < h x) :
    0 ≤ entropy π h := by
  have hm : 0 < π.expect h := π.expect_pos' hh
  have hnorm : entropy π h = π.expect h * entropy π (fun x => (π.expect h)⁻¹ * h x) := by
    have := entropy_smul π (inv_pos.mpr hm) hh
    rw [this]; field_simp [ne_of_gt hm]
  rw [hnorm]
  refine mul_nonneg (le_of_lt hm) ?_
  rw [entropy_eq_expect_psiEntropy]
  · exact π.expect_nonneg fun x => psiEntropy_nonneg (mul_pos (inv_pos.mpr hm) (hh x))
  · rw [π.expect_smul, inv_mul_cancel₀ (ne_of_gt hm)]

theorem entropy_pos (π : Law α) {h : α → ℝ} (hh : ∀ x, 0 < h x) (hnc : ∃ x y, h x ≠ h y) :
    0 < entropy π h := by
  have hm : 0 < π.expect h := π.expect_pos' hh
  have hnorm : entropy π h = π.expect h * entropy π (fun x => (π.expect h)⁻¹ * h x) := by
    have := entropy_smul π (inv_pos.mpr hm) hh
    rw [this]; field_simp [ne_of_gt hm]
  rw [hnorm]
  refine mul_pos hm ?_
  rw [entropy_eq_expect_psiEntropy]
  · have hex : ∃ x0, (π.expect h)⁻¹ * h x0 ≠ 1 := by
      rcases hnc with ⟨x, y, hxy⟩
      by_cases hx : (π.expect h)⁻¹ * h x = 1
      · refine ⟨y, fun hy => hxy ?_⟩
        exact mul_left_cancel₀ (ne_of_gt (inv_pos.mpr hm)) (by rw [hx, hy])
      · exact ⟨x, hx⟩
    rcases hex with ⟨x0, hx0⟩
    unfold Law.expect
    exact Finset.sum_pos'
      (fun x _ => mul_nonneg (π.nonneg x) (psiEntropy_nonneg (mul_pos (inv_pos.mpr hm) (hh x))))
      ⟨x0, Finset.mem_univ x0, mul_pos (π.pos x0) (psiEntropy_pos (mul_pos (inv_pos.mpr hm) (hh x0)) hx0)⟩
  · rw [π.expect_smul, inv_mul_cancel₀ (ne_of_gt hm)]

theorem variance_nonneg (π : Law α) (g : α → ℝ) : 0 ≤ variance π g :=
  π.expect_nonneg fun _ => sq_nonneg _

theorem variance_pos (π : Law α) {g : α → ℝ} (hnc : ∃ x y, g x ≠ g y) :
    0 < variance π g := by
  have hex : ∃ x0, g x0 ≠ π.expect g := by
    rcases hnc with ⟨x, y, hxy⟩
    by_cases hx : g x = π.expect g
    · exact ⟨y, fun hy => hxy (by rw [hx, hy])⟩
    · exact ⟨x, hx⟩
  rcases hex with ⟨x0, hx0⟩
  unfold variance Law.expect
  exact Finset.sum_pos' (fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _))
    ⟨x0, Finset.mem_univ x0, mul_pos (π.pos x0) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx0))⟩

end PowerMean

end SliceRevHyper
