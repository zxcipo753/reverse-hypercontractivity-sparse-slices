module

public import SliceRevHyper.SliceExtension
public import SliceRevHyper.ScalarCost

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section EdgeKernelQ

/-- Edge integrand `Q_s(x, y) = x^s y^{1-s} + y^s x^{1-s} - x - y` from Proposition 8. -/
noncomputable def edgeKernelQ (s x y : ℝ) : ℝ :=
  x ^ s * y ^ (1 - s) + y ^ s * x ^ (1 - s) - x - y

theorem edgeKernelQ_eq_neg_mul (s : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    edgeKernelQ s x y = -(x ^ s - y ^ s) * (x ^ (1 - s) - y ^ (1 - s)) := by
  have hx1 : x ^ s * x ^ (1 - s) = x := by
    rw [← Real.rpow_add hx]; simp
  have hy1 : y ^ s * y ^ (1 - s) = y := by
    rw [← Real.rpow_add hy]; simp
  unfold edgeKernelQ
  linarith

theorem edgeKernelQ_nonneg {s x y : ℝ} (hs : s < 0 ∨ 1 < s) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ edgeKernelQ s x y := by
  rw [edgeKernelQ_eq_neg_mul s hx hy]
  rcases le_total x y with hxy | hyx
  · rcases hs with hneg | hgt
    · have h1 : y ^ s ≤ x ^ s := Real.rpow_le_rpow_of_nonpos hx hxy (le_of_lt hneg)
      have h2 : x ^ (1 - s) ≤ y ^ (1 - s) := Real.rpow_le_rpow (le_of_lt hx) hxy (by linarith)
      nlinarith
    · have h1 : x ^ s ≤ y ^ s := Real.rpow_le_rpow (le_of_lt hx) hxy (by linarith)
      have h2 : y ^ (1 - s) ≤ x ^ (1 - s) := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
      nlinarith
  · rcases hs with hneg | hgt
    · have h1 : x ^ s ≤ y ^ s := Real.rpow_le_rpow_of_nonpos hy hyx (le_of_lt hneg)
      have h2 : y ^ (1 - s) ≤ x ^ (1 - s) := Real.rpow_le_rpow (le_of_lt hy) hyx (by linarith)
      nlinarith
    · have h1 : y ^ s ≤ x ^ s := Real.rpow_le_rpow (le_of_lt hy) hyx (by linarith)
      have h2 : x ^ (1 - s) ≤ y ^ (1 - s) := Real.rpow_le_rpow_of_nonpos hy hyx (by linarith)
      nlinarith

theorem edgeKernelQ_self (s : ℝ) {x : ℝ} (hx : 0 < x) : edgeKernelQ s x x = 0 := by
  rw [edgeKernelQ_eq_neg_mul s hx hx]; ring

theorem edgeKernelQ_smul (s : ℝ) {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    edgeKernelQ s (c * x) (c * y) = c * edgeKernelQ s x y := by
  unfold edgeKernelQ
  rw [Real.mul_rpow (le_of_lt hc) (le_of_lt hx), Real.mul_rpow (le_of_lt hc) (le_of_lt hy),
    Real.mul_rpow (le_of_lt hc) (le_of_lt hy), Real.mul_rpow (le_of_lt hc) (le_of_lt hx)]
  have hc1 : c ^ s * c ^ (1 - s) = c := by rw [← Real.rpow_add hc]; simp
  calc c ^ s * x ^ s * (c ^ (1 - s) * y ^ (1 - s)) + c ^ s * y ^ s * (c ^ (1 - s) * x ^ (1 - s)) -
        c * x - c * y
      = (c ^ s * c ^ (1 - s)) * (x ^ s * y ^ (1 - s) + y ^ s * x ^ (1 - s)) - c * x - c * y := by ring
    _ = c * (x ^ s * y ^ (1 - s) + y ^ s * x ^ (1 - s) - x - y) := by rw [hc1]; ring

/-- Perspective convexity: for `s < 0` or `s > 1`, `(∑ w_i x_i)^s (∑ w_i y_i)^{1-s} ≤ ∑ w_i x_i^s y_i^{1-s}`. -/
private lemma rpow_perspective_jensen {ι : Type*} {s : ℝ} (hs : s < 0 ∨ 1 < s)
    (t : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1)
    (hx : ∀ i ∈ t, 0 < x i) (hy : ∀ i ∈ t, 0 < y i) :
    (∑ i ∈ t, w i * x i) ^ s * (∑ i ∈ t, w i * y i) ^ (1 - s) ≤
      ∑ i ∈ t, w i * ((x i) ^ s * (y i) ^ (1 - s)) := by
  have hY_pos : 0 < ∑ i ∈ t, w i * y i := by
    have hex : ∃ i ∈ t, 0 < w i := by
      by_contra h; push Not at h
      have h0 : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hw i hi)
      linarith
    rcases hex with ⟨i₀, hi₀, hw₀⟩
    exact Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (le_of_lt (hy i hi)))
      ⟨i₀, hi₀, mul_pos hw₀ (hy i₀ hi₀)⟩
  set Y := ∑ i ∈ t, w i * y i
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun z : ℝ => z ^ s) := by
    apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
    · intro z hz; exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz))).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ioi] at hz
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz))).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ioi] at hz
      have hev : deriv (fun u : ℝ => u ^ s) =ᶠ[nhds z] fun u => s * u ^ (s - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with u hu
        exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
      have hd := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (ne_of_gt hz))).const_mul s
      exact (hd.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ioi] at hz
      have hev : deriv (fun u : ℝ => u ^ s) =ᶠ[nhds z] fun u => s * u ^ (s - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with u hu
        exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
      have hd := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (ne_of_gt hz))).const_mul s
      change 0 ≤ deriv (deriv (fun u : ℝ => u ^ s)) z
      rw [hev.deriv_eq, hd.deriv]
      have hcoeff : 0 ≤ s * (s - 1) := by rcases hs with h | h <;> nlinarith
      rw [← mul_assoc]
      exact mul_nonneg hcoeff (le_of_lt (Real.rpow_pos_of_pos hz _))
  let p : ι → ℝ := fun i => w i * y i / Y
  have hp_nn : ∀ i ∈ t, 0 ≤ p i := fun i hi =>
    div_nonneg (mul_nonneg (hw i hi) (le_of_lt (hy i hi))) (le_of_lt hY_pos)
  have hp_sum : ∑ i ∈ t, p i = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self (ne_of_gt hY_pos)
  have hj := hconv.map_sum_le (t := t) (w := p) (p := fun i => x i / y i) hp_nn hp_sum
    (fun i hi => div_pos (hx i hi) (hy i hi))
  have hLHS : ∑ i ∈ t, p i • (x i / y i) = (∑ i ∈ t, w i * x i) / Y := by
    simp only [smul_eq_mul, p]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hyne : y i ≠ 0 := ne_of_gt (hy i hi)
    field_simp [ne_of_gt hY_pos, hyne]
  have hRHS : ∑ i ∈ t, p i • (x i / y i) ^ s = Y⁻¹ * ∑ i ∈ t, w i * ((x i) ^ s * (y i) ^ (1 - s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [smul_eq_mul, p]
    rw [Real.div_rpow (le_of_lt (hx i hi)) (le_of_lt (hy i hi))]
    have hy1 : y i * ((y i) ^ s)⁻¹ = (y i) ^ (1 - s) := by
      have h1 : y i * ((y i) ^ s)⁻¹ = (y i) ^ (1 : ℝ) * (y i) ^ (-s) := by
        rw [Real.rpow_one, Real.rpow_neg (le_of_lt (hy i hi))]
      rw [h1, ← Real.rpow_add (hy i hi), sub_eq_add_neg]
    have hyne : (y i) ^ s ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hy i hi) s)
    calc w i * y i / Y * ((x i) ^ s / (y i) ^ s)
        = Y⁻¹ * (w i * ((x i) ^ s * (y i * ((y i) ^ s)⁻¹))) := by ring
      _ = Y⁻¹ * (w i * ((x i) ^ s * (y i) ^ (1 - s))) := by rw [hy1]
  rw [hLHS, hRHS] at hj
  have hX_pos : 0 < ∑ i ∈ t, w i * x i := by
    have hex : ∃ i ∈ t, 0 < w i := by
      by_contra h; push Not at h
      have h0 : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hw i hi)
      linarith
    rcases hex with ⟨i₀, hi₀, hw₀⟩
    exact Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (le_of_lt (hx i hi)))
      ⟨i₀, hi₀, mul_pos hw₀ (hx i₀ hi₀)⟩
  rw [Real.div_rpow (le_of_lt hX_pos) (le_of_lt hY_pos)] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hY_pos)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hY_pos), one_mul] at hmul
  have hYpow : Y * ((∑ i ∈ t, w i * x i) ^ s / Y ^ s) = (∑ i ∈ t, w i * x i) ^ s * Y ^ (1 - s) := by
    have h1 : Y * (Y ^ s)⁻¹ = Y ^ (1 - s) := by
      have h0 : Y * (Y ^ s)⁻¹ = Y ^ (1 : ℝ) * Y ^ (-s) := by
        rw [Real.rpow_one, Real.rpow_neg (le_of_lt hY_pos)]
      rw [h0, ← Real.rpow_add hY_pos, sub_eq_add_neg]
    rw [div_eq_mul_inv]; calc Y * ((∑ i ∈ t, w i * x i) ^ s * (Y ^ s)⁻¹)
        = (∑ i ∈ t, w i * x i) ^ s * (Y * (Y ^ s)⁻¹) := by ring
      _ = (∑ i ∈ t, w i * x i) ^ s * Y ^ (1 - s) := by rw [h1]
  rwa [hYpow] at hmul

/-- Joint convexity of `Q_s(x, y)` for `s < 0` or `s > 1` (finite Jensen form). -/
theorem edgeKernelQ_jensen {ι : Type*} {s : ℝ} (hs : s < 0 ∨ 1 < s)
    (t : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1)
    (hx : ∀ i ∈ t, 0 < x i) (hy : ∀ i ∈ t, 0 < y i) :
    edgeKernelQ s (∑ i ∈ t, w i * x i) (∑ i ∈ t, w i * y i) ≤
      ∑ i ∈ t, w i * edgeKernelQ s (x i) (y i) := by
  have h1 := rpow_perspective_jensen hs t w x y hw hsum hx hy
  have h2 := rpow_perspective_jensen hs t w y x hw hsum hy hx
  unfold edgeKernelQ
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end EdgeKernelQ

section PropositionEight

/-- Exact `Q_s` edge-sum formula for `-(sliceGen n k hk).dirichlet (h^s) (h^{1-s})`. -/
theorem sliceGen_neg_dirichlet_eq_Q {n k : ℕ} (hk : k ≤ n) {s : ℝ}
    {h : Slice n k → ℝ} (hh : ∀ S, 0 < h S) :
    -(sliceGen n k hk).dirichlet (fun S => (h S) ^ s) (fun S => (h S) ^ (1 - s)) =
      (2 * (n : ℝ) * (Nat.choose n k : ℝ))⁻¹ *
        ∑ S : Slice n k, ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
          edgeKernelQ s (h S) (h (swapSlice x y S)) := by
  rw [(sliceGen n k hk).dirichlet_eq_edge_sum]
  have hrew : -((1 / 2 : ℝ) * ∑ S : Slice n k, ∑ T : Slice n k,
      (sliceLaw n k hk).prob S * (-(sliceGen n k hk).mat S T) *
        ((h S) ^ s - (h T) ^ s) * ((h S) ^ (1 - s) - (h T) ^ (1 - s))) =
      (1 / 2 : ℝ) * ∑ S : Slice n k, ∑ T : Slice n k,
        (Nat.choose n k : ℝ)⁻¹ * (-sliceGenMat n k S T) * edgeKernelQ s (h S) (h T) := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hQ := edgeKernelQ_eq_neg_mul s (hh S) (hh T)
    have hp : (sliceLaw n k hk).prob S = (Nat.choose n k : ℝ)⁻¹ := by
      simp [sliceLaw, Law.uniform]
    change -((sliceLaw n k hk).prob S * (-sliceGenMat n k S T) *
        ((h S) ^ s - (h T) ^ s) * ((h S) ^ (1 - s) - (h T) ^ (1 - s))) = _
    rw [hp, hQ]; ring
  rw [hrew]
  have hrow : ∀ S : Slice n k, ∑ T : Slice n k,
      (Nat.choose n k : ℝ)⁻¹ * (-sliceGenMat n k S T) * edgeKernelQ s (h S) (h T) =
      ((n : ℝ) * (Nat.choose n k : ℝ))⁻¹ *
        ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1, edgeKernelQ s (h S) (h (swapSlice x y S)) := by
    intro S
    have hterm : ∀ T : Slice n k,
        (Nat.choose n k : ℝ)⁻¹ * (-sliceGenMat n k S T) * edgeKernelQ s (h S) (h T) =
        if (S.1 \ T.1).card = 1 then
          ((n : ℝ) * (Nat.choose n k : ℝ))⁻¹ * edgeKernelQ s (h S) (h T)
        else 0 := by
      intro T
      rw [sliceGenMat_apply]
      by_cases hTS : T = S
      · subst hTS; simp [edgeKernelQ_self s (hh T)]
      · simp only [hTS, ↓reduceIte]
        by_cases hd : (S.1 \ T.1).card = 1
        · simp only [hd, ↓reduceIte]; ring
        · simp [hd]
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => swapSlice p.1 p.2 S) ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rw [Finset.mem_product, Finset.mem_sdiff] at hxy
      have hST : S.1 \ (swapSlice x y S).1 = {x} := by
        ext z; simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase hxy.1 hxy.2.2,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hnot⟩; push Not at hnot; by_contra hzx; exact absurd hzS (hnot.2 hzx)
        · rintro rfl; exact ⟨hxy.1, fun h' => by rcases h' with rfl | ⟨h1, _⟩ <;> [exact hxy.2.2 hxy.1; exact h1 rfl]⟩
      simp [hST]
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      rw [Finset.mem_product, Finset.mem_sdiff] at h1 h2
      have hx1 : S.1 \ (swapSlice x₁ y₁ S).1 = {x₁} := by
        ext z; simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase h1.1 h1.2.2,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hnot⟩; push Not at hnot; by_contra hzx; exact absurd hzS (hnot.2 hzx)
        · rintro rfl; exact ⟨h1.1, fun h' => by rcases h' with rfl | ⟨h', _⟩ <;> [exact h1.2.2 h1.1; exact h' rfl]⟩
      have hx2 : S.1 \ (swapSlice x₂ y₂ S).1 = {x₂} := by
        ext z; simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase h2.1 h2.2.2,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hnot⟩; push Not at hnot; by_contra hzx; exact absurd hzS (hnot.2 hzx)
        · rintro rfl; exact ⟨h2.1, fun h' => by rcases h' with rfl | ⟨h', _⟩ <;> [exact h2.2.2 h2.1; exact h' rfl]⟩
      have hy1 : (swapSlice x₁ y₁ S).1 \ S.1 = {y₁} := by
        ext z; simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase h1.1 h1.2.2,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨_, hzS⟩, hnot⟩ <;> [rfl; exact absurd hzS hnot]
        · rintro rfl; exact ⟨Or.inl rfl, h1.2.2⟩
      have hy2 : (swapSlice x₂ y₂ S).1 \ S.1 = {y₂} := by
        ext z; simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase h2.1 h2.2.2,
          Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨_, hzS⟩, hnot⟩ <;> [rfl; exact absurd hzS hnot]
        · rintro rfl; exact ⟨Or.inl rfl, h2.2.2⟩
      rw [heq] at hx1 hy1
      exact Prod.ext (Finset.singleton_injective (hx1.symm.trans hx2))
        (Finset.singleton_injective (hy1.symm.trans hy2))
    · intro T hT
      have hd : (S.1 \ T.1).card = 1 := (Finset.mem_filter.mp hT).2
      have hd2 : (T.1 \ S.1).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S.1 T.1
        have h2 := Finset.card_sdiff_add_card_inter T.1 S.1
        rw [Finset.inter_comm] at h2; rw [S.2] at h1; rw [T.2] at h2; omega
      rcases Finset.card_eq_one.mp hd with ⟨x, hx⟩
      rcases Finset.card_eq_one.mp hd2 with ⟨y, hy⟩
      have hxS : x ∈ S.1 ∧ x ∉ T.1 := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
      have hyT : y ∈ T.1 ∧ y ∉ S.1 := Finset.mem_sdiff.mp (hy.symm ▸ Finset.mem_singleton_self y)
      refine ⟨(x, y), Finset.mem_product.mpr ⟨hxS.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyT.2⟩⟩, ?_⟩
      apply Subtype.ext
      rw [swapSlice_eq_insert_erase hxS.1 hyT.2]
      ext z; simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hzx, hzS⟩)
        · exact hyT.1
        · by_contra hzT
          have : z ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hzS, hzT⟩
          rw [hx, Finset.mem_singleton] at this; exact hzx this
      · intro hzT
        by_cases hzy : z = y
        · exact Or.inl hzy
        · right; refine ⟨fun hzx => hxS.2 (hzx ▸ hzT), ?_⟩
          by_contra hzS
          have : z ∈ T.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hzT, hzS⟩
          rw [hy, Finset.mem_singleton] at this; exact hzy this
    · intro ⟨x, y⟩ _; rfl
  simp_rw [hrow, ← Finset.mul_sum]
  ring

lemma markFiber_card {n k : ℕ} (z : Fin (n + 1)) (A : Slice n k) :
    (insert z (A.1.map (Fin.succAboveEmb z))).card = k + 1 := by
  have hnot : z ∉ A.1.map (Fin.succAboveEmb z) := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
    intro a _; exact Fin.succAbove_ne z a
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map, A.2]

/-- Canonical fiber embedding `Slice n k → Slice (n + 1) (k + 1)` inserting a marked label `z : Fin (n + 1)`
via `Fin.succAboveEmb z`. -/
def markFiber {n k : ℕ} (z : Fin (n + 1)) (A : Slice n k) : Slice (n + 1) (k + 1) :=
  ⟨insert z (A.1.map (Fin.succAboveEmb z)), markFiber_card z A⟩

theorem mem_markFiber {n k : ℕ} (z : Fin (n + 1)) (A : Slice n k) :
    z ∈ (markFiber z A).1 := Finset.mem_insert_self z _

theorem markFiber_injective {n k : ℕ} (z : Fin (n + 1)) : Function.Injective (@markFiber n k z) := by
  intro A B h
  have hset : insert z (A.1.map (Fin.succAboveEmb z)) = insert z (B.1.map (Fin.succAboveEmb z)) :=
    congrArg Subtype.val h
  have hnotA : z ∉ A.1.map (Fin.succAboveEmb z) := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]; intro a _; exact Fin.succAbove_ne z a
  have hnotB : z ∉ B.1.map (Fin.succAboveEmb z) := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]; intro a _; exact Fin.succAbove_ne z a
  have hmap : A.1.map (Fin.succAboveEmb z) = B.1.map (Fin.succAboveEmb z) := by
    have := congrArg (fun s => Finset.erase s z) hset
    simpa [Finset.erase_insert hnotA, Finset.erase_insert hnotB] using this
  apply Subtype.ext; ext a
  have hiff := Finset.ext_iff.mp hmap (z.succAbove a)
  simpa [Finset.mem_map, Fin.succAboveEmb_apply] using hiff

theorem markFiber_surjective {n k : ℕ} (z : Fin (n + 1)) (S : Slice (n + 1) (k + 1)) (hz : z ∈ S.1) :
    ∃ A : Slice n k, markFiber z A = S := by
  let B : Finset (Fin n) := Finset.univ.filter (fun a : Fin n => z.succAbove a ∈ S.1)
  have hmap : B.map (Fin.succAboveEmb z) = S.1.erase z := by
    ext w
    simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.succAboveEmb_apply, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨Fin.succAbove_ne z a, ha⟩
    · rintro ⟨hwz, hwS⟩
      rcases Fin.exists_succAbove_eq hwz with ⟨a, rfl⟩
      exact ⟨a, hwS, rfl⟩
  have hcard : B.card = k := by
    have h1 := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_erase_of_mem hz, S.2] at h1
    omega
  refine ⟨⟨B, hcard⟩, ?_⟩
  apply Subtype.ext
  change insert z (B.map (Fin.succAboveEmb z)) = S.1
  rw [hmap, Finset.insert_erase hz]

theorem markFiber_swapSlice {n k : ℕ} (z : Fin (n + 1)) (a b : Fin n) (A : Slice n k) :
    swapSlice (z.succAbove a) (z.succAbove b) (markFiber z A) = markFiber z (swapSlice a b A) := by
  apply Subtype.ext; ext w
  simp only [markFiber, mem_swapSlice, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
  have hne_a : z.succAbove a ≠ z := Fin.succAbove_ne z a
  have hne_b : z.succAbove b ≠ z := Fin.succAbove_ne z b
  by_cases hwz : w = z
  · rw [hwz]
    have hsw : Equiv.swap (z.succAbove a) (z.succAbove b) z = z :=
      Equiv.swap_apply_of_ne_of_ne hne_a.symm hne_b.symm
    simp [hsw]
  · rcases Fin.exists_succAbove_eq hwz with ⟨c, rfl⟩
    have hsw : Equiv.swap (z.succAbove a) (z.succAbove b) (z.succAbove c) =
        z.succAbove (Equiv.swap a b c) := by
      by_cases hca : c = a
      · subst hca; simp
      · by_cases hcb : c = b
        · subst hcb; simp
        · have h1 : z.succAbove c ≠ z.succAbove a := fun h => hca (Fin.succAbove_right_injective h)
          have h2 : z.succAbove c ≠ z.succAbove b := fun h => hcb (Fin.succAbove_right_injective h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hca hcb]
    rw [hsw]
    simp only [Fin.succAbove_ne z, false_or]
    constructor
    · rintro ⟨d, hd, heq⟩
      have hd_eq : d = Equiv.swap a b c := Fin.succAbove_right_injective heq
      exact ⟨c, by rwa [← hd_eq], rfl⟩
    · rintro ⟨d, hd, heq⟩
      have hd_eq : d = c := Fin.succAbove_right_injective heq
      subst hd_eq
      exact ⟨Equiv.swap a b d, hd, rfl⟩

/-- Exact induction step for Proposition 8 (`prop:upper`) at fixed `d = n - k ≥ 1` and `r < 1, r ≠ 0`. -/
private lemma slice_entropy_harmonic_ind (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : r < 1) (hr0 : r ≠ 0) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ h : Slice (d + k) k → ℝ, (∀ S, 0 < h S) →
        entropy (sliceLaw (d + k) k (Nat.le_add_left _ _)) h ≤
          r ^ 2 * scalarCostB r *
            ((((d + k : ℕ) : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, ((d + j : ℕ) : ℝ)⁻¹) *
            (-(sliceGen (d + k) k (Nat.le_add_left _ _)).dirichlet
              (fun S => (h S) ^ r⁻¹) (fun S => (h S) ^ (1 - r⁻¹))) := by
  intro k hk1
  have hs : r⁻¹ < 0 ∨ 1 < r⁻¹ := by
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · exact Or.inl (inv_lt_zero.mpr hneg)
    · exact Or.inr ((one_lt_inv₀ hpos).mpr hr)
  -- Induct on m = k - 1 so k = m + 1 ≥ 1!
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    -- Base case k = 1: sliceGen (d + 1) 1 is isomorphic to resamplingGen (Law.uniform (Fin (d + 1)))!
    intro h hh
    let N := d + 1
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    let e : Fin N ≃ Slice N 1 := sliceOneEquiv N
    have hcoeff : (((d + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc 1 1, ((d + j : ℕ) : ℝ)⁻¹ = 1 := by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    rw [hcoeff, mul_one]
    -- Apply resampling_cost_le_B on Law.uniform (Fin N) to u z = (h (e z))^(r⁻¹)!
    let u : Fin N → ℝ := fun z => (h (e z)) ^ r⁻¹
    have hu : ∀ z, 0 < u z := fun z => Real.rpow_pos_of_pos (hh (e z)) r⁻¹
    have hur : (fun z => (u z) ^ r) = fun z => h (e z) := by
      ext z; simp only [u, ← Real.rpow_mul (le_of_lt (hh (e z))), inv_mul_cancel₀ hr0, Real.rpow_one]
    have hur1 : (fun z => (u z) ^ (r - 1)) = fun z => (h (e z)) ^ (1 - r⁻¹) := by
      ext z; simp only [u, ← Real.rpow_mul (le_of_lt (hh (e z)))]
      congr 1; field_simp [hr0]
    have hEnt_eq : entropy (sliceLaw N 1 (by omega)) h = entropy (Law.uniform (Fin N)) (fun z => h (e z)) := by
      have hexp : ∀ φ : Slice N 1 → ℝ, (sliceLaw N 1 (by omega)).expect φ =
          (Law.uniform (Fin N)).expect (fun z => φ (e z)) := fun φ => by
        unfold Law.expect sliceLaw Law.uniform
        simp only [card_slice, Nat.choose_one_right, Fintype.card_fin]
        exact (Equiv.sum_comp e _).symm
      unfold entropy; rw [hexp, hexp]
    have hDir_eq : (sliceGen N 1 (by omega)).dirichlet (fun S => (h S) ^ r⁻¹) (fun S => (h S) ^ (1 - r⁻¹)) =
        (RevGenerator.resamplingGen (Law.uniform (Fin N))).dirichlet u (fun z => (u z) ^ (r - 1)) := by
      rw [hur1]
      have hmat : ∀ i j : Fin N,
          sliceGenMat N 1 (e i) (e j) = (RevGenerator.resamplingGen (Law.uniform (Fin N))).mat i j := by
        intro i j
        rw [sliceGenMat_apply]
        simp only [RevGenerator.resamplingGen, Matrix.of_apply, Law.uniform, Fintype.card_fin]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, Nat.one_mul]
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
        · have hne : e j ≠ e i := fun h' => hji (e.injective h')
          have hcard : ((e i).1 \ (e j).1).card = 1 := by
            have hsdiff : ({i} : Finset (Fin N)) \ {j} = {i} := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl; exact Ne.symm hji
            simp [e, sliceOneEquiv, hsdiff]
          simp [hne, Ne.symm hji, hcard]
      have hp1 : ∀ S : Slice N 1, (sliceLaw N 1 (by omega)).prob S = (N : ℝ)⁻¹ := fun _ => by
        simp [sliceLaw, Law.uniform]
      have hp2 : ∀ i : Fin N, (Law.uniform (Fin N)).prob i = (N : ℝ)⁻¹ := fun _ => by
        simp [Law.uniform]
      unfold RevGenerator.dirichlet Law.inner Law.expect
      simp only [sliceGen, hp1, hp2, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => by rw [hmat i j]
    rw [hEnt_eq, hDir_eq, ← hur]
    by_cases hnc : ∃ x y : Fin N, u x ≠ u y
    · have hcost := resampling_cost_le_B (Law.uniform (Fin N)) hr
      have hquot : (RevGenerator.resamplingGen (Law.uniform (Fin N))).powerEntropyQuotient r u ≤
          ENNReal.ofReal (scalarCostB r) :=
        le_trans (le_sSup (s := {v : ℝ≥0∞ | ∃ w : Fin N → ℝ, (∀ z, 0 < w z) ∧ (∃ x y, w x ≠ w y) ∧
          v = (RevGenerator.resamplingGen (Law.uniform (Fin N))).powerEntropyQuotient r w})
          ⟨u, hu, hnc, rfl⟩) hcost
      unfold RevGenerator.powerEntropyQuotient at hquot
      simp only [hr0, ↓reduceIte] at hquot
      have hden_nn : 0 ≤ r ^ 2 * (-(RevGenerator.resamplingGen (Law.uniform (Fin N))).dirichlet u
          (fun z => (u z) ^ (r - 1))) :=
        mul_nonneg (sq_nonneg r) ((RevGenerator.resamplingGen (Law.uniform (Fin N))).neg_dirichlet_power_nonneg hr hu)
      rcases eq_or_lt_of_le hden_nn with hd0 | hdpos
      · exfalso
        rw [← hd0, ENNReal.ofReal_zero] at hquot
        have hnum_pos : 0 < entropy (Law.uniform (Fin N)) (fun z => (u z) ^ r) := by
          apply entropy_pos _ (fun z => Real.rpow_pos_of_pos (hu z) r)
          rcases hnc with ⟨x, y, hxy⟩
          refine ⟨x, y, fun hpow => hxy ?_⟩
          have := congrArg (fun v : ℝ => v ^ r⁻¹) hpow
          simpa [← Real.rpow_mul (le_of_lt (hu x)), ← Real.rpow_mul (le_of_lt (hu y)),
            mul_inv_cancel₀ hr0, Real.rpow_one] using this
        rw [ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hnum_pos))] at hquot
        exact ENNReal.ofReal_ne_top (le_antisymm le_top hquot)
      · rw [ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hdpos)))
          (Or.inl ENNReal.ofReal_ne_top)] at hquot
        rw [← ENNReal.ofReal_mul (le_of_lt (scalarCostB_pos hr))] at hquot
        have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hquot
        rw [ENNReal.toReal_ofReal (entropy_nonneg _ (fun z => Real.rpow_pos_of_pos (hu z) r)),
          ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (scalarCostB_pos hr)) (le_of_lt hdpos))] at hmono
        linarith
    · push Not at hnc
      have hconst : u = fun _ => u ⟨0, by omega⟩ := by ext z; exact hnc z _
      rw [hconst]
      have hent0 : entropy (Law.uniform (Fin N)) (fun _ => (u ⟨0, by omega⟩) ^ r) = 0 := by
        unfold entropy; simp [Law.expect_const]
      have hdir0 : (RevGenerator.resamplingGen (Law.uniform (Fin N))).dirichlet
          (fun _ => u ⟨0, by omega⟩) (fun _ => (u ⟨0, by omega⟩) ^ (r - 1)) = 0 := by
        rw [(RevGenerator.resamplingGen (Law.uniform (Fin N))).dirichlet_eq_edge_sum]; simp
      rw [hent0, hdir0]; simp
  | succ m ih =>
    -- Induction step: k = m + 1 ≥ 1, K = m + 2, N = d + m + 2, N - 1 = d + m + 1!
    intro h hh
    let k' : ℕ := m + 1
    let K : ℕ := m + 2
    let N : ℕ := d + m + 2
    let N' : ℕ := d + m + 1
    have hK_eq : m + 1 + 1 = K := rfl
    have hN_eq : d + (m + 1 + 1) = N := by omega
    have hN'_eq : d + k' = N' := by omega
    -- Normalize h to mean 1 by 1-homogeneity of BOTH entropy and Q_s!
    set Z := (sliceLaw (d + (m + 1 + 1)) (m + 1 + 1) (by omega)).expect h
    have hZ_pos : 0 < Z := (sliceLaw (d + (m + 1 + 1)) (m + 1 + 1) (by omega)).expect_pos' hh
    suffices hnorm : ∀ h₁ : Slice (N' + 1) (k' + 1) → ℝ, (∀ S, 0 < h₁ S) →
        (sliceLaw (N' + 1) (k' + 1) (by omega)).expect h₁ = 1 →
        entropy (sliceLaw (N' + 1) (k' + 1) (by omega)) h₁ ≤
          r ^ 2 * scalarCostB r *
            ((((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 (k' + 1), ((d + j : ℕ) : ℝ)⁻¹) *
            (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
              (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) by
      -- Reduce general positive h to h₁ = Z⁻¹ * h!
      have hsub_eq : d + (m + 1 + 1) = N' + 1 := by omega
      have hk_eq' : m + 1 + 1 = k' + 1 := rfl
      -- Transport along the definitional equality d + (m + 1 + 1) = (d + (m + 1)) + 1!
      let h₁ : Slice (N' + 1) (k' + 1) → ℝ := fun S => Z⁻¹ * h S
      have hh1_pos : ∀ S, 0 < h₁ S := fun S => mul_pos (inv_pos.mpr hZ_pos) (hh S)
      have hh1_mean : (sliceLaw (N' + 1) (k' + 1) (by omega)).expect h₁ = 1 := by
        change (sliceLaw (d + (m + 1 + 1)) (m + 1 + 1) (by omega)).expect (fun S => Z⁻¹ * h S) = 1
        rw [(sliceLaw (d + (m + 1 + 1)) (m + 1 + 1) (by omega)).expect_smul, inv_mul_cancel₀ (ne_of_gt hZ_pos)]
      have h1 := hnorm h₁ hh1_pos hh1_mean
      have hent_sc : entropy (sliceLaw (N' + 1) (k' + 1) (by omega)) h₁ =
          Z⁻¹ * entropy (sliceLaw (N' + 1) (k' + 1) (by omega)) h :=
        entropy_smul _ (inv_pos.mpr hZ_pos) hh
      have hdir_sc : -(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹)) =
          Z⁻¹ * (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h S) ^ r⁻¹) (fun S => (h S) ^ (1 - r⁻¹))) := by
        have hh' : ∀ S : Slice (N' + 1) (k' + 1), 0 < h S := hh
        rw [sliceGen_neg_dirichlet_eq_Q (by omega) hh1_pos, sliceGen_neg_dirichlet_eq_Q (by omega) hh']
        have hQ_sc : ∀ S T : Slice (N' + 1) (k' + 1),
            edgeKernelQ r⁻¹ (h₁ S) (h₁ T) = Z⁻¹ * edgeKernelQ r⁻¹ (h S) (h T) := fun S T =>
          edgeKernelQ_smul r⁻¹ (inv_pos.mpr hZ_pos) (hh' S) (hh' T)
        simp_rw [hQ_sc, ← Finset.mul_sum]; ring
      rw [hent_sc, hdir_sc] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hZ_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hZ_pos), one_mul] at hmul
      have hR : Z * (r ^ 2 * scalarCostB r *
            ((((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 (k' + 1), ((d + j : ℕ) : ℝ)⁻¹) *
            (Z⁻¹ * -(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
              (fun S => (h S) ^ r⁻¹) (fun S => (h S) ^ (1 - r⁻¹)))) =
          r ^ 2 * scalarCostB r *
            ((((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 (k' + 1), ((d + j : ℕ) : ℝ)⁻¹) *
            (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
              (fun S => (h S) ^ r⁻¹) (fun S => (h S) ^ (1 - r⁻¹))) := by
        have hZne : Z ≠ 0 := ne_of_gt hZ_pos
        field_simp [hZne]
      rw [hR] at hmul
      exact hmul
    -- Now prove the normalized case h₁ with mean 1 on Slice (N' + 1) (k' + 1)!
    intro h₁ hh1 hh1_mean
    let _ : Nonempty (Fin (N' + 1)) := ⟨⟨0, by omega⟩⟩
    -- Fiber expectation hz(z) = E[h₁(markFiber z A)]!
    let hz : Fin (N' + 1) → ℝ := fun z =>
      (sliceLaw N' k' (by omega)).expect (fun A => h₁ (markFiber z A))
    have hhz_pos : ∀ z, 0 < hz z := fun z =>
      (sliceLaw N' k' (by omega)).expect_pos' (fun A => hh1 (markFiber z A))
    -- Combinatorial identity: (k' + 1) * choose (N' + 1) (k' + 1) = (N' + 1) * choose N' k'!
    have hchoose_nat : (k' + 1) * Nat.choose (N' + 1) (k' + 1) = (N' + 1) * Nat.choose N' k' := by
      have := Nat.add_one_mul_choose_eq N' k'
      linarith
    have hchoose_r : ((k' + 1 : ℕ) : ℝ) * (Nat.choose (N' + 1) (k' + 1) : ℝ) =
        ((N' + 1 : ℕ) : ℝ) * (Nat.choose N' k' : ℝ) := by exact_mod_cast hchoose_nat
    have hch1_pos : (0 : ℝ) < Nat.choose (N' + 1) (k' + 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch0_pos : (0 : ℝ) < Nat.choose N' k' :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hN1_pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N')
    have hk1_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k')
    -- Double-counting on marked fibers:
    -- (N' + 1)⁻¹ ∑ z, (choose N' k')⁻¹ ∑ A, F(markFiber z A) = (choose (N' + 1) (k' + 1))⁻¹ ∑ S, F S!
    have hmark_avg : ∀ F : Slice (N' + 1) (k' + 1) → ℝ,
        (Law.uniform (Fin (N' + 1))).expect (fun z =>
          (sliceLaw N' k' (by omega)).expect (fun A => F (markFiber z A))) =
        (sliceLaw (N' + 1) (k' + 1) (by omega)).expect F := by
      intro F
      have hsum_eq : ∑ z : Fin (N' + 1), ∑ A : Slice N' k', F (markFiber z A) =
          ((k' + 1 : ℕ) : ℝ) * ∑ S : Slice (N' + 1) (k' + 1), F S := by
        have hbij : ∑ z : Fin (N' + 1), ∑ A : Slice N' k', F (markFiber z A) =
            ∑ S : Slice (N' + 1) (k' + 1), ∑ z : {w : Fin (N' + 1) // w ∈ S.1}, F S := by
          rw [← Fintype.sum_prod_type', ← Fintype.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨markFiber p.1 p.2, ⟨p.1, mem_markFiber p.1 p.2⟩⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro ⟨z₁, A₁⟩ _ ⟨z₂, A₂⟩ _ heq
            have hS : markFiber z₁ A₁ = markFiber z₂ A₂ := congrArg Sigma.fst heq
            have hz_eq : z₁ = z₂ := by
              have h2 := congrArg (fun q : (S : Slice (N' + 1) (k' + 1)) × {w : Fin (N' + 1) // w ∈ S.1} => q.2.1) heq
              exact h2
            subst hz_eq
            exact Prod.ext rfl (markFiber_injective z₁ hS)
          · intro ⟨S, ⟨z, hzS⟩⟩ _
            rcases markFiber_surjective z S hzS with ⟨A, hA⟩
            refine ⟨(z, A), Finset.mem_univ _, ?_⟩
            subst hA; rfl
        rw [hbij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, S.2, nsmul_eq_mul]
      unfold Law.expect sliceLaw Law.uniform
      simp only [Fintype.card_fin, card_slice]
      have hpull : ∑ z : Fin (N' + 1), ((N' + 1 : ℕ) : ℝ)⁻¹ *
          ∑ A : Slice N' k', (Nat.choose N' k' : ℝ)⁻¹ * F (markFiber z A) =
          (((N' + 1 : ℕ) : ℝ) * (Nat.choose N' k' : ℝ))⁻¹ *
            ∑ z : Fin (N' + 1), ∑ A : Slice N' k', F (markFiber z A) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => by ring
      rw [hpull, hsum_eq, ← mul_assoc, ← Finset.mul_sum]
      congr 1
      field_simp [ne_of_gt hN1_pos, ne_of_gt hch0_pos, ne_of_gt hch1_pos, ne_of_gt hk1_pos]
      nlinarith [hchoose_r]
    -- Entropy chain rule (eq:chain)!
    have hhz_mean : (Law.uniform (Fin (N' + 1))).expect hz = 1 := by
      rw [← hh1_mean]; exact hmark_avg h₁
    have hchain : entropy (sliceLaw (N' + 1) (k' + 1) (by omega)) h₁ =
        entropy (Law.uniform (Fin (N' + 1))) hz +
        (Law.uniform (Fin (N' + 1))).expect (fun z =>
          entropy (sliceLaw N' k' (by omega)) (fun A => h₁ (markFiber z A))) := by
      have h1 := hmark_avg (fun S => h₁ S * Real.log (h₁ S))
      unfold entropy
      rw [hh1_mean, hhz_mean, Real.log_one, mul_zero, sub_zero, sub_zero]
      rw [← h1]
      have hsub : (Law.uniform (Fin (N' + 1))).expect (fun z =>
          (sliceLaw N' k' (by omega)).expect (fun A => h₁ (markFiber z A) * Real.log (h₁ (markFiber z A))) -
          hz z * Real.log (hz z)) =
          (Law.uniform (Fin (N' + 1))).expect (fun z =>
            (sliceLaw N' k' (by omega)).expect (fun A => h₁ (markFiber z A) * Real.log (h₁ (markFiber z A)))) -
          (Law.uniform (Fin (N' + 1))).expect (fun z => hz z * Real.log (hz z)) :=
        (Law.uniform (Fin (N' + 1))).expect_sub _ _
      dsimp only [hz] at hsub ⊢
      linarith
    -- Term 1 bound: Ent(hz) ≤ r^2 * B(r) * (1 / (k' + 1)) * D_slice(N' + 1, k' + 1, h₁)!
    have hterm1 : entropy (Law.uniform (Fin (N' + 1))) hz ≤
        r ^ 2 * scalarCostB r * (((k' + 1 : ℕ) : ℝ)⁻¹ *
          (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹)))) := by
      -- Step 1a: Lemma 7 on Law.uniform (Fin (N' + 1)) gives Ent(hz) ≤ r^2 * B(r) * (2 (N'+1)^2)⁻¹ ∑_{z, z'} Q_s(hz z, hz z')!
      have hlem7 : entropy (Law.uniform (Fin (N' + 1))) hz ≤
          r ^ 2 * scalarCostB r *
            ((2 * ((N' + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1),
              edgeKernelQ r⁻¹ (hz z) (hz z')) := by
        let u : Fin (N' + 1) → ℝ := fun z => (hz z) ^ r⁻¹
        have hu : ∀ z, 0 < u z := fun z => Real.rpow_pos_of_pos (hhz_pos z) r⁻¹
        have hur : (fun z => (u z) ^ r) = hz := by
          ext z; simp only [u, ← Real.rpow_mul (le_of_lt (hhz_pos z)), inv_mul_cancel₀ hr0, Real.rpow_one]
        have hur1 : (fun z => (u z) ^ (r - 1)) = fun z => (hz z) ^ (1 - r⁻¹) := by
          ext z; simp only [u, ← Real.rpow_mul (le_of_lt (hhz_pos z))]; congr 1; field_simp [hr0]
        have hdir_Q : -(RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).dirichlet u
            (fun z => (u z) ^ (r - 1)) =
            (2 * ((N' + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1),
              edgeKernelQ r⁻¹ (hz z) (hz z') := by
          rw [hur1, (RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).dirichlet_eq_edge_sum]
          have hrew : -((1 / 2 : ℝ) * ∑ z, ∑ z', (Law.uniform (Fin (N' + 1))).prob z *
              (-(RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).mat z z') *
              (u z - u z') * ((hz z) ^ (1 - r⁻¹) - (hz z') ^ (1 - r⁻¹))) =
              (2 * ((N' + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ z, ∑ z', edgeKernelQ r⁻¹ (hz z) (hz z') := by
            rw [← mul_neg, ← Finset.sum_neg_distrib]
            have h1 : (1 / 2 : ℝ) * ∑ z : Fin (N' + 1), -∑ z' : Fin (N' + 1),
                (Law.uniform (Fin (N' + 1))).prob z *
                  (-(RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).mat z z') *
                  (u z - u z') * ((hz z) ^ (1 - r⁻¹) - (hz z') ^ (1 - r⁻¹)) =
                ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1),
                  (2 * ((N' + 1 : ℕ) : ℝ) ^ 2)⁻¹ * edgeKernelQ r⁻¹ (hz z) (hz z') := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_neg_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z' _ => ?_
              by_cases hzz : z = z'
              · subst hzz; simp [edgeKernelQ_self r⁻¹ (hhz_pos z)]
              · have hQ := edgeKernelQ_eq_neg_mul r⁻¹ (hhz_pos z) (hhz_pos z')
                simp only [RevGenerator.resamplingGen, Matrix.of_apply, Law.uniform, Fintype.card_fin,
                  hzz, ↓reduceIte, zero_sub, neg_neg]
                rw [hQ]; dsimp only [u]; ring
            rw [h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
          exact hrew
        rw [← hdir_Q, ← hur]
        by_cases hnc : ∃ x y : Fin (N' + 1), u x ≠ u y
        · have hcost := resampling_cost_le_B (Law.uniform (Fin (N' + 1))) hr
          have hquot : (RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).powerEntropyQuotient r u ≤
              ENNReal.ofReal (scalarCostB r) :=
            le_trans (le_sSup (s := {v : ℝ≥0∞ | ∃ w : Fin (N' + 1) → ℝ, (∀ z, 0 < w z) ∧ (∃ x y, w x ≠ w y) ∧
              v = (RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).powerEntropyQuotient r w})
              ⟨u, hu, hnc, rfl⟩) hcost
          unfold RevGenerator.powerEntropyQuotient at hquot
          simp only [hr0, ↓reduceIte] at hquot
          have hden_nn : 0 ≤ r ^ 2 * (-(RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).dirichlet u
              (fun z => (u z) ^ (r - 1))) :=
            mul_nonneg (sq_nonneg r) ((RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).neg_dirichlet_power_nonneg hr hu)
          rcases eq_or_lt_of_le hden_nn with hd0 | hdpos
          · exfalso
            rw [← hd0, ENNReal.ofReal_zero] at hquot
            have hnum_pos : 0 < entropy (Law.uniform (Fin (N' + 1))) (fun z => (u z) ^ r) := by
              apply entropy_pos _ (fun z => Real.rpow_pos_of_pos (hu z) r)
              rcases hnc with ⟨x, y, hxy⟩
              refine ⟨x, y, fun hpow => hxy ?_⟩
              have := congrArg (fun v : ℝ => v ^ r⁻¹) hpow
              simpa [← Real.rpow_mul (le_of_lt (hu x)), ← Real.rpow_mul (le_of_lt (hu y)),
                mul_inv_cancel₀ hr0, Real.rpow_one] using this
            rw [ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hnum_pos))] at hquot
            exact ENNReal.ofReal_ne_top (le_antisymm le_top hquot)
          · rw [ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hdpos)))
              (Or.inl ENNReal.ofReal_ne_top)] at hquot
            rw [← ENNReal.ofReal_mul (le_of_lt (scalarCostB_pos hr))] at hquot
            have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hquot
            rw [ENNReal.toReal_ofReal (entropy_nonneg _ (fun z => Real.rpow_pos_of_pos (hu z) r)),
              ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (scalarCostB_pos hr)) (le_of_lt hdpos))] at hmono
            linarith
        · push Not at hnc
          have hconst : u = fun _ => u ⟨0, by omega⟩ := by ext z; exact hnc z _
          rw [hconst]
          have hent0 : entropy (Law.uniform (Fin (N' + 1))) (fun _ => (u ⟨0, by omega⟩) ^ r) = 0 := by
            unfold entropy; simp [Law.expect_const]
          have hdir0 : (RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).dirichlet
              (fun _ => u ⟨0, by omega⟩) (fun _ => (u ⟨0, by omega⟩) ^ (r - 1)) = 0 := by
            rw [(RevGenerator.resamplingGen (Law.uniform (Fin (N' + 1)))).dirichlet_eq_edge_sum]; simp
          rw [hent0, hdir0]; simp
      -- Step 1b: For every z, z', Q_s(hz z, hz z') ≤ (choose N' k')⁻¹ ∑ A, Q_s(h₁(markFiber z A), h₁(swapSlice z z' (markFiber z A)))!
      have hjensen_zz' : ∀ z z' : Fin (N' + 1),
          edgeKernelQ r⁻¹ (hz z) (hz z') ≤
            (Nat.choose N' k' : ℝ)⁻¹ * ∑ A : Slice N' k',
              edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (swapSlice z z' (markFiber z A))) := by
        intro z z'
        -- Show hz z' = (choose N' k')⁻¹ ∑ A, h₁ (swapSlice z z' (markFiber z A))!
        have hhz'_swap : hz z' = ∑ A : Slice N' k',
            (sliceLaw N' k' (by omega)).prob A * h₁ (swapSlice z z' (markFiber z A)) := by
          unfold hz Law.expect sliceLaw Law.uniform
          simp only [card_slice]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          -- Bijection A ↦ B with markFiber z' B = swapSlice z z' (markFiber z A)!
          symm
          refine Finset.sum_bij (fun A _ => (markFiber_surjective z' (swapSlice z z' (markFiber z A))
              (by rw [mem_swapSlice, Equiv.swap_apply_right]; exact mem_markFiber z A)).choose)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro A₁ _ A₂ _ heq
            have h1 := (markFiber_surjective z' (swapSlice z z' (markFiber z A₁))
              (by rw [mem_swapSlice, Equiv.swap_apply_right]; exact mem_markFiber z A₁)).choose_spec
            have h2 := (markFiber_surjective z' (swapSlice z z' (markFiber z A₂))
              (by rw [mem_swapSlice, Equiv.swap_apply_right]; exact mem_markFiber z A₂)).choose_spec
            rw [heq] at h1
            have hsw : swapSlice z z' (markFiber z A₁) = swapSlice z z' (markFiber z A₂) := h1.symm.trans h2
            have hmk := congrArg (swapSlice z z') hsw
            simp only [swapSlice_invol] at hmk
            exact markFiber_injective z hmk
          · intro B _
            have hz_in : z ∈ (swapSlice z z' (markFiber z' B)).1 := by
              rw [mem_swapSlice, Equiv.swap_apply_left]; exact mem_markFiber z' B
            rcases markFiber_surjective z (swapSlice z z' (markFiber z' B)) hz_in with ⟨A, hA⟩
            refine ⟨A, Finset.mem_univ _, ?_⟩
            apply markFiber_injective z'
            have hspec := (markFiber_surjective z' (swapSlice z z' (markFiber z A))
              (by rw [mem_swapSlice, Equiv.swap_apply_right]; exact mem_markFiber z A)).choose_spec
            rw [hspec, hA, swapSlice_invol]
          · intro A _
            have hspec := (markFiber_surjective z' (swapSlice z z' (markFiber z A))
              (by rw [mem_swapSlice, Equiv.swap_apply_right]; exact mem_markFiber z A)).choose_spec
            rw [hspec]
        have hj := edgeKernelQ_jensen hs (Finset.univ : Finset (Slice N' k'))
          (fun A => (sliceLaw N' k' (by omega)).prob A)
          (fun A => h₁ (markFiber z A))
          (fun A => h₁ (swapSlice z z' (markFiber z A)))
          (fun A _ => (sliceLaw N' k' (by omega)).nonneg A)
          (sliceLaw N' k' (by omega)).sum_one
          (fun A _ => hh1 _) (fun A _ => hh1 _)
        rw [← hhz'_swap] at hj
        have hprob : ∀ A : Slice N' k', (sliceLaw N' k' (by omega)).prob A = (Nat.choose N' k' : ℝ)⁻¹ := fun _ => by
          simp [sliceLaw, Law.uniform]
        have hhz_z : hz z = (Nat.choose N' k' : ℝ)⁻¹ * ∑ A : Slice N' k', h₁ (markFiber z A) := by
          unfold hz Law.expect
          simp_rw [hprob, ← Finset.mul_sum]
        simp_rw [hprob, ← Finset.mul_sum] at hj
        rwa [← hhz_z] at hj
      -- Step 1c: Sum over (z, z') and identify with (k' + 1)⁻¹ * D_slice!
      have hsum_Q : (2 * ((N' + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1),
          edgeKernelQ r⁻¹ (hz z) (hz z') ≤
          ((k' + 1 : ℕ) : ℝ)⁻¹ * (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) := by
        have h1 : ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1), edgeKernelQ r⁻¹ (hz z) (hz z') ≤
            (Nat.choose N' k' : ℝ)⁻¹ * ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1), ∑ A : Slice N' k',
              edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (swapSlice z z' (markFiber z A))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun z' _ => hjensen_zz' z z'
        have h2 : ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1), ∑ A : Slice N' k',
            edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (swapSlice z z' (markFiber z A))) =
            ∑ S : Slice (N' + 1) (k' + 1), ∑ z ∈ S.1, ∑ z' ∈ Finset.univ \ S.1,
              edgeKernelQ r⁻¹ (h₁ S) (h₁ (swapSlice z z' S)) := by
          -- Swap z' and A, then use marked-fiber bijection (z, A) ↔ (S, z ∈ S)!
          have hswap1 : ∑ z : Fin (N' + 1), ∑ z' : Fin (N' + 1), ∑ A : Slice N' k',
              edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (swapSlice z z' (markFiber z A))) =
              ∑ z : Fin (N' + 1), ∑ A : Slice N' k', ∑ z' : Fin (N' + 1),
                edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (swapSlice z z' (markFiber z A))) :=
            Finset.sum_congr rfl fun z _ => Finset.sum_comm
          rw [hswap1, ← Fintype.sum_prod_type']
          have hbij : ∑ p : Fin (N' + 1) × Slice N' k', ∑ z' : Fin (N' + 1),
              edgeKernelQ r⁻¹ (h₁ (markFiber p.1 p.2)) (h₁ (swapSlice p.1 z' (markFiber p.1 p.2))) =
              ∑ q : (S : Slice (N' + 1) (k' + 1)) × {z : Fin (N' + 1) // z ∈ S.1},
                ∑ z' : Fin (N' + 1), edgeKernelQ r⁻¹ (h₁ q.1) (h₁ (swapSlice q.2.1 z' q.1)) := by
            refine Finset.sum_bij (fun p _ => ⟨markFiber p.1 p.2, ⟨p.1, mem_markFiber p.1 p.2⟩⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro ⟨z₁, A₁⟩ _ ⟨z₂, A₂⟩ _ heq
              have hS := congrArg Sigma.fst heq
              have hz_eq : z₁ = z₂ := congrArg (fun q : (S : Slice (N' + 1) (k' + 1)) × {z : Fin (N' + 1) // z ∈ S.1} => q.2.1) heq
              subst hz_eq; exact Prod.ext rfl (markFiber_injective z₁ hS)
            · intro ⟨S, ⟨z, hzS⟩⟩ _
              rcases markFiber_surjective z S hzS with ⟨A, hA⟩
              exact ⟨(z, A), Finset.mem_univ _, by subst hA; rfl⟩
          rw [hbij, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_coe_sort S.1 (fun z => ∑ z' : Fin (N' + 1), edgeKernelQ r⁻¹ (h₁ S) (h₁ (swapSlice z z' S)))]
          refine Finset.sum_congr rfl fun z hzS => ?_
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun z' _ hz' => ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hz'
          rw [swapSlice_eq_self_of_mem hzS hz', edgeKernelQ_self r⁻¹ (hh1 S)]
        rw [h2] at h1
        rw [sliceGen_neg_dirichlet_eq_Q (by omega) hh1]
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * ((N' + 1 : ℕ) : ℝ) ^ 2))
        have hcoeff : (2 * ((N' + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (Nat.choose N' k' : ℝ)⁻¹ =
            ((k' + 1 : ℕ) : ℝ)⁻¹ * (2 * ((N' + 1 : ℕ) : ℝ) * (Nat.choose (N' + 1) (k' + 1) : ℝ))⁻¹ := by
          field_simp [ne_of_gt hN1_pos, ne_of_gt hch0_pos, ne_of_gt hch1_pos, ne_of_gt hk1_pos]
          nlinarith [hchoose_r]
        rwa [← mul_assoc, hcoeff, mul_assoc] at hmul
      exact le_trans hlem7 (mul_le_mul_of_nonneg_left hsum_Q (mul_nonneg (sq_nonneg r) (le_of_lt (scalarCostB_pos hr))))
    -- Term 2 bound: E_z[Ent(h₁ ∘ markFiber z)] ≤ r^2 * B(r) * ((N'+1)/(k'+1) * ∑_{j=1}^{k'} 1/(d+j)) * D_slice!
    have hterm2 : (Law.uniform (Fin (N' + 1))).expect (fun z =>
          entropy (sliceLaw N' k' (by omega)) (fun A => h₁ (markFiber z A))) ≤
        r ^ 2 * scalarCostB r *
          ((((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
          (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) := by
      -- Apply induction hypothesis ih to each fiber z!
      have hfib : ∀ z : Fin (N' + 1),
          entropy (sliceLaw N' k' (by omega)) (fun A => h₁ (markFiber z A)) ≤
          r ^ 2 * scalarCostB r *
            (((N' : ℝ) / (k' : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
            (-(sliceGen N' k' (by omega)).dirichlet
              (fun A => (h₁ (markFiber z A)) ^ r⁻¹) (fun A => (h₁ (markFiber z A)) ^ (1 - r⁻¹))) :=
        fun z => ih (by omega) (fun A => h₁ (markFiber z A)) (fun A => hh1 _)
      have havg_ih : (Law.uniform (Fin (N' + 1))).expect (fun z =>
            entropy (sliceLaw N' k' (by omega)) (fun A => h₁ (markFiber z A))) ≤
          r ^ 2 * scalarCostB r *
            (((N' : ℝ) / (k' : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
            (Law.uniform (Fin (N' + 1))).expect (fun z =>
              -(sliceGen N' k' (by omega)).dirichlet
                (fun A => (h₁ (markFiber z A)) ^ r⁻¹) (fun A => (h₁ (markFiber z A)) ^ (1 - r⁻¹))) := by
        rw [← (Law.uniform (Fin (N' + 1))).expect_smul]
        exact (Law.uniform (Fin (N' + 1))).expect_mono hfib
      -- Exact double-counting identity for average of fiber Dirichlet energies:
      -- E_z[D_slice(N', k', h₁ ∘ markFiber z)] = (k' * (N'+1) / ((k'+1) * N')) * D_slice(N'+1, k'+1, h₁)!
      have hdir_avg : (Law.uniform (Fin (N' + 1))).expect (fun z =>
            -(sliceGen N' k' (by omega)).dirichlet
              (fun A => (h₁ (markFiber z A)) ^ r⁻¹) (fun A => (h₁ (markFiber z A)) ^ (1 - r⁻¹))) =
          (((k' : ℝ) * ((N' + 1 : ℕ) : ℝ)) / (((k' + 1 : ℕ) : ℝ) * (N' : ℝ))) *
            (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
              (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) := by
        have hfib_Q : ∀ z : Fin (N' + 1),
            -(sliceGen N' k' (by omega)).dirichlet
              (fun A => (h₁ (markFiber z A)) ^ r⁻¹) (fun A => (h₁ (markFiber z A)) ^ (1 - r⁻¹)) =
            (2 * (N' : ℝ) * (Nat.choose N' k' : ℝ))⁻¹ *
              ∑ A : Slice N' k', ∑ a ∈ A.1, ∑ b ∈ Finset.univ \ A.1,
                edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (markFiber z (swapSlice a b A))) := fun z =>
          sliceGen_neg_dirichlet_eq_Q (by omega) (fun A => hh1 (markFiber z A))
        simp_rw [hfib_Q]
        rw [sliceGen_neg_dirichlet_eq_Q (by omega) hh1]
        -- Core triple-sum double-counting:
        -- ∑ z, ∑ A, ∑ a ∈ A, ∑ b ∉ A, Q(h₁(markFiber z A), h₁(markFiber z (swap a b A))) =
        --   k' * ∑ S, ∑ x ∈ S, ∑ y ∉ S, Q(h₁ S, h₁(swap x y S))!
        have htriple : ∑ z : Fin (N' + 1), ∑ A : Slice N' k', ∑ a ∈ A.1, ∑ b ∈ Finset.univ \ A.1,
            edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (markFiber z (swapSlice a b A))) =
            (k' : ℝ) * ∑ S : Slice (N' + 1) (k' + 1), ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
              edgeKernelQ r⁻¹ (h₁ S) (h₁ (swapSlice x y S)) := by
          -- Step A: Rewrite inner sum over a ∈ A, b ∉ A as sum over x ∈ (markFiber z A) \ {z}, y ∉ markFiber z A!
          have hstepA : ∀ (z : Fin (N' + 1)) (A : Slice N' k'),
              ∑ a ∈ A.1, ∑ b ∈ Finset.univ \ A.1,
                edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (markFiber z (swapSlice a b A))) =
              ∑ x ∈ (markFiber z A).1.erase z, ∑ y ∈ Finset.univ \ (markFiber z A).1,
                edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (swapSlice x y (markFiber z A))) := by
            intro z A
            refine Finset.sum_bij (fun a _ => z.succAbove a) ?_ ?_ ?_ ?_
            · intro a ha
              simp only [Finset.mem_erase, markFiber, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
              exact ⟨Fin.succAbove_ne z a, Or.inr ⟨a, ha, rfl⟩⟩
            · intro a₁ _ a₂ _ h; exact Fin.succAbove_right_injective h
            · intro x hx
              simp only [Finset.mem_erase, markFiber, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply] at hx
              rcases hx.2 with rfl | ⟨a, ha, rfl⟩
              · exact absurd rfl hx.1
              · exact ⟨a, ha, rfl⟩
            · intro a _
              refine Finset.sum_bij (fun b _ => z.succAbove b) ?_ ?_ ?_ ?_
              · intro b hb
                rw [Finset.mem_sdiff] at hb
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, markFiber, Finset.mem_insert,
                  Finset.mem_map, Fin.succAboveEmb_apply, not_or, not_exists, not_and]
                exact ⟨Fin.succAbove_ne z b, fun c hc heq => hb.2 (Fin.succAbove_right_injective heq ▸ hc)⟩
              · intro b₁ _ b₂ _ h; exact Fin.succAbove_right_injective h
              · intro y hy
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, markFiber, Finset.mem_insert,
                  Finset.mem_map, Fin.succAboveEmb_apply, not_or, not_exists, not_and] at hy
                rcases Fin.exists_succAbove_eq hy.1 with ⟨b, rfl⟩
                exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hb => hy.2 b hb rfl⟩, rfl⟩
              · intro b _; rw [← markFiber_swapSlice]
          simp_rw [hstepA]
          -- Step B: Reindex (z, A) ↔ (S, z ∈ S)!
          rw [← Fintype.sum_prod_type']
          have hbij : ∑ p : Fin (N' + 1) × Slice N' k',
              ∑ x ∈ (markFiber p.1 p.2).1.erase p.1, ∑ y ∈ Finset.univ \ (markFiber p.1 p.2).1,
                edgeKernelQ r⁻¹ (h₁ (markFiber p.1 p.2)) (h₁ (swapSlice x y (markFiber p.1 p.2))) =
              ∑ q : (S : Slice (N' + 1) (k' + 1)) × {z : Fin (N' + 1) // z ∈ S.1},
                ∑ x ∈ q.1.1.erase q.2.1, ∑ y ∈ Finset.univ \ q.1.1,
                  edgeKernelQ r⁻¹ (h₁ q.1) (h₁ (swapSlice x y q.1)) := by
            refine Finset.sum_bij (fun p _ => ⟨markFiber p.1 p.2, ⟨p.1, mem_markFiber p.1 p.2⟩⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro ⟨z₁, A₁⟩ _ ⟨z₂, A₂⟩ _ heq
              have hS := congrArg Sigma.fst heq
              have hz_eq : z₁ = z₂ := congrArg (fun q : (S : Slice (N' + 1) (k' + 1)) × {z : Fin (N' + 1) // z ∈ S.1} => q.2.1) heq
              subst hz_eq; exact Prod.ext rfl (markFiber_injective z₁ hS)
            · intro ⟨S, ⟨z, hzS⟩⟩ _
              rcases markFiber_surjective z S hzS with ⟨A, hA⟩
              exact ⟨(z, A), Finset.mem_univ _, by subst hA; rfl⟩
          rw [hbij, Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_coe_sort S.1 (fun z => ∑ x ∈ S.1.erase z, ∑ y ∈ Finset.univ \ S.1,
            edgeKernelQ r⁻¹ (h₁ S) (h₁ (swapSlice x y S)))]
          -- For each fixed S: ∑ z ∈ S, ∑ x ∈ S.erase z, g(x) = (|S| - 1) * ∑ x ∈ S, g(x) = k' * ∑ x ∈ S, g(x)!
          let gS : Fin (N' + 1) → ℝ := fun x => ∑ y ∈ Finset.univ \ S.1, edgeKernelQ r⁻¹ (h₁ S) (h₁ (swapSlice x y S))
          have hS_cnt : ∑ z ∈ S.1, ∑ x ∈ S.1.erase z, gS x = (k' : ℝ) * ∑ x ∈ S.1, gS x := by
            have h1 : ∀ z ∈ S.1, ∑ x ∈ S.1.erase z, gS x = (∑ x ∈ S.1, gS x) - gS z := fun z hz => by
              have := Finset.add_sum_erase S.1 gS hz; linarith
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, S.2, nsmul_eq_mul]
            push_cast; ring
          exact hS_cnt
        unfold Law.expect Law.uniform
        simp only [Fintype.card_fin]
        have hpull : ∑ z : Fin (N' + 1), ((N' + 1 : ℕ) : ℝ)⁻¹ *
            ((2 * (N' : ℝ) * (Nat.choose N' k' : ℝ))⁻¹ *
              ∑ A : Slice N' k', ∑ a ∈ A.1, ∑ b ∈ Finset.univ \ A.1,
                edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (markFiber z (swapSlice a b A)))) =
            (((N' + 1 : ℕ) : ℝ) * (2 * (N' : ℝ) * (Nat.choose N' k' : ℝ)))⁻¹ *
              ∑ z : Fin (N' + 1), ∑ A : Slice N' k', ∑ a ∈ A.1, ∑ b ∈ Finset.univ \ A.1,
                edgeKernelQ r⁻¹ (h₁ (markFiber z A)) (h₁ (markFiber z (swapSlice a b A))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
        rw [hpull, htriple, ← mul_assoc]
        conv_rhs => rw [← mul_assoc]
        congr 1
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
        have hch_eq : (Nat.choose (N' + 1) (k' + 1) : ℝ) =
            ((N' + 1 : ℕ) : ℝ) * (Nat.choose N' k' : ℝ) / ((k' + 1 : ℕ) : ℝ) :=
          (eq_div_iff (ne_of_gt hk1_pos)).mpr (by linarith [hchoose_r])
        rw [hch_eq]
        field_simp [ne_of_gt hN1_pos, ne_of_gt hN'_pos, ne_of_gt hch0_pos, ne_of_gt hk1_pos]
      rw [hdir_avg] at havg_ih
      have hN'_ne : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk'_ne : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1_ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
      have hcancel : (((N' : ℝ) / (k' : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
          (((k' : ℝ) * ((N' + 1 : ℕ) : ℝ)) / (((k' + 1 : ℕ) : ℝ) * (N' : ℝ))) =
          (((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹ := by
        field_simp [hN'_ne, hk'_ne, hk1_ne]
      calc (Law.uniform (Fin (N' + 1))).expect (fun z =>
              entropy (sliceLaw N' k' (by omega)) (fun A => h₁ (markFiber z A)))
          ≤ r ^ 2 * scalarCostB r *
              (((N' : ℝ) / (k' : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
              ((((k' : ℝ) * ((N' + 1 : ℕ) : ℝ)) / (((k' + 1 : ℕ) : ℝ) * (N' : ℝ))) *
                (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
                  (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹)))) := havg_ih
        _ = r ^ 2 * scalarCostB r *
              ((((N' : ℝ) / (k' : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
                (((k' : ℝ) * ((N' + 1 : ℕ) : ℝ)) / (((k' + 1 : ℕ) : ℝ) * (N' : ℝ)))) *
              (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
                (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) := by ring
        _ = r ^ 2 * scalarCostB r *
              ((((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
              (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
                (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) := by rw [hcancel]
    -- Combine Term 1 + Term 2 using ∑_{j=1}^{k'+1} 1/(d+j) = (∑_{j=1}^{k'} 1/(d+j)) + 1/(N'+1)!
    have hIcc_split : ∑ j ∈ Finset.Icc 1 (k' + 1), ((d + j : ℕ) : ℝ)⁻¹ =
        (∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) + ((N' + 1 : ℕ) : ℝ)⁻¹ := by
      have hset : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hdn : d + (k' + 1) = N' + 1 := by omega
      rw [hdn]; ring
    have hcomb : ((k' + 1 : ℕ) : ℝ)⁻¹ +
        (((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹ =
        (((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 (k' + 1), ((d + j : ℕ) : ℝ)⁻¹ := by
      rw [hIcc_split, mul_add]
      have hlast : (((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ((N' + 1 : ℕ) : ℝ)⁻¹ =
          ((k' + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp [ne_of_gt hN1_pos, ne_of_gt hk1_pos]
      rw [hlast]; ring
    rw [hchain]
    have hsum_le := add_le_add hterm1 hterm2
    have hRHS_eq : r ^ 2 * scalarCostB r * (((k' + 1 : ℕ) : ℝ)⁻¹ *
          (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹)))) +
        r ^ 2 * scalarCostB r *
          ((((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 k', ((d + j : ℕ) : ℝ)⁻¹) *
          (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) =
        r ^ 2 * scalarCostB r *
          ((((N' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 (k' + 1), ((d + j : ℕ) : ℝ)⁻¹) *
          (-(sliceGen (N' + 1) (k' + 1) (by omega)).dirichlet
            (fun S => (h₁ S) ^ r⁻¹) (fun S => (h₁ S) ^ (1 - r⁻¹))) := by
      rw [← hcomb]; ring
    linarith

/-- Exact zero-order cost: `B_0(L_k) = 1 / 2` for every `1 ≤ k` with `k + 1 ≤ n`. -/
theorem slice_cost_zero_eq_half {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (sliceGen n k ((Nat.le_succ k).trans hkn)).powerEntropyCost 0 = ENNReal.ofReal (1 / 2) := by
  have hub : (sliceGen n k (by omega)).powerEntropyCost 0 ≤ ENNReal.ofReal (1 / 2) := by
    apply RevGenerator.powerEntropyCost_le_ofReal _ (by norm_num)
    intro u hu _
    simp only [↓reduceIte]
    -- Poincaré: Var(log u) ≤ dirichlet (log u) (log u) ≤ -dirichlet u (1/u)!
    have hpoinc := sliceGen_poincare n k (by omega) (fun S => Real.log (u S))
    have hcomp : (sliceGen n k (by omega)).dirichlet (fun S => Real.log (u S)) (fun S => Real.log (u S)) ≤
        -(sliceGen n k (by omega)).dirichlet u (fun S => (u S)⁻¹) := by
      rw [(sliceGen n k (by omega)).dirichlet_eq_edge_sum, (sliceGen n k (by omega)).dirichlet_eq_edge_sum]
      have hrew : -((1 / 2 : ℝ) * ∑ S, ∑ T, (sliceLaw n k (by omega)).prob S *
          (-(sliceGen n k (by omega)).mat S T) * (u S - u T) * ((u S)⁻¹ - (u T)⁻¹)) =
          (1 / 2 : ℝ) * ∑ S, ∑ T, (sliceLaw n k (by omega)).prob S *
            (-(sliceGen n k (by omega)).mat S T) * (-(u S - u T) * ((u S)⁻¹ - (u T)⁻¹)) := by
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T _ => by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_) (by norm_num)
      by_cases hST : S = T
      · subst hST; simp
      · have hwt : 0 ≤ (sliceLaw n k (by omega)).prob S * (-(sliceGen n k (by omega)).mat S T) :=
          mul_nonneg ((sliceLaw n k (by omega)).nonneg S)
            (neg_nonneg.mpr ((sliceGen n k (by omega)).offDiag_nonpos S T hST))
        have hpt : (Real.log (u S) - Real.log (u T)) * (Real.log (u S) - Real.log (u T)) ≤
            -(u S - u T) * ((u S)⁻¹ - (u T)⁻¹) := by
          rw [← sq]
          set z := u S / u T
          have hz : 0 < z := div_pos (hu S) (hu T)
          have hlogz : Real.log z = Real.log (u S) - Real.log (u T) :=
            Real.log_div (ne_of_gt (hu S)) (ne_of_gt (hu T))
          have hWz : costW 0 z = -(u S - u T) * ((u S)⁻¹ - (u T)⁻¹) := by
            unfold costW; rw [zero_sub, Real.rpow_neg_one]
            dsimp only [z]
            field_simp [ne_of_gt (hu S), ne_of_gt (hu T)]; ring
          rw [← hlogz, ← hWz]
          by_cases hz1 : z = 1
          · rw [hz1]; simp [costW]
          · have hJ := costJ_zero_le_half hz
            unfold costJ at hJ; simp only [hz1, Nat.cast_ofNat, ↓reduceIte] at hJ
            have hWpos : 0 < costW 0 z := costW_pos (by norm_num) hz hz1
            rw [div_le_iff₀ (by linarith)] at hJ; linarith
        have h1 : (sliceLaw n k (by omega)).prob S * -(sliceGen n k (by omega)).mat S T *
            (Real.log (u S) - Real.log (u T)) * (Real.log (u S) - Real.log (u T)) =
            ((sliceLaw n k (by omega)).prob S * -(sliceGen n k (by omega)).mat S T) *
              ((Real.log (u S) - Real.log (u T)) * (Real.log (u S) - Real.log (u T))) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hpt hwt
    linarith
  apply le_antisymm hub
  -- Lower bound: test u_x = x on {0 ∈ S} and 1 elsewhere as x → 1 (x = 1 + ε, ε ↓ 0)!
  -- Compute exact quotient at u_x: Var(log u_x) / (2 * (-dirichlet u_x u_x⁻¹)) = costJ 0 x!
  let i₀ : Fin n := ⟨0, by omega⟩
  have hquot_x : ∀ x : ℝ, 0 < x → x ≠ 1 →
      ENNReal.ofReal (costJ 0 x) ≤ (sliceGen n k (by omega)).powerEntropyCost 0 := by
    intro x hx hx1
    let u : Slice n k → ℝ := fun S => (x - 1) * coordInd n k i₀ S + 1
    have hu : ∀ S, 0 < u S := fun S => by
      by_cases hi : i₀ ∈ S.1 <;> simp [u, coordInd, hi, hx]
    -- Show u is nonconstant (since 1 ≤ k < n, there exist S₀ with 0 ∈ S₀ and S₁ with 0 ∉ S₁)!
    have hex_in : ∃ S₀ : Slice n k, i₀ ∈ S₀.1 := by
      -- Take {0, 1, ..., k-1}
      let Sset : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
      have hcard : Sset.card = k := by
        have hbij : Sset.card = (Finset.range k).card := by
          refine Finset.card_bij (fun j _ => j.val) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      exact ⟨⟨Sset, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i₀.val < k by dsimp only [i₀]; omega⟩⟩
    have hex_out : ∃ S₁ : Slice n k, i₀ ∉ S₁.1 := by
      let Sset : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ k)
      have hcard : Sset.card = k := by
        have hbij : Sset.card = (Finset.Icc 1 k).card := by
          refine Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2)
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, by rcases Finset.mem_Icc.mp hm with ⟨_, hmk⟩; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩, rfl⟩)
        rw [hbij, Nat.card_Icc]; omega
      exact ⟨⟨Sset, hcard⟩, by simp [Sset, i₀]⟩
    rcases hex_in with ⟨S₀, hS₀⟩
    rcases hex_out with ⟨S₁, hS₁⟩
    have hnc : ∃ S T, u S ≠ u T := ⟨S₀, S₁, by simp [u, coordInd, hS₀, hS₁, hx1]⟩
    -- Compute Var(log u) = ε(1 - ε)(log x)^2 and -dirichlet(u, 1/u) = ε(1 - ε) * W_0(x)!
    let ε : ℝ := (k : ℝ) / (n : ℝ)
    have hε0 : 0 < ε := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hε1 : ε < 1 := by rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : k < n)
    have hvar_u : variance (sliceLaw n k (by omega)) (fun S => Real.log (u S)) =
        ε * (1 - ε) * (Real.log x) ^ 2 := by
      have hlog : (fun S => Real.log (u S)) = fun S => Real.log x * coordInd n k i₀ S := by
        ext S; by_cases hi : i₀ ∈ S.1 <;> simp [u, coordInd, hi]
      rw [hlog]
      have hmean : (sliceLaw n k (by omega)).expect (fun S => Real.log x * coordInd n k i₀ S) =
          Real.log x * ε := by
        rw [(sliceLaw n k (by omega)).expect_smul, sliceLaw_expect_indicator n k (by omega) (by omega) i₀]
      unfold variance
      rw [hmean]
      have hsq : (fun S => (Real.log x * coordInd n k i₀ S - Real.log x * ε) ^ 2) =
          fun S => (Real.log x) ^ 2 * ((1 - 2 * ε) * coordInd n k i₀ S + ε ^ 2) := by
        ext S; by_cases hi : i₀ ∈ S.1 <;> simp [coordInd, hi] <;> ring
      rw [hsq, (sliceLaw n k (by omega)).expect_smul, (sliceLaw n k (by omega)).expect_add,
        (sliceLaw n k (by omega)).expect_smul, (sliceLaw n k (by omega)).expect_const,
        sliceLaw_expect_indicator n k (by omega) (by omega) i₀]
      dsimp only [ε]; ring
    have hdir_u : -(sliceGen n k (by omega)).dirichlet u (fun S => (u S)⁻¹) =
        ε * (1 - ε) * costW 0 x := by
      have hinv : (fun S => (u S)⁻¹) = fun S => (x⁻¹ - 1) * coordInd n k i₀ S + 1 := by
        ext S; by_cases hi : i₀ ∈ S.1 <;> simp [u, coordInd, hi]
      have hL_const : sliceGenMat n k *ᵥ (fun _ => (1 : ℝ)) = 0 := by
        ext S; rw [sliceGenMat_mulVec_double]; simp
      have hL_ind : sliceGenMat n k *ᵥ (coordInd n k i₀) = fun S => coordInd n k i₀ S - ε := by
        have h1 := sliceGen_indicator_eigen n k (by omega) (by omega) i₀
        have hdecomp : (fun S => coordInd n k i₀ S - ε) = coordInd n k i₀ - ε • (fun _ => (1 : ℝ)) := by
          ext S; simp
        rw [hdecomp, Matrix.mulVec_sub, Matrix.mulVec_smul, hL_const, smul_zero, sub_zero] at h1
        ext S; simpa using congrFun h1 S
      have hL_inv : sliceGenMat n k *ᵥ (fun S => (u S)⁻¹) =
          fun S => (x⁻¹ - 1) * (coordInd n k i₀ S - ε) := by
        rw [hinv]
        have hdec : (fun S => (x⁻¹ - 1) * coordInd n k i₀ S + 1) =
            (x⁻¹ - 1) • coordInd n k i₀ + fun _ => (1 : ℝ) := by ext S; simp
        rw [hdec, Matrix.mulVec_add, Matrix.mulVec_smul, hL_ind, hL_const, add_zero]
        ext S; simp
      unfold RevGenerator.dirichlet Law.inner
      change -(sliceLaw n k (by omega)).expect (fun S => u S * (sliceGenMat n k *ᵥ (fun T => (u T)⁻¹)) S) = _
      rw [hL_inv]
      have hfun : (fun S => u S * ((x⁻¹ - 1) * (coordInd n k i₀ S - ε))) =
          fun S => (x⁻¹ - 1) * (((x - 1) * (1 - ε) + 1) * coordInd n k i₀ S - ε) := by
        ext S
        by_cases hi : i₀ ∈ S.1
        · simp only [u, coordInd, hi, ↓reduceIte]; ring
        · simp only [u, coordInd, hi, ↓reduceIte]; ring
      rw [hfun, (sliceLaw n k (by omega)).expect_smul, (sliceLaw n k (by omega)).expect_sub,
        (sliceLaw n k (by omega)).expect_smul, (sliceLaw n k (by omega)).expect_const,
        sliceLaw_expect_indicator n k (by omega) (by omega) i₀]
      unfold costW; rw [zero_sub, Real.rpow_neg_one]
      dsimp only [ε]; ring
    have hle : (sliceGen n k (by omega)).powerEntropyQuotient 0 u ≤
        (sliceGen n k (by omega)).powerEntropyCost 0 :=
      le_sSup (s := {v : ℝ≥0∞ | ∃ w : Slice n k → ℝ, (∀ S, 0 < w S) ∧ (∃ S T, w S ≠ w T) ∧
        v = (sliceGen n k (by omega)).powerEntropyQuotient 0 w}) ⟨u, hu, hnc, rfl⟩
    have hq_eq : (sliceGen n k (by omega)).powerEntropyQuotient 0 u = ENNReal.ofReal (costJ 0 x) := by
      unfold RevGenerator.powerEntropyQuotient
      simp only [Nat.cast_ofNat, ↓reduceIte, hvar_u, hdir_u]
      have hWpos : 0 < costW 0 x := costW_pos (by norm_num) hx hx1
      have hden_pos : 0 < 2 * (ε * (1 - ε) * costW 0 x) := by positivity
      rw [← ENNReal.ofReal_div_of_pos hden_pos]
      congr 1
      unfold costJ; simp only [hx1, Nat.cast_ofNat, ↓reduceIte]
      have hεne : ε * (1 - ε) ≠ 0 := mul_ne_zero (ne_of_gt hε0) (ne_of_gt (sub_pos.mpr hε1))
      field_simp [hεne, ne_of_gt hWpos]
    exact hq_eq ▸ hle
  -- Send x → 1 using continuity of J_0 at 1 (where J_0(1) = 1 / 2)!
  by_contra hlt
  push Not at hlt
  set C0 := (sliceGen n k (by omega)).powerEntropyCost 0
  have hC0_ne : C0 ≠ ⊤ := ne_top_of_lt hlt
  have hC0_lt : C0.toReal < 1 / 2 := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hcont1 : ContinuousAt (fun x : ℝ => costJ 0 x) 1 := by
    have hnhds : Set.Iio (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∈ nhds ((0 : ℝ), (1 : ℝ)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))
        (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
    have h1 := continuousOn_costJ.continuousAt hnhds
    exact h1.comp (continuousAt_const.prodMk continuousAt_id)
  have hJ1 : costJ 0 1 = 1 / 2 := by simp [costJ]
  rcases Metric.continuousAt_iff.mp hcont1 ((1 / 2 - C0.toReal) / 2) (by linarith) with ⟨δ, hδ, hball⟩
  let x := 1 + min (δ / 2) (1 / 2)
  have hx_pos : 0 < x := by dsimp only [x]; linarith [lt_min (show 0 < δ / 2 by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hx_ne1 : x ≠ 1 := by dsimp only [x]; linarith [lt_min (show 0 < δ / 2 by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hdist : dist x 1 < δ := by
    rw [Real.dist_eq]; dsimp only [x]; rw [add_sub_cancel_left, abs_of_pos (lt_min (by linarith) (by norm_num))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hclose := hball hdist
  rw [Real.dist_eq, hJ1] at hclose
  have hJx_gt : C0.toReal < costJ 0 x := by linarith [(abs_lt.mp hclose).1]
  have hle := ENNReal.toReal_mono hC0_ne (hquot_x x hx_pos hx_ne1)
  rw [ENNReal.toReal_ofReal (le_of_lt (costJ_pos (by norm_num) hx_pos))] at hle
  linarith

/-- Proposition 8 (`prop:upper`, `eq:harmonic`):
for every `1 ≤ k ≤ n / 2` and `r < 1`,
`B_r(L_k) ≤ B(r) * (n / k) * ∑_{j=1}^k 1/(n - k + j) ≤ B(r) / (1 - k / n)`. -/
theorem slice_cost_harmonic_upper {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) {r : ℝ} (hr : r < 1) :
    let harm : ℝ := ((n : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (((n - k : ℕ) + j : ℕ) : ℝ)⁻¹
    (sliceGen n k (rankLE h2k)).powerEntropyCost r ≤ ENNReal.ofReal (scalarCostB r * harm) ∧
      scalarCostB r * harm ≤ scalarCostB r / (1 - (k : ℝ) / (n : ℝ)) := by
  dsimp only
  obtain ⟨d, rfl⟩ : ∃ d, n = d + k := ⟨n - k, by omega⟩
  set harm : ℝ := (((d + k : ℕ) : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (((d + k - k : ℕ) + j : ℕ) : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < ((d + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < ((d + k - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < scalarCostB r := scalarCostB_pos hr
  have hharm_ge1 : 1 ≤ harm := by
    have hterm : ∀ j ∈ Finset.Icc 1 k, (((d + k : ℕ) : ℝ))⁻¹ ≤ (((d + k - k : ℕ) + j : ℕ) : ℝ)⁻¹ := by
      intro j hj
      have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hle : ((d + k - k : ℕ) + j : ℕ) ≤ d + k := by omega
      exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hle)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (le_of_lt hn_pos) (le_of_lt hk_pos))
    have h1 : (((d + k : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) * ((d + k : ℕ) : ℝ)⁻¹) = 1 := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]
    dsimp only [harm]; linarith
  have hharm_le : harm ≤ (1 - (k : ℝ) / ((d + k : ℕ) : ℝ))⁻¹ := by
    have hterm : ∀ j ∈ Finset.Icc 1 k, (((d + k - k : ℕ) + j : ℕ) : ℝ)⁻¹ ≤ ((d + k - k : ℕ) : ℝ)⁻¹ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact inv_anti₀ hnk_pos (by exact_mod_cast (by omega : d + k - k ≤ d + k - k + j))
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (le_of_lt hn_pos) (le_of_lt hk_pos))
    have h1 : (((d + k : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) * ((d + k - k : ℕ) : ℝ)⁻¹) =
        (1 - (k : ℝ) / ((d + k : ℕ) : ℝ))⁻¹ := by
      rw [Nat.cast_sub (by omega : k ≤ d + k)]
      have hsub_ne : ((d + k : ℕ) : ℝ) - (k : ℝ) ≠ 0 := by
        have : (k : ℝ) < ((d + k : ℕ) : ℝ) := by exact_mod_cast (by omega : k < d + k)
        linarith
      field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos, hsub_ne]
    dsimp only [harm]; linarith
  refine ⟨?_, ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0
      rw [slice_cost_zero_eq_half hk1 (by omega), scalarCostB_zero]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · apply RevGenerator.powerEntropyCost_le_ofReal _ (mul_nonneg (le_of_lt hB_pos) (by linarith))
      intro u hu _
      simp only [hr0, ↓reduceIte]
      have hd1 : 1 ≤ d := by omega
      have h1 := slice_entropy_harmonic_ind d hd1 hr hr0 k hk1 (fun S => (u S) ^ r)
        (fun S => Real.rpow_pos_of_pos (hu S) r)
      have hu1 : (fun S => ((u S) ^ r) ^ r⁻¹) = u := by
        ext S; rw [← Real.rpow_mul (le_of_lt (hu S)), mul_inv_cancel₀ hr0, Real.rpow_one]
      have hu2 : (fun S => ((u S) ^ r) ^ (1 - r⁻¹)) = fun S => (u S) ^ (r - 1) := by
        ext S; rw [← Real.rpow_mul (le_of_lt (hu S))]; congr 1; field_simp [hr0]
      rw [hu1, hu2] at h1
      have hsub : d + k - k = d := by omega
      dsimp only [harm]; rw [hsub]
      linarith
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hharm_le (le_of_lt hB_pos)

end PropositionEight

section MatchingLowerBoundAndTheoremTwo

/-- Quadratic sandwich bounds on `ψ(v) = v log v - v + 1` on any compact `[m₀, M₀] ⊂ (0, ∞)` containing `1`. -/
private lemma psiEntropy_quadratic_bounds {m₀ M₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ ≤ 1) (h1M : 1 ≤ M₀)
    {w : ℝ} (hw : w ∈ Set.Icc m₀ M₀) :
    (2 * M₀)⁻¹ * (w - 1) ^ 2 ≤ psiEntropy w ∧ psiEntropy w ≤ (2 * m₀)⁻¹ * (w - 1) ^ 2 := by
  have hM0 : 0 < M₀ := by linarith
  -- Lower bound: g₁(w) = ψ(w) - (2 M₀)⁻¹ (w - 1)^2 has g₁(1) = g₁'(1) = 0, g₁''(w) = w⁻¹ - M₀⁻¹ ≥ 0!
  have hlb : (2 * M₀)⁻¹ * (w - 1) ^ 2 ≤ psiEntropy w := by
    let g : ℝ → ℝ := fun z => psiEntropy z - (2 * M₀)⁻¹ * (z - 1) ^ 2
    have hg1 : g 1 = 0 := by simp [g, psiEntropy]
    have hg_d : ∀ z ∈ Set.Icc m₀ M₀, HasDerivAt g (Real.log z - M₀⁻¹ * (z - 1)) z := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hm0 hz.1
      have h1 : HasDerivAt psiEntropy (Real.log z) z := by
        unfold psiEntropy
        have hd := (((hasDerivAt_id z).fun_mul (Real.hasDerivAt_log (ne_of_gt hz_pos))).fun_sub
          (hasDerivAt_id z)).add_const 1
        have hsimp : 1 * Real.log z + z * z⁻¹ - 1 = Real.log z := by
          rw [mul_inv_cancel₀ (ne_of_gt hz_pos)]; ring
        simpa only [id_eq, hsimp] using hd
      have h2 : HasDerivAt (fun t : ℝ => (2 * M₀)⁻¹ * (t - 1) ^ 2) (M₀⁻¹ * (z - 1)) z := by
        have hd := (((hasDerivAt_id z).sub_const 1).fun_pow 2).const_mul (2 * M₀)⁻¹
        have hsimp : (2 * M₀)⁻¹ * (2 * (z - 1) ^ (2 - 1) * 1) = M₀⁻¹ * (z - 1) := by
          field_simp [ne_of_gt hM0]; ring
        simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
      exact h1.fun_sub h2
    have hg'_d : ∀ z ∈ Set.Icc m₀ M₀, HasDerivAt (fun t => Real.log t - M₀⁻¹ * (t - 1)) (z⁻¹ - M₀⁻¹) z := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hm0 hz.1
      have h1 := Real.hasDerivAt_log (ne_of_gt hz_pos)
      have h2 : HasDerivAt (fun t : ℝ => M₀⁻¹ * (t - 1)) M₀⁻¹ z := by
        simpa using ((hasDerivAt_id z).sub_const 1).const_mul M₀⁻¹
      exact h1.fun_sub h2
    have hg'_mono : MonotoneOn (fun t => Real.log t - M₀⁻¹ * (t - 1)) (Set.Icc m₀ M₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc m₀ M₀)
      · intro z hz; exact (hg'_d z hz).continuousAt.continuousWithinAt
      · intro z hz; rw [interior_Icc] at hz
        exact (hg'_d z ⟨le_of_lt hz.1, le_of_lt hz.2⟩).differentiableAt.differentiableWithinAt
      · intro z hz; rw [interior_Icc] at hz
        rw [(hg'_d z ⟨le_of_lt hz.1, le_of_lt hz.2⟩).deriv]
        have hinv : M₀⁻¹ ≤ z⁻¹ := inv_anti₀ (lt_trans hm0 hz.1) (le_of_lt hz.2)
        linarith
    have hnn : 0 ≤ g w := by
      rcases le_total 1 w with h1w | hw1
      · have hmono_r : MonotoneOn g (Set.Icc 1 M₀) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 1 M₀)
          · intro z hz; exact (hg_d z ⟨le_trans hm1 hz.1, hz.2⟩).continuousAt.continuousWithinAt
          · intro z hz; rw [interior_Icc] at hz
            exact (hg_d z ⟨le_trans hm1 (le_of_lt hz.1), le_of_lt hz.2⟩).differentiableAt.differentiableWithinAt
          · intro z hz; rw [interior_Icc] at hz
            rw [(hg_d z ⟨le_trans hm1 (le_of_lt hz.1), le_of_lt hz.2⟩).deriv]
            have := hg'_mono ⟨hm1, h1M⟩ ⟨le_trans hm1 (le_of_lt hz.1), le_of_lt hz.2⟩ (le_of_lt hz.1)
            simpa using this
        have := hmono_r ⟨le_refl 1, h1M⟩ ⟨h1w, hw.2⟩ h1w
        linarith [hg1]
      · have hanti_l : AntitoneOn g (Set.Icc m₀ 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc m₀ 1)
          · intro z hz; exact (hg_d z ⟨hz.1, le_trans hz.2 h1M⟩).continuousAt.continuousWithinAt
          · intro z hz; rw [interior_Icc] at hz
            exact (hg_d z ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) h1M⟩).differentiableAt.differentiableWithinAt
          · intro z hz; rw [interior_Icc] at hz
            rw [(hg_d z ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) h1M⟩).deriv]
            have := hg'_mono ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) h1M⟩ ⟨hm1, h1M⟩ (le_of_lt hz.2)
            simpa using this
        have := hanti_l ⟨hw.1, hw1⟩ ⟨hm1, le_refl 1⟩ hw1
        linarith [hg1]
    dsimp only [g] at hnn; linarith
  -- Upper bound: g₂(w) = (2 m₀)⁻¹ (w - 1)^2 - ψ(w) has g₂(1) = g₂'(1) = 0, g₂''(w) = m₀⁻¹ - w⁻¹ ≥ 0!
  have hub : psiEntropy w ≤ (2 * m₀)⁻¹ * (w - 1) ^ 2 := by
    let g : ℝ → ℝ := fun z => (2 * m₀)⁻¹ * (z - 1) ^ 2 - psiEntropy z
    have hg1 : g 1 = 0 := by simp [g, psiEntropy]
    have hg_d : ∀ z ∈ Set.Icc m₀ M₀, HasDerivAt g (m₀⁻¹ * (z - 1) - Real.log z) z := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hm0 hz.1
      have h1 : HasDerivAt psiEntropy (Real.log z) z := by
        unfold psiEntropy
        have hd := (((hasDerivAt_id z).fun_mul (Real.hasDerivAt_log (ne_of_gt hz_pos))).fun_sub
          (hasDerivAt_id z)).add_const 1
        have hsimp : 1 * Real.log z + z * z⁻¹ - 1 = Real.log z := by
          rw [mul_inv_cancel₀ (ne_of_gt hz_pos)]; ring
        simpa only [id_eq, hsimp] using hd
      have h2 : HasDerivAt (fun t : ℝ => (2 * m₀)⁻¹ * (t - 1) ^ 2) (m₀⁻¹ * (z - 1)) z := by
        have hd := (((hasDerivAt_id z).sub_const 1).fun_pow 2).const_mul (2 * m₀)⁻¹
        have hsimp : (2 * m₀)⁻¹ * (2 * (z - 1) ^ (2 - 1) * 1) = m₀⁻¹ * (z - 1) := by
          field_simp [ne_of_gt hm0]; ring
        simpa only [id_eq, Nat.cast_ofNat, hsimp] using hd
      exact h2.fun_sub h1
    have hg'_d : ∀ z ∈ Set.Icc m₀ M₀, HasDerivAt (fun t => m₀⁻¹ * (t - 1) - Real.log t) (m₀⁻¹ - z⁻¹) z := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hm0 hz.1
      have h1 := Real.hasDerivAt_log (ne_of_gt hz_pos)
      have h2 : HasDerivAt (fun t : ℝ => m₀⁻¹ * (t - 1)) m₀⁻¹ z := by
        simpa using ((hasDerivAt_id z).sub_const 1).const_mul m₀⁻¹
      exact h2.fun_sub h1
    have hg'_mono : MonotoneOn (fun t => m₀⁻¹ * (t - 1) - Real.log t) (Set.Icc m₀ M₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc m₀ M₀)
      · intro z hz; exact (hg'_d z hz).continuousAt.continuousWithinAt
      · intro z hz; rw [interior_Icc] at hz
        exact (hg'_d z ⟨le_of_lt hz.1, le_of_lt hz.2⟩).differentiableAt.differentiableWithinAt
      · intro z hz; rw [interior_Icc] at hz
        rw [(hg'_d z ⟨le_of_lt hz.1, le_of_lt hz.2⟩).deriv]
        have hinv : z⁻¹ ≤ m₀⁻¹ := inv_anti₀ hm0 (le_of_lt hz.1)
        linarith
    have hnn : 0 ≤ g w := by
      rcases le_total 1 w with h1w | hw1
      · have hmono_r : MonotoneOn g (Set.Icc 1 M₀) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 1 M₀)
          · intro z hz; exact (hg_d z ⟨le_trans hm1 hz.1, hz.2⟩).continuousAt.continuousWithinAt
          · intro z hz; rw [interior_Icc] at hz
            exact (hg_d z ⟨le_trans hm1 (le_of_lt hz.1), le_of_lt hz.2⟩).differentiableAt.differentiableWithinAt
          · intro z hz; rw [interior_Icc] at hz
            rw [(hg_d z ⟨le_trans hm1 (le_of_lt hz.1), le_of_lt hz.2⟩).deriv]
            have := hg'_mono ⟨hm1, h1M⟩ ⟨le_trans hm1 (le_of_lt hz.1), le_of_lt hz.2⟩ (le_of_lt hz.1)
            simpa using this
        have := hmono_r ⟨le_refl 1, h1M⟩ ⟨h1w, hw.2⟩ h1w
        linarith [hg1]
      · have hanti_l : AntitoneOn g (Set.Icc m₀ 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc m₀ 1)
          · intro z hz; exact (hg_d z ⟨hz.1, le_trans hz.2 h1M⟩).continuousAt.continuousWithinAt
          · intro z hz; rw [interior_Icc] at hz
            exact (hg_d z ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) h1M⟩).differentiableAt.differentiableWithinAt
          · intro z hz; rw [interior_Icc] at hz
            rw [(hg_d z ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) h1M⟩).deriv]
            have := hg'_mono ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) h1M⟩ ⟨hm1, h1M⟩ (le_of_lt hz.2)
            simpa using this
        have := hanti_l ⟨hw.1, hw1⟩ ⟨hm1, le_refl 1⟩ hw1
        linarith [hg1]
    dsimp only [g] at hnn; linarith
  exact ⟨hlb, hub⟩

/-- Exact formula `(eq:lower)` for the power-entropy quotient of `u = x · 1_{0 ∈ S} + 1_{0 ∉ S}`
at `r < 1, r ≠ 0`, `x > 0, x ≠ 1`, `1 ≤ k`, `2 * k ≤ n`. -/
theorem slice_cost_indicator_lower {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    {r x : ℝ} (hr : r < 1) (hr0 : r ≠ 0) (hx : 0 < x) (hx1 : x ≠ 1) :
    let ε : ℝ := (k : ℝ) / (n : ℝ)
    ENNReal.ofReal ((costJ r x / (1 - ε)) * (1 - psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r)))) ≤
      (sliceGen n k (rankLE h2k)).powerEntropyCost r := by
  intro ε
  let i₀ : Fin n := ⟨0, by omega⟩
  have hε0 : 0 < ε := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hε1 : ε < 1 := by rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : k < n)
  let u : Slice n k → ℝ := fun S => (x - 1) * coordInd n k i₀ S + 1
  have hu : ∀ S, 0 < u S := fun S => by by_cases hi : i₀ ∈ S.1 <;> simp [u, coordInd, hi, hx]
  have hex_in : ∃ S₀ : Slice n k, i₀ ∈ S₀.1 := by
    let Sset : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
    have hcard : Sset.card = k := by
      have hbij : Sset.card = (Finset.range k).card :=
        Finset.card_bij (fun j _ => j.val) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    exact ⟨⟨Sset, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i₀.val < k by dsimp only [i₀]; omega⟩⟩
  have hex_out : ∃ S₁ : Slice n k, i₀ ∉ S₁.1 := by
    let Sset : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ k)
    have hcard : Sset.card = k := by
      have hbij : Sset.card = (Finset.Icc 1 k).card :=
        Finset.card_bij (fun j _ => j.val) (fun j hj => Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by rcases Finset.mem_Icc.mp hm with ⟨_, hmk⟩; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩, rfl⟩)
      rw [hbij, Nat.card_Icc]; omega
    exact ⟨⟨Sset, hcard⟩, by simp [Sset, i₀]⟩
  rcases hex_in with ⟨S₀, hS₀⟩
  rcases hex_out with ⟨S₁, hS₁⟩
  have hnc : ∃ S T, u S ≠ u T := ⟨S₀, S₁, by simp [u, coordInd, hS₀, hS₁, hx1]⟩
  -- Compute Ent(u^r) = ε * ψ(x^r) - ψ(1 + ε(x^r - 1))!
  set v := x ^ r
  set mv := 1 + ε * (v - 1)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hx r
  have hv_ne1 : v ≠ 1 := by
    intro h1
    have := congrArg (fun z : ℝ => z ^ r⁻¹) h1
    exact hx1 (by simpa [v, ← Real.rpow_mul (le_of_lt hx), mul_inv_cancel₀ hr0, Real.rpow_one] using this)
  have hpsi_v_pos : 0 < psiEntropy v := psiEntropy_pos hv_pos hv_ne1
  have hent_u : entropy (sliceLaw n k (by omega)) (fun S => (u S) ^ r) =
      ε * psiEntropy v - psiEntropy mv := by
    have hur : (fun S => (u S) ^ r) = fun S => (v - 1) * coordInd n k i₀ S + 1 := by
      ext S; by_cases hi : i₀ ∈ S.1 <;> simp [u, coordInd, hi, v]
    have hlog : (fun S => (u S) ^ r * Real.log ((u S) ^ r)) =
        fun S => (v * Real.log v) * coordInd n k i₀ S := by
      ext S; by_cases hi : i₀ ∈ S.1 <;> simp [u, coordInd, hi, v]
    have hmean : (sliceLaw n k (by omega)).expect (fun S => (u S) ^ r) = mv := by
      rw [hur, (sliceLaw n k (by omega)).expect_add, (sliceLaw n k (by omega)).expect_smul,
        (sliceLaw n k (by omega)).expect_const, sliceLaw_expect_indicator n k (by omega) (by omega) i₀]
      dsimp only [mv, ε]; ring
    unfold entropy
    rw [hmean, hlog, (sliceLaw n k (by omega)).expect_smul,
      sliceLaw_expect_indicator n k (by omega) (by omega) i₀]
    unfold psiEntropy; dsimp only [mv, ε]; ring
  -- Compute -dirichlet(u, u^{r-1}) = ε * (1 - ε) * W_r(x)!
  have hdir_u : -(sliceGen n k (by omega)).dirichlet u (fun S => (u S) ^ (r - 1)) =
      ε * (1 - ε) * costW r x := by
    have hpow : (fun S => (u S) ^ (r - 1)) = fun S => (x ^ (r - 1) - 1) * coordInd n k i₀ S + 1 := by
      ext S; by_cases hi : i₀ ∈ S.1 <;> simp [u, coordInd, hi]
    have hL_const : sliceGenMat n k *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext S; rw [sliceGenMat_mulVec_double]; simp
    have hL_ind : sliceGenMat n k *ᵥ (coordInd n k i₀) = fun S => coordInd n k i₀ S - ε := by
      have h1 := sliceGen_indicator_eigen n k (by omega) (by omega) i₀
      have hdec : (fun S => coordInd n k i₀ S - ε) = coordInd n k i₀ - ε • (fun _ => (1 : ℝ)) := by
        ext S; simp
      rw [hdec, Matrix.mulVec_sub, Matrix.mulVec_smul, hL_const, smul_zero, sub_zero] at h1
      ext S; simpa using congrFun h1 S
    have hL_pow : sliceGenMat n k *ᵥ (fun S => (u S) ^ (r - 1)) =
        fun S => (x ^ (r - 1) - 1) * (coordInd n k i₀ S - ε) := by
      rw [hpow]
      have hdec : (fun S => (x ^ (r - 1) - 1) * coordInd n k i₀ S + 1) =
          (x ^ (r - 1) - 1) • coordInd n k i₀ + fun _ => (1 : ℝ) := by ext S; simp
      rw [hdec, Matrix.mulVec_add, Matrix.mulVec_smul, hL_ind, hL_const, add_zero]
      ext S; simp
    unfold RevGenerator.dirichlet Law.inner
    change -(sliceLaw n k (by omega)).expect (fun S => u S * (sliceGenMat n k *ᵥ (fun T => (u T) ^ (r - 1))) S) = _
    rw [hL_pow]
    have hfun : (fun S => u S * ((x ^ (r - 1) - 1) * (coordInd n k i₀ S - ε))) =
        fun S => (x ^ (r - 1) - 1) * (((x - 1) * (1 - ε) + 1) * coordInd n k i₀ S - ε) := by
      ext S
      by_cases hi : i₀ ∈ S.1
      · simp only [u, coordInd, hi, ↓reduceIte]; ring
      · simp only [u, coordInd, hi, ↓reduceIte]; ring
    rw [hfun, (sliceLaw n k (by omega)).expect_smul, (sliceLaw n k (by omega)).expect_sub,
      (sliceLaw n k (by omega)).expect_smul, (sliceLaw n k (by omega)).expect_const,
      sliceLaw_expect_indicator n k (by omega) (by omega) i₀]
    unfold costW; dsimp only [ε]; ring
  have hle : (sliceGen n k (by omega)).powerEntropyQuotient r u ≤
      (sliceGen n k (by omega)).powerEntropyCost r :=
    le_sSup (s := {v : ℝ≥0∞ | ∃ w : Slice n k → ℝ, (∀ S, 0 < w S) ∧ (∃ S T, w S ≠ w T) ∧
      v = (sliceGen n k (by omega)).powerEntropyQuotient r w}) ⟨u, hu, hnc, rfl⟩
  have hq_eq : (sliceGen n k (by omega)).powerEntropyQuotient r u =
      ENNReal.ofReal ((costJ r x / (1 - ε)) * (1 - psiEntropy mv / (ε * psiEntropy v))) := by
    unfold RevGenerator.powerEntropyQuotient
    simp only [hr0, ↓reduceIte, hent_u, hdir_u]
    have hWpos : 0 < costW r x := costW_pos hr hx hx1
    have hden_pos : 0 < r ^ 2 * (ε * (1 - ε) * costW r x) := by positivity
    rw [← ENNReal.ofReal_div_of_pos hden_pos]
    congr 1
    unfold costJ; simp only [hx1, hr0, ↓reduceIte]
    have h1ε_ne : 1 - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε1)
    field_simp [ne_of_gt hε0, h1ε_ne, hr0, ne_of_gt hWpos, ne_of_gt hpsi_v_pos]; ring
  exact hq_eq ▸ hle

/-- Theorem 2 (`thm:cost`, `eq:uniform`):
for fixed finite `q < p < 1`, uniformly in `r ∈ [q, p]` and `1 ≤ k ≤ n / 2`,
`B_r(L_k)` is finite and `|B_r(L_k) - B(r)| ≤ C * (k / n)`. -/
theorem slice_cost_uniform_asymptotic {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    ∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      ∀ r ∈ Set.Icc q p,
        (sliceGen n k (rankLE h2k)).powerEntropyCost r ≠ ⊤ ∧
        |((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal - scalarCostB r| ≤
          C * ((k : ℝ) / (n : ℝ)) := by
  have ⟨hB_cont, a, b, ha_pos, ha1, hb1, hmax_box⟩ := scalarCostB_continuousOn (le_of_lt hqp) hp1
  rcases isCompact_Icc.exists_isMaxOn ⟨q, ⟨le_refl q, le_of_lt hqp⟩⟩ hB_cont with ⟨r_max, hr_max, hB_le_max⟩
  set Bmax := scalarCostB r_max
  have hBmax_pos : 0 < Bmax := scalarCostB_pos (lt_of_le_of_lt hr_max.2 hp1)
  -- Common compact [m₀, M₀] containing 1 and all v = x^r for x ∈ [a, b], r ∈ [q, p]!
  let L₀ : ℝ := max |Real.log a| |Real.log b|
  let R₀ : ℝ := max |q| |p|
  let m₀ : ℝ := Real.exp (-(R₀ * L₀))
  let M₀ : ℝ := Real.exp (R₀ * L₀)
  have hRL_nn : 0 ≤ R₀ * L₀ := mul_nonneg (le_trans (abs_nonneg q) (le_max_left _ _))
    (le_trans (abs_nonneg _) (le_max_left _ _))
  have hm0_pos : 0 < m₀ := Real.exp_pos _
  have hm0_le1 : m₀ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1_le_M0 : 1 ≤ M₀ := Real.one_le_exp hRL_nn
  let C : ℝ := max (2 * Bmax) (2 * (M₀ / m₀) * Bmax)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n k hk1 h2k r hr => ?_⟩
  let ε : ℝ := (k : ℝ) / (n : ℝ)
  have hε_pos : 0 < ε := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp only [ε]; rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hp1
  have hBr_pos : 0 < scalarCostB r := scalarCostB_pos hr1
  have hBr_le : scalarCostB r ≤ Bmax := hB_le_max hr
  -- Upper bound from Proposition 8 (eq:harmonic)!
  have ⟨hprop1, hprop2⟩ := slice_cost_harmonic_upper hk1 h2k hr1
  have hub_enn : (sliceGen n k (by omega)).powerEntropyCost r ≤ ENNReal.ofReal (scalarCostB r / (1 - ε)) :=
    le_trans hprop1 (ENNReal.ofReal_le_ofReal hprop2)
  have hne_top : (sliceGen n k (by omega)).powerEntropyCost r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub_enn
  have hub_real : ((sliceGen n k (by omega)).powerEntropyCost r).toReal ≤ scalarCostB r / (1 - ε) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub_enn
    rwa [ENNReal.toReal_ofReal (div_nonneg (le_of_lt hBr_pos) (by linarith))] at h1
  have hub_err : ((sliceGen n k (by omega)).powerEntropyCost r).toReal - scalarCostB r ≤ C * ε := by
    have hdiff : scalarCostB r / (1 - ε) - scalarCostB r = scalarCostB r * ε / (1 - ε) := by
      field_simp [show 1 - ε ≠ 0 by linarith]; ring
    have hfrac : scalarCostB r * ε / (1 - ε) ≤ 2 * Bmax * ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]
      calc scalarCostB r * ε ≤ Bmax * ε := mul_le_mul_of_nonneg_right hBr_le (le_of_lt hε_pos)
        _ = 2 * Bmax * ε * (1 / 2) := by ring
        _ ≤ 2 * Bmax * ε * (1 - ε) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hC1 : 2 * Bmax ≤ C := le_max_left _ _
    nlinarith
  -- Lower bound:
  have hlb_err : scalarCostB r - ((sliceGen n k (by omega)).powerEntropyCost r).toReal ≤ C * ε := by
    by_cases hr0 : r = 0
    · subst hr0
      rw [slice_cost_zero_eq_half hk1 (by omega), ENNReal.toReal_ofReal (by norm_num), scalarCostB_zero]
      simp only [sub_self]; exact mul_nonneg (le_of_lt hC_pos) (le_of_lt hε_pos)
    · rcases (hmax_box r hr).1 with ⟨x, hx_icc, hx_max⟩
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx_icc.1
      have hx_ne1 : x ≠ 1 := by
        intro h1; subst h1
        have hgt := scalarCostB_gt_local hr1 hr0
        have hJ1 : costJ r 1 = (2 * (1 - r))⁻¹ := by simp [costJ]
        linarith
      have hlow_enn := slice_cost_indicator_lower hk1 h2k hr1 hr0 hx_pos hx_ne1
      rw [hx_max] at hlow_enn
      have hlow_real : (scalarCostB r / (1 - ε)) *
          (1 - psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r))) ≤
          ((sliceGen n k (by omega)).powerEntropyCost r).toReal := by
        have hmono := ENNReal.toReal_mono hne_top hlow_enn
        by_cases hnn : 0 ≤ (scalarCostB r / (1 - ε)) *
            (1 - psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r)))
        · rwa [ENNReal.toReal_ofReal hnn] at hmono
        · push Not at hnn; linarith [ENNReal.toReal_nonneg (a := (sliceGen n k (by omega)).powerEntropyCost r)]
      -- Show x^r ∈ [m₀, M₀] and 1 + ε(x^r - 1) ∈ [m₀, M₀]!
      have hxr_mem : x ^ r ∈ Set.Icc m₀ M₀ := by
        have hlogx_abs : |Real.log x| ≤ L₀ := by
          rw [abs_le]
          have h1 : Real.log a ≤ Real.log x := Real.log_le_log ha_pos hx_icc.1
          have h2 : Real.log x ≤ Real.log b := Real.log_le_log hx_pos hx_icc.2
          constructor
          · linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|]
          · linarith [le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|]
        have hr_abs : |r| ≤ R₀ := by
          rw [abs_le]; constructor
          · linarith [neg_abs_le q, le_max_left |q| |p|, hr.1]
          · linarith [le_abs_self p, le_max_right |q| |p|, hr.2]
        have hprod_abs : |r * Real.log x| ≤ R₀ * L₀ := by
          rw [abs_mul]; exact mul_le_mul hr_abs hlogx_abs (abs_nonneg _) (le_trans (abs_nonneg q) (le_max_left _ _))
        rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) r]
        exact ⟨Real.exp_le_exp.mpr (abs_le.mp hprod_abs).1, Real.exp_le_exp.mpr (abs_le.mp hprod_abs).2⟩
      have hmv_mem : 1 + ε * (x ^ r - 1) ∈ Set.Icc m₀ M₀ := by
        have heq : 1 + ε * (x ^ r - 1) = (1 - ε) * 1 + ε * x ^ r := by ring
        rw [heq]; constructor <;> nlinarith [hxr_mem.1, hxr_mem.2, hm0_le1, h1_le_M0]
      have hpsi_v := (psiEntropy_quadratic_bounds hm0_pos hm0_le1 h1_le_M0 hxr_mem).1
      have hpsi_mv := (psiEntropy_quadratic_bounds hm0_pos hm0_le1 h1_le_M0 hmv_mem).2
      have hxr_ne1 : x ^ r ≠ 1 := by
        intro h1
        have := congrArg (fun z : ℝ => z ^ r⁻¹) h1
        exact hx_ne1 (by simpa [← Real.rpow_mul (le_of_lt hx_pos), mul_inv_cancel₀ hr0, Real.rpow_one] using this)
      have hfrac_ub : psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r)) ≤ (M₀ / m₀) * ε := by
        have hpsi_v_pos : 0 < psiEntropy (x ^ r) := psiEntropy_pos (Real.rpow_pos_of_pos hx_pos r) hxr_ne1
        rw [div_le_iff₀ (mul_pos hε_pos hpsi_v_pos)]
        have hsq : (1 + ε * (x ^ r - 1) - 1) ^ 2 = ε ^ 2 * (x ^ r - 1) ^ 2 := by ring
        rw [hsq] at hpsi_mv
        calc psiEntropy (1 + ε * (x ^ r - 1))
            ≤ (2 * m₀)⁻¹ * (ε ^ 2 * (x ^ r - 1) ^ 2) := hpsi_mv
          _ = (M₀ / m₀) * ε * (ε * ((2 * M₀)⁻¹ * (x ^ r - 1) ^ 2)) := by
              field_simp [ne_of_gt hm0_pos, ne_of_gt (show 0 < M₀ by linarith)]
          _ ≤ (M₀ / m₀) * ε * (ε * psiEntropy (x ^ r)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpsi_v (le_of_lt hε_pos))
                (by positivity)
      have hB_ge : scalarCostB r - (2 * (M₀ / m₀) * Bmax) * ε ≤
          (scalarCostB r / (1 - ε)) * (1 - psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r))) := by
        have h1 : 1 - (M₀ / m₀) * ε ≤ 1 - psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r)) := by linarith
        have h2 : scalarCostB r / (1 - ε) * (1 - (M₀ / m₀) * ε) ≤
            scalarCostB r / (1 - ε) * (1 - psiEntropy (1 + ε * (x ^ r - 1)) / (ε * psiEntropy (x ^ r))) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hBr_pos) (by linarith))
        have h3 : scalarCostB r - (2 * (M₀ / m₀) * Bmax) * ε ≤ scalarCostB r / (1 - ε) * (1 - (M₀ / m₀) * ε) := by
          have h1ε_pos : 0 < 1 - ε := by linarith
          have hrew : scalarCostB r / (1 - ε) * (1 - (M₀ / m₀) * ε) =
              scalarCostB r + scalarCostB r * ε * (1 - (M₀ / m₀)) / (1 - ε) := by
            field_simp [ne_of_gt h1ε_pos]; ring
          -- Even simpler: (scalarCostB r / (1 - ε)) * (1 - (M₀ / m₀) * ε) =
          --   scalarCostB r / (1 - ε) - (scalarCostB r / (1 - ε)) * (M₀ / m₀) * ε ≥
          --   scalarCostB r - (2 * Bmax) * (M₀ / m₀) * ε!
          have hge_B : scalarCostB r ≤ scalarCostB r / (1 - ε) := by
            rw [le_div_iff₀ h1ε_pos]; nlinarith
          have hle_2B : scalarCostB r / (1 - ε) ≤ 2 * Bmax := by
            rw [div_le_iff₀ h1ε_pos]; nlinarith
          have hsub_le : (scalarCostB r / (1 - ε)) * ((M₀ / m₀) * ε) ≤ (2 * Bmax) * ((M₀ / m₀) * ε) :=
            mul_le_mul_of_nonneg_right hle_2B (by positivity)
          linarith [show scalarCostB r / (1 - ε) * (1 - (M₀ / m₀) * ε) =
            scalarCostB r / (1 - ε) - (scalarCostB r / (1 - ε)) * ((M₀ / m₀) * ε) by ring]
        exact le_trans h3 h2
      have hC2 : 2 * (M₀ / m₀) * Bmax ≤ C := le_max_right _ _
      nlinarith
  exact ⟨hne_top, abs_le.mpr ⟨by linarith, hub_err⟩⟩

/-- Integrability of `r ↦ (B_r(L_k)).toReal` on `[q, p] ⊂ (-∞, 1)` for `1 ≤ k ≤ n / 2`. -/
theorem slice_cost_intervalIntegrable {p q : ℝ} (hqp : q < p) (hp1 : p < 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    IntervalIntegrable (fun r => ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal)
      MeasureTheory.volume q p := by
  -- Measurable on [q, p] (via measurable_powerEntropyCost_Iio) and uniformly bounded!
  have hmeas_enn : Measurable (fun r : ℝ => (if r < 1 then (sliceGen n k (by omega)).powerEntropyCost r else 0).toReal) :=
    ENNReal.measurable_toReal.comp (measurable_powerEntropyCost_Iio (sliceGen n k (by omega)))
  have ⟨hB_cont, _, _, _, _, _, _⟩ := scalarCostB_continuousOn (le_of_lt hqp) hp1
  rcases isCompact_Icc.exists_isMaxOn ⟨q, ⟨le_refl q, le_of_lt hqp⟩⟩ hB_cont with ⟨r_max, hr_max, hB_le_max⟩
  set Bmax := scalarCostB r_max
  have hBmax_pos : 0 < Bmax := scalarCostB_pos (lt_of_le_of_lt hr_max.2 hp1)
  have hbound : ∀ r ∈ Set.uIoc q p,
      ‖(if r < 1 then (sliceGen n k (by omega)).powerEntropyCost r else 0).toReal‖ ≤ 2 * Bmax := by
    intro r hr
    rw [Set.uIoc_of_le (le_of_lt hqp)] at hr
    have hr_icc : r ∈ Set.Icc q p := ⟨le_of_lt hr.1, hr.2⟩
    have hr1 : r < 1 := lt_of_le_of_lt hr.2 hp1
    simp only [hr1, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have ⟨h1, h2⟩ := slice_cost_harmonic_upper hk1 h2k hr1
    have hub : (sliceGen n k (by omega)).powerEntropyCost r ≤
        ENNReal.ofReal (scalarCostB r / (1 - (k : ℝ) / (n : ℝ))) :=
      le_trans h1 (ENNReal.ofReal_le_ofReal h2)
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
    have hε : (k : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
      linarith
    have hden_pos : 0 < 1 - (k : ℝ) / (n : ℝ) := by linarith
    rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt (scalarCostB_pos hr1)) (le_of_lt hden_pos))] at hmono
    have hle : scalarCostB r / (1 - (k : ℝ) / (n : ℝ)) ≤ 2 * Bmax := by
      rw [div_le_iff₀ hden_pos]
      calc scalarCostB r ≤ Bmax := hB_le_max hr_icc
        _ = 2 * Bmax * (1 / 2) := by ring
        _ ≤ 2 * Bmax * (1 - (k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hint_ite : IntervalIntegrable
      (fun r : ℝ => (if r < 1 then (sliceGen n k (by omega)).powerEntropyCost r else 0).toReal)
      MeasureTheory.volume q p :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 2 * Bmax))
      hmeas_enn.aestronglyMeasurable
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall hbound))
  refine hint_ite.congr ?_
  intro r hr
  rw [Set.uIoc_of_le (le_of_lt hqp)] at hr
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hp1
  simp [hr1]

/-- Theorem 2 (`thm:cost`, `eq:sep`):
`∫_q^p B_r(L_k) dr = I_{p,q} + O_{p,q}(k / n)` and `I_{p,q} > τ(p, q)`. -/
theorem slice_integrated_cost_asymptotic {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      |(∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) - integratedCostI p q| ≤
        C * ((k : ℝ) / (n : ℝ))) ∧
    tau p q < integratedCostI p q := by
  refine ⟨?_, integratedCostI_gt_tau hqp hp1⟩
  rcases slice_cost_uniform_asymptotic hqp hp1 with ⟨C₀, hC0_pos, hunif⟩
  have hB_cont := (scalarCostB_continuousOn (le_of_lt hqp) hp1).1
  have hB_int : IntervalIntegrable scalarCostB MeasureTheory.volume q p := by
    apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le (le_of_lt hqp)]
  refine ⟨C₀ * (p - q), mul_pos hC0_pos (sub_pos.mpr hqp), fun n k hk1 h2k => ?_⟩
  have hBk_int := slice_cost_intervalIntegrable hqp hp1 hk1 h2k
  unfold integratedCostI
  rw [← intervalIntegral.integral_sub hBk_int hB_int]
  have hpt : ∀ r ∈ Set.uIoc q p,
      ‖((sliceGen n k (by omega)).powerEntropyCost r).toReal - scalarCostB r‖ ≤
        C₀ * ((k : ℝ) / (n : ℝ)) := by
    intro r hr
    rw [Set.uIoc_of_le (le_of_lt hqp)] at hr
    rw [Real.norm_eq_abs]
    exact (hunif n k hk1 h2k r ⟨le_of_lt hr.1, hr.2⟩).2
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hqp)] at hle
  linarith

end MatchingLowerBoundAndTheoremTwo

end SliceRevHyper
