module

public import SliceRevHyper.SliceCore
public import SliceRevHyper.RareAndRankOne

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section UpAveraging

/-- Up-averaging operator `U f (A) = m⁻¹ ∑_{x ∈ D_A} f(A ∪ {x})` mapping functions on `Ω_{n,k+1}`
to functions on `Ω_{n,k}`. -/
noncomputable def upAvg {n k : ℕ} (f : Slice n (k + 1) → ℝ) (A : Slice n k) : ℝ :=
  ((n - k : ℕ) : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2)

/-- Equivariance `U L_{k+1} = L_k U`. -/
theorem upAvg_intertwine_gen (n k : ℕ) (f : Slice n (k + 1) → ℝ) :
    upAvg (sliceGenMat n (k + 1) *ᵥ f) = sliceGenMat n k *ᵥ upAvg f := by
  ext A
  unfold upAvg
  rw [sliceGenMat_mulVec_double]
  simp_rw [sliceGenMat_mulVec_double]
  have hswap : ∀ x y : Fin n,
      ∑ z : CoAlphabet A,
        (f (insertSlice A z.1 z.2) - f (swapSlice x y (insertSlice A z.1 z.2))) =
      ∑ z : CoAlphabet A, f (insertSlice A z.1 z.2) -
        ∑ w : CoAlphabet (swapSlice x y A), f (insertSlice (swapSlice x y A) w.1 w.2) := by
    intro x y
    rw [Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_bij (fun z _ => ⟨Equiv.swap x y z.1, by
      rw [mem_swapSlice, Equiv.swap_apply_self]; exact z.2⟩) ?_ ?_ ?_ ?_
    · intro z _; exact Finset.mem_univ _
    · intro z₁ _ z₂ _ h
      exact Subtype.ext ((Equiv.swap x y).injective (congrArg Subtype.val h))
    · intro w _
      refine ⟨⟨Equiv.swap x y w.1, by
        have hw := w.2
        rwa [mem_swapSlice] at hw⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext; simp
    · intro z _
      congr 1
      apply Subtype.ext; ext u
      simp only [insertSlice, mem_swapSlice, Finset.mem_insert]
      constructor
      · intro h
        rcases h with h1 | h2
        · left; exact (Equiv.swap x y).injective (by simpa using h1)
        · right; exact h2
      · rintro (rfl | h2)
        · left; simp
        · right; exact h2
  have houter : ∑ z : CoAlphabet A, ∑ x : Fin n, ∑ y : Fin n,
      (f (insertSlice A z.1 z.2) - f (swapSlice x y (insertSlice A z.1 z.2))) =
      ∑ x : Fin n, ∑ y : Fin n,
        ((∑ z : CoAlphabet A, f (insertSlice A z.1 z.2)) -
         (∑ w : CoAlphabet (swapSlice x y A), f (insertSlice (swapSlice x y A) w.1 w.2))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => hswap x y
  have hLHS : ((n - k : ℕ) : ℝ)⁻¹ * ∑ z : CoAlphabet A,
      (2 * (n : ℝ))⁻¹ * ∑ x : Fin n, ∑ y : Fin n,
        (f (insertSlice A z.1 z.2) - f (swapSlice x y (insertSlice A z.1 z.2))) =
      (2 * (n : ℝ))⁻¹ * ((n - k : ℕ) : ℝ)⁻¹ * ∑ x : Fin n, ∑ y : Fin n,
        ((∑ z : CoAlphabet A, f (insertSlice A z.1 z.2)) -
         (∑ w : CoAlphabet (swapSlice x y A), f (insertSlice (swapSlice x y A) w.1 w.2))) := by
    rw [← Finset.mul_sum, houter]; ring
  have hRHS : (2 * (n : ℝ))⁻¹ * ∑ x : Fin n, ∑ y : Fin n,
      (((n - k : ℕ) : ℝ)⁻¹ * ∑ z : CoAlphabet A, f (insertSlice A z.1 z.2) -
       ((n - k : ℕ) : ℝ)⁻¹ * ∑ w : CoAlphabet (swapSlice x y A), f (insertSlice (swapSlice x y A) w.1 w.2)) =
      (2 * (n : ℝ))⁻¹ * ((n - k : ℕ) : ℝ)⁻¹ * ∑ x : Fin n, ∑ y : Fin n,
        ((∑ z : CoAlphabet A, f (insertSlice A z.1 z.2)) -
         (∑ w : CoAlphabet (swapSlice x y A), f (insertSlice (swapSlice x y A) w.1 w.2))) := by
    simp_rw [← mul_sub, ← Finset.mul_sum]
    ring
  rw [hLHS, hRHS]

/-- Heat semigroup intertwining `U P_{k+1,t} = P_{k,t} U`. -/
theorem upAvg_intertwine_heat (n k : ℕ) (hk : k + 1 ≤ n) (t : ℝ) (f : Slice n (k + 1) → ℝ) :
    upAvg ((sliceGen n (k + 1) hk).heatOp t f) =
      (sliceGen n k ((Nat.le_succ k).trans hk)).heatOp t (upAvg f) := by
  let Φ : (Slice n (k + 1) → ℝ) →ₗ[ℝ] (Slice n k → ℝ) :=
    { toFun := upAvg
      map_add' := fun f g => by
        ext A; simp only [upAvg, Pi.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f => by
        ext A; simp only [upAvg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  have hint : ∀ g, Φ (((-t) • sliceGenMat n (k + 1)) *ᵥ g) =
      ((-t) • sliceGenMat n k) *ᵥ (Φ g) := by
    intro g
    simp only [Matrix.smul_mulVec, map_smul, Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [upAvg_intertwine_gen n k g]
  exact matExp_mulVec_intertwine Φ ((-t) • sliceGenMat n (k + 1)) ((-t) • sliceGenMat n k) hint f

/-- Double counting over pairs `(A, x)` with `A ∈ Ω_{n,k}`, `x ∉ A` vs `(S, x)` with `S ∈ Ω_{n,k+1}`, `x ∈ S`. -/
theorem sum_coAlphabet_eq_sum_mem {n k : ℕ} (F : Slice n (k + 1) → Fin n → ℝ) :
    ∑ A : Slice n k, ∑ x : CoAlphabet A, F (insertSlice A x.1 x.2) x.1 =
      ∑ S : Slice n (k + 1), ∑ x : {z : Fin n // z ∈ S.1}, F S x.1 := by
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  refine Fintype.sum_equiv
    { toFun := fun p => ⟨insertSlice p.1 p.2.1 p.2.2, ⟨p.2.1, by simp [insertSlice]⟩⟩
      invFun := fun q => ⟨eraseSlice q.1 q.2.1 q.2.2, ⟨q.2.1, by simp [eraseSlice]⟩⟩
      left_inv := fun ⟨A, ⟨x, hx⟩⟩ => by
        dsimp only
        have hA : eraseSlice (insertSlice A x hx) x (by simp [insertSlice]) = A := by
          apply Subtype.ext; simp [eraseSlice, insertSlice, Finset.erase_insert hx]
        exact Sigma.ext hA ((Subtype.heq_iff_coe_eq (fun y => by simp [eraseSlice, insertSlice, Finset.erase_insert hx])).mpr rfl)
      right_inv := fun ⟨S, ⟨x, hx⟩⟩ => by
        dsimp only
        have hS : insertSlice (eraseSlice S x hx) x (by simp [eraseSlice]) = S := by
          apply Subtype.ext; simp [insertSlice, eraseSlice, Finset.insert_erase hx]
        exact Sigma.ext hS ((Subtype.heq_iff_coe_eq (fun y => by simp [insertSlice, eraseSlice, Finset.insert_erase hx])).mpr rfl) }
    _ _ (fun _ => rfl)

/-- Algebraic identity for `U^* U = I - (n / ((k + 1) m)) L_{k+1}`. -/
theorem upAvg_inner_eq (n k : ℕ) (hk : k + 1 ≤ n) (f h : Slice n (k + 1) → ℝ) :
    (sliceLaw n k ((Nat.le_succ k).trans hk)).inner (upAvg f) (upAvg h) =
      (sliceLaw n (k + 1) hk).inner f h -
        ((n : ℝ) / (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))) *
          (sliceGen n (k + 1) hk).dirichlet f h := by
  let m : ℕ := n - k
  have hm_pos : 0 < m := by omega
  have hchoose : (k + 1) * Nat.choose n (k + 1) = m * Nat.choose n k := by
    have h1 := Nat.add_one_mul_choose_eq n k
    -- h1 : (n - k) * n.choose k = (k + 1) * n.choose (k + 1)  (or symmetric!)
    have h2 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have hsucc := Nat.choose_succ_right_eq n k
      linarith
    linarith
  have hcard_k : (Fintype.card (Slice n k) : ℝ) = (Nat.choose n k : ℝ) := by
    rw [card_slice]
  have hcard_k1 : (Fintype.card (Slice n (k + 1)) : ℝ) = (Nat.choose n (k + 1) : ℝ) := by
    rw [card_slice]
  have hchoose_pos : (0 : ℝ) < Nat.choose n (k + 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hchoose_k_pos : (0 : ℝ) < Nat.choose n k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Expand ∑_A ∑_{x ∉ A} ∑_{y ∉ A} f(A ∪ {x}) h(A ∪ {y}) by splitting x = y vs x ≠ y!
  have hdouble : ∑ A : Slice n k, ∑ x : CoAlphabet A, ∑ y : CoAlphabet A,
      f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2) =
      ∑ S : Slice n (k + 1), f S *
        ((((k + 1 : ℕ) : ℝ) * (m : ℝ)) * h S - (n : ℝ) * (sliceGenMat n (k + 1) *ᵥ h) S) := by
    have hsplit_xy : ∀ A : Slice n k, ∑ x : CoAlphabet A, ∑ y : CoAlphabet A,
        f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2) =
        (∑ x : CoAlphabet A, f (insertSlice A x.1 x.2) * h (insertSlice A x.1 x.2)) +
        (∑ x : CoAlphabet A, ∑ y ∈ Finset.univ.erase x,
          f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2)) := by
      intro A
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)).symm
    simp_rw [hsplit_xy, Finset.sum_add_distrib]
    have hdiag : ∑ A : Slice n k, ∑ x : CoAlphabet A,
        f (insertSlice A x.1 x.2) * h (insertSlice A x.1 x.2) =
        ∑ S : Slice n (k + 1), ((k + 1 : ℕ) : ℝ) * (f S * h S) := by
      have h1 := sum_coAlphabet_eq_sum_mem (n := n) (k := k) (fun S _ => f S * h S)
      rw [h1]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, S.2, nsmul_eq_mul]
    have hoff : ∑ A : Slice n k, ∑ x : CoAlphabet A, ∑ y ∈ Finset.univ.erase x,
        f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2) =
        ∑ S : Slice n (k + 1), f S * ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1, h (swapSlice x y S) := by
      -- For each (A, x), ∑_{y ∈ CoAlphabet A, y ≠ x} h(A ∪ {y}) = ∑_{y ∉ insert x A} h(swapSlice x y (insert x A))!
      have hinner : ∀ A : Slice n k, ∀ x : CoAlphabet A,
          ∑ y ∈ (Finset.univ : Finset (CoAlphabet A)).erase x,
            f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2) =
          f (insertSlice A x.1 x.2) *
            ∑ y ∈ Finset.univ \ (insertSlice A x.1 x.2).1, h (swapSlice x.1 y (insertSlice A x.1 x.2)) := by
        intro A x
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_erase] at hy
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [insertSlice, Finset.mem_insert, not_or]
          exact ⟨fun h => hy.1 (Subtype.ext h), y.2⟩
        · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
        · intro z hz
          rw [Finset.mem_sdiff] at hz
          simp only [insertSlice, Finset.mem_insert, not_or] at hz
          refine ⟨⟨z, hz.2.2⟩, Finset.mem_erase.mpr ⟨fun h => hz.2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
        · intro y hy
          rw [Finset.mem_erase] at hy
          congr 1
          apply Subtype.ext
          have hx_in : x.1 ∈ (insertSlice A x.1 x.2).1 := by simp [insertSlice]
          have hy_not : y.1 ∉ (insertSlice A x.1 x.2).1 := by
            simp only [insertSlice, Finset.mem_insert, not_or]
            exact ⟨fun h => hy.1 (Subtype.ext h), y.2⟩
          rw [swapSlice_eq_insert_erase hx_in hy_not]
          simp [insertSlice, Finset.erase_insert x.2]
      simp_rw [hinner]
      have h1 := sum_coAlphabet_eq_sum_mem (n := n) (k := k)
        (fun S x => f S * ∑ y ∈ Finset.univ \ S.1, h (swapSlice x y S))
      rw [h1]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_coe_sort S.1 (fun x => f S * ∑ y ∈ Finset.univ \ S.1, h (swapSlice x y S))
    rw [hdiag, hoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    -- Use sliceGenMat_mulVec_exchange: n * (L_{k+1} h) S = (k+1)*(m-1)*h S - ∑_{x ∈ S} ∑_{y ∉ S} h(S_{xy} S)!
    have hL : (n : ℝ) * (sliceGenMat n (k + 1) *ᵥ h) S =
        ((k + 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) * h S -
          ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1, h (swapSlice x y S) := by
      rw [sliceGenMat_mulVec_exchange]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const]
      have hcard_sdiff : (Finset.univ \ S.1).card = m - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.1), Finset.card_univ, Fintype.card_fin, S.2]
        omega
      rw [hcard_sdiff, S.2, nsmul_eq_mul, nsmul_eq_mul]
      ring
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hm_cast] at hL
    have hsum_eq : ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1, h (swapSlice x y S) =
        ((k + 1 : ℕ) : ℝ) * ((m : ℝ) - 1) * h S - (n : ℝ) * (sliceGenMat n (k + 1) *ᵥ h) S := by
      linarith
    rw [hsum_eq]
    ring
  -- Now divide both sides by binom(n, k) * m^2 = (k + 1) * m * binom(n, k + 1)!
  unfold RevGenerator.dirichlet Law.inner Law.expect upAvg sliceLaw sliceGen Law.uniform
  simp only [hcard_k, hcard_k1]
  have hLHS : ∑ A : Slice n k, (Nat.choose n k : ℝ)⁻¹ *
      (((m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2)) *
       ((m : ℝ)⁻¹ * ∑ y : CoAlphabet A, h (insertSlice A y.1 y.2))) =
      ((Nat.choose n k : ℝ) * (m : ℝ) ^ 2)⁻¹ *
        ∑ A : Slice n k, ∑ x : CoAlphabet A, ∑ y : CoAlphabet A,
          f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hprod : (∑ x : CoAlphabet A, f (insertSlice A x.1 x.2)) *
        (∑ y : CoAlphabet A, h (insertSlice A y.1 y.2)) =
        ∑ x : CoAlphabet A, ∑ y : CoAlphabet A, f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2) :=
      Finset.sum_mul_sum ..
    calc (Nat.choose n k : ℝ)⁻¹ * (((m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2)) *
            ((m : ℝ)⁻¹ * ∑ y : CoAlphabet A, h (insertSlice A y.1 y.2)))
        = ((Nat.choose n k : ℝ) * (m : ℝ) ^ 2)⁻¹ *
            ((∑ x : CoAlphabet A, f (insertSlice A x.1 x.2)) *
              (∑ y : CoAlphabet A, h (insertSlice A y.1 y.2))) := by ring
      _ = ((Nat.choose n k : ℝ) * (m : ℝ) ^ 2)⁻¹ *
            ∑ x : CoAlphabet A, ∑ y : CoAlphabet A, f (insertSlice A x.1 x.2) * h (insertSlice A y.1 y.2) := by
            rw [hprod]
  have hden : (Nat.choose n k : ℝ) * (m : ℝ) ^ 2 =
      ((k + 1 : ℕ) : ℝ) * (m : ℝ) * (Nat.choose n (k + 1) : ℝ) := by
    have hc : (((k + 1) * Nat.choose n (k + 1) : ℕ) : ℝ) = ((m * Nat.choose n k : ℕ) : ℝ) := by
      exact_mod_cast hchoose
    simp only [Nat.cast_mul] at hc
    nlinarith
  change ∑ A : Slice n k, (Nat.choose n k : ℝ)⁻¹ *
      (((m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2)) *
       ((m : ℝ)⁻¹ * ∑ y : CoAlphabet A, h (insertSlice A y.1 y.2))) = _
  rw [hLHS, hdouble, hden]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hch_ne : (Nat.choose n (k + 1) : ℝ) ≠ 0 := ne_of_gt hchoose_pos
  have hsub : ∑ S : Slice n (k + 1),
      f S * ((((k + 1 : ℕ) : ℝ) * (m : ℝ)) * h S - (n : ℝ) * (sliceGenMat n (k + 1) *ᵥ h) S) =
      (∑ S : Slice n (k + 1), f S * ((((k + 1 : ℕ) : ℝ) * (m : ℝ)) * h S)) -
      (∑ S : Slice n (k + 1), f S * ((n : ℝ) * (sliceGenMat n (k + 1) *ᵥ h) S)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [m] at hm_ne ⊢
    field_simp [hk1_ne, hm_ne, hch_ne]
  · refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [m] at hm_ne ⊢
    field_simp [hk1_ne, hm_ne, hch_ne]

/-- Gradient expansion of the Dirichlet form:
`⟨f, L_{k+1} h⟩_{k+1} = (2 n binom(n, k+1))⁻¹ ∑_{u ≠ v} ∑_{A ∈ Avoid(u, v)} ∇_{uv} f(A) ∇_{uv} h(A)`. -/
theorem sliceGen_dirichlet_eq_grad_sum (n k : ℕ) (hk : k + 2 ≤ n) (f h : Slice n (k + 1) → ℝ) :
    (sliceGen n (k + 1) ((Nat.le_succ (k + 1)).trans hk)).dirichlet f h =
      (2 * (n : ℝ) * (Nat.choose n (k + 1) : ℝ))⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
          ∑ A : AvoidSlice n k p.1 p.2, gradOp p.1 p.2 f A * gradOp p.1 p.2 h A := by
  rw [(sliceGen n (k + 1) (by omega)).dirichlet_eq_edge_sum]
  -- Evaluate the edge sum using sliceGenMat_apply:
  have hedge : ∑ S : Slice n (k + 1), ∑ T : Slice n (k + 1),
      (sliceLaw n (k + 1) (by omega)).prob S * (-(sliceGen n (k + 1) (by omega)).mat S T) *
        (f S - f T) * (h S - h T) =
      ((n : ℝ) * (Nat.choose n (k + 1) : ℝ))⁻¹ *
        ∑ S : Slice n (k + 1), ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
          (f S - f (swapSlice x y S)) * (h S - h (swapSlice x y S)) := by
    have hprob : ∀ S : Slice n (k + 1), (sliceLaw n (k + 1) (by omega)).prob S = (Nat.choose n (k + 1) : ℝ)⁻¹ :=
      fun _ => by simp [sliceLaw, Law.uniform]
    simp_rw [hprob]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    -- For fixed S, sum over T with (S \ T).card = 1 is the bijection with (x ∈ S, y ∉ S)!
    have hrow : ∑ T : Slice n (k + 1),
        (Nat.choose n (k + 1) : ℝ)⁻¹ * (-sliceGenMat n (k + 1) S T) * (f S - f T) * (h S - h T) =
        ((n : ℝ) * (Nat.choose n (k + 1) : ℝ))⁻¹ *
          ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
            (f S - f (swapSlice x y S)) * (h S - h (swapSlice x y S)) := by
      have hterm : ∀ T : Slice n (k + 1),
          (Nat.choose n (k + 1) : ℝ)⁻¹ * (-sliceGenMat n (k + 1) S T) * (f S - f T) * (h S - h T) =
          if (S.1 \ T.1).card = 1 then
            ((n : ℝ) * (Nat.choose n (k + 1) : ℝ))⁻¹ * ((f S - f T) * (h S - h T))
          else 0 := by
        intro T
        rw [sliceGenMat_apply]
        by_cases hTS : T = S
        · subst hTS; simp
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
          ext z
          simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase hxy.1 hxy.2.2,
            Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hnot⟩; push Not at hnot; by_contra hzx; exact absurd hzS (hnot.2 hzx)
          · rintro rfl; exact ⟨hxy.1, fun h => by rcases h with rfl | ⟨h1, _⟩ <;> [exact hxy.2.2 hxy.1; exact h1 rfl]⟩
        simp [hST]
      · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
        rw [Finset.mem_product, Finset.mem_sdiff] at h1 h2
        have hx1 : S.1 \ (swapSlice x₁ y₁ S).1 = {x₁} := by
          ext z; simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase h1.1 h1.2.2,
            Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hnot⟩; push Not at hnot; by_contra hzx; exact absurd hzS (hnot.2 hzx)
          · rintro rfl; exact ⟨h1.1, fun h => by rcases h with rfl | ⟨h', _⟩ <;> [exact h1.2.2 h1.1; exact h' rfl]⟩
        have hx2 : S.1 \ (swapSlice x₂ y₂ S).1 = {x₂} := by
          ext z; simp only [Finset.mem_sdiff, swapSlice_eq_insert_erase h2.1 h2.2.2,
            Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hnot⟩; push Not at hnot; by_contra hzx; exact absurd hzS (hnot.2 hzx)
          · rintro rfl; exact ⟨h2.1, fun h => by rcases h with rfl | ⟨h', _⟩ <;> [exact h2.2.2 h2.1; exact h' rfl]⟩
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
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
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
    exact hrow
  -- Now reindex ∑_S ∑_{x ∈ S} ∑_{y ∉ S} to ∑_{u ≠ v} ∑_{A ∈ Avoid(u, v)}!
  have hbij : ∑ S : Slice n (k + 1), ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
      (f S - f (swapSlice x y S)) * (h S - h (swapSlice x y S)) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        ∑ A : AvoidSlice n k p.1 p.2, gradOp p.1 p.2 f A * gradOp p.1 p.2 h A := by
    have hL : ∑ S : Slice n (k + 1), ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
        (f S - f (swapSlice x y S)) * (h S - h (swapSlice x y S)) =
        ∑ S : Slice n (k + 1), ∑ x : Fin n, ∑ y : Fin n,
          if x ∈ S.1 ∧ y ∉ S.1 then (f S - f (swapSlice x y S)) * (h S - h (swapSlice x y S)) else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      have h1 : Finset.univ.filter (fun x => x ∈ S.1) = S.1 := by ext x; simp
      have hinner : ∀ x : Fin n,
          (∑ y : Fin n, if x ∈ S.1 ∧ y ∉ S.1 then
            (f S - f (swapSlice x y S)) * (h S - h (swapSlice x y S)) else 0) =
          if x ∈ S.1 then ∑ y ∈ Finset.univ \ S.1,
            (f S - f (swapSlice x y S)) * (h S - h (swapSlice x y S)) else 0 := by
        intro x
        by_cases hx : x ∈ S.1
        · simp only [hx, true_and, ↓reduceIte, ← Finset.sum_filter]
          congr 1; ext y; simp
        · simp [hx]
      simp_rw [hinner, ← Finset.sum_filter, h1]
    rw [hL]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Slice n (k + 1))))]
    rw [← Fintype.sum_prod_type']
    have hrestrict : ∑ p : Fin n × Fin n, ∑ S : Slice n (k + 1),
        (if p.1 ∈ S.1 ∧ p.2 ∉ S.1 then (f S - f (swapSlice p.1 p.2 S)) * (h S - h (swapSlice p.1 p.2 S)) else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
          ∑ S : Slice n (k + 1),
            if p.1 ∈ S.1 ∧ p.2 ∉ S.1 then (f S - f (swapSlice p.1 p.2 S)) * (h S - h (swapSlice p.1 p.2 S)) else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      exact Finset.sum_eq_zero fun S _ => by rw [hp]; simp
    rw [hrestrict]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S hS =>
        ⟨eraseSlice S p.1 (Finset.mem_filter.mp hS).2.1,
          by simp [eraseSlice, (Finset.mem_filter.mp hS).2.2]⟩) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_univ _
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2.1
      have h2 := (Finset.mem_filter.mp hS₂).2.1
      have hset : S₁.1.erase p.1 = S₂.1.erase p.1 := congrArg (fun X : AvoidSlice n k p.1 p.2 => X.1.1) heq
      apply Subtype.ext
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hset]
    · intro A _
      let S : Slice n (k + 1) := insertSlice A.1 p.1 A.2.1
      have hSmem : S ∈ Finset.univ.filter (fun S : Slice n (k + 1) => p.1 ∈ S.1 ∧ p.2 ∉ S.1) := by
        simp [S, insertSlice, hp.symm, A.2.2]
      refine ⟨S, hSmem, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp [S, eraseSlice, insertSlice, Finset.erase_insert A.2.1]
    · intro S hS
      have h1 := (Finset.mem_filter.mp hS).2.1
      have h2 := (Finset.mem_filter.mp hS).2.2
      have hSu : insertSlice (eraseSlice S p.1 h1) p.1 (by simp [eraseSlice]) = S := by
        apply Subtype.ext; simp [insertSlice, eraseSlice, Finset.insert_erase h1]
      have hSv : insertSlice (eraseSlice S p.1 h1) p.2 (by simp [eraseSlice, h2]) = swapSlice p.1 p.2 S := by
        apply Subtype.ext; simp [insertSlice, eraseSlice, swapSlice_eq_insert_erase h1 h2]
      simp only [gradOp, hSu, hSv]
  rw [hedge, hbij]
  ring

end UpAveraging

section LemmaSix

/-- The common complement `C = D_A ∩ D_B = [n] \ (A ∪ B)` has cardinality at least `2`
whenever `2k + 2 ≤ n`. -/
theorem common_complement_card_ge_two {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (A B : Slice n k) :
    2 ≤ (Finset.univ \ (A.1 ∪ B.1)).card := by
  have h1 : (A.1 ∪ B.1).card ≤ 2 * k := by
    have := Finset.card_union_le A.1 B.1
    rw [A.2, B.2] at this
    omega
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Two distinct labels can be deleted outside both endpoints. -/
theorem existsAvoidPair {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (A B : Slice n k) :
    ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧ p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1 := by
  have hcard := common_complement_card_ge_two h2k A B
  have h1lt : 1 < (Finset.univ \ (A.1 ∪ B.1)).card := hcard
  rcases Finset.one_lt_card.mp h1lt with ⟨u, hu, v, hv, huv⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hu hv
  exact ⟨(u, v), huv, hu.1, hv.1, hu.2, hv.2⟩

/-- Choose two distinct labels outside both sets. -/
noncomputable def pickAvoidPair {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (A B : Slice n k) :
    {p : Fin n × Fin n // p.1 ≠ p.2 ∧ p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1} :=
  ⟨(existsAvoidPair h2k A B).choose, (existsAvoidPair h2k A B).choose_spec⟩

/-- Conditional coupling coefficient `b_{AB} = e^{-t} P_{k,t}^{(-uv)}(A, B) / P_{k,t}(A, B)` (eq:b). -/
noncomputable def bCoeff {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (t : ℝ) (A B : Slice n k) : ℝ :=
  let p := pickAvoidPair h2k A B
  Real.exp (-t) *
    (sliceGenAvoid n k p.2.1 (deletedRankLE h2k)).heatKernel t ⟨A, p.2.2.1, p.2.2.2.1⟩ ⟨B, p.2.2.2.2.1, p.2.2.2.2.2⟩ /
    (sliceGen n k ((Nat.le_succ k).trans (nextRankLE h2k))).heatKernel t A B

/-- `b_{AB}` equals the formula for ANY distinct pair `u, v ∉ A ∪ B`. -/
theorem bCoeff_eq_any {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (t : ℝ) (A B : Slice n k)
    {u v : Fin n} (huv : u ≠ v) (hA : u ∉ A.1 ∧ v ∉ A.1) (hB : u ∉ B.1 ∧ v ∉ B.1) :
    bCoeff h2k t A B =
      Real.exp (-t) * (sliceGenAvoid n k huv (deletedRankLE h2k)).heatKernel t ⟨A, hA⟩ ⟨B, hB⟩ /
        (sliceGen n k ((Nat.le_succ k).trans (nextRankLE h2k))).heatKernel t A B := by
  unfold bCoeff
  dsimp only
  congr 2
  exact sliceGenAvoid_heatKernel_indep n k (pickAvoidPair h2k A B).2.1 huv (by omega) t A B
    ⟨(pickAvoidPair h2k A B).2.2.1, (pickAvoidPair h2k A B).2.2.2.1⟩
    ⟨(pickAvoidPair h2k A B).2.2.2.2.1, (pickAvoidPair h2k A B).2.2.2.2.2⟩
    hA hB

/-- Equation `(eq:bound)`: `0 ≤ b_{AB} ≤ exp(-t (1 - 2k/n))` for `t > 0`. -/
theorem bCoeff_bounds {n k : ℕ} (h2k : 2 * k + 2 ≤ n) {t : ℝ} (ht : 0 < t) (A B : Slice n k) :
    0 ≤ bCoeff h2k t A B ∧ bCoeff h2k t A B ≤ Real.exp (-t * (1 - 2 * (k : ℝ) / (n : ℝ))) := by
  have hden : 0 < (sliceGen n k (by omega)).heatKernel t A B :=
    sliceGen_heatKernel_pos n k (by omega) (by omega) ht A B
  let p := pickAvoidPair h2k A B
  have hnum_nn : 0 ≤ (sliceGenAvoid n k p.2.1 (by omega)).heatKernel t
      ⟨A, p.2.2.1, p.2.2.2.1⟩ ⟨B, p.2.2.2.2.1, p.2.2.2.2.2⟩ :=
    (sliceGenAvoid n k p.2.1 (by omega)).heatKernel_nonneg (le_of_lt ht) _ _
  have hkilled := sliceGen_killed_bound n k p.2.1 (by omega) (le_of_lt ht)
    ⟨A, p.2.2.1, p.2.2.2.1⟩ ⟨B, p.2.2.2.2.1, p.2.2.2.2.2⟩
  constructor
  · unfold bCoeff; exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hnum_nn) (le_of_lt hden)
  · unfold bCoeff
    rw [div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hkilled (le_of_lt (Real.exp_pos (-t * (1 - 2 * (k : ℝ) / (n : ℝ)))))
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hexp : -t * (1 - 2 * (k : ℝ) / (n : ℝ)) + -(2 * (k : ℝ) * t / (n : ℝ)) = -t := by ring
    rw [hexp] at hmul
    linarith

/-- Conditional transition matrix `T_{AB}` on `D_A × D_B` (eq:T). -/
noncomputable def condTransMat {n k : ℕ} (h2k : 2 * k + 2 ≤ n) (t : ℝ) (A B : Slice n k) :
    Matrix (CoAlphabet A) (CoAlphabet B) ℝ :=
  let m : ℝ := ((n - k : ℕ) : ℝ)
  let c : ℝ := ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ)
  Matrix.of fun x y =>
    m⁻¹ + (bCoeff h2k t A B / m) *
      (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then c else 0) - 1 else 0)

/-- Lemma 6 (doubly stochasticity of `T_{AB}`). -/
theorem condTransMat_doubly_stochastic {n k : ℕ} (h2k : 2 * k + 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (A B : Slice n k) :
    (∀ x y, 0 ≤ condTransMat h2k t A B x y) ∧
    (∀ x, ∑ y : CoAlphabet B, condTransMat h2k t A B x y = 1) ∧
    (∀ y, ∑ x : CoAlphabet A, condTransMat h2k t A B x y = 1) := by
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := bCoeff_bounds h2k ht A B
  have hb_le1 : bCoeff h2k t A B ≤ 1 := by
    refine le_trans hb.2 (Real.exp_le_one_iff.mpr ?_)
    have h1 : 2 * (k : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (by omega : 2 * k ≤ n)
    nlinarith
  have hc_ge2 : (2 : ℝ) ≤ ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) := by
    exact_mod_cast common_complement_card_ge_two h2k A B
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold condTransMat
    simp only [Matrix.of_apply]
    split_ifs with hC hxy
    · have h1 : (0 : ℝ) ≤ ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) - 1 := by linarith
      exact add_nonneg (inv_nonneg.mpr (le_of_lt hm_pos))
        (mul_nonneg (div_nonneg hb.1 (le_of_lt hm_pos)) h1)
    · have : ((n - k : ℕ) : ℝ)⁻¹ + bCoeff h2k t A B / ((n - k : ℕ) : ℝ) * (0 - 1) =
          (1 - bCoeff h2k t A B) / ((n - k : ℕ) : ℝ) := by ring
      rw [this]
      exact div_nonneg (by linarith) (le_of_lt hm_pos)
    · simp [inv_nonneg.mpr (le_of_lt hm_pos)]
  · intro x
    unfold condTransMat
    simp only [Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_coAlphabet, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (ne_of_gt hm_pos)]
    have hcorr : ∑ y : CoAlphabet B, bCoeff h2k t A B / ((n - k : ℕ) : ℝ) *
        (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
      rw [← Finset.mul_sum]
      by_cases hxB : x.1 ∉ B.1
      · have hzero : ∑ y : CoAlphabet B,
            (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
          have hcond : ∀ y : CoAlphabet B, (x.1 ∉ B.1 ∧ y.1 ∉ A.1) ↔ y.1 ∉ A.1 := fun _ => and_iff_right hxB
          simp_rw [hcond]
          rw [← Finset.sum_filter, Finset.sum_sub_distrib]
          have hcard_flt : (Finset.univ.filter (fun y : CoAlphabet B => y.1 ∉ A.1)).card =
              (Finset.univ \ (A.1 ∪ B.1)).card := by
            refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
            · intro y hy
              rw [Finset.mem_filter] at hy
              simp [hy.2, y.2]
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
    unfold condTransMat
    simp only [Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_coAlphabet, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (ne_of_gt hm_pos)]
    have hcorr : ∑ x : CoAlphabet A, bCoeff h2k t A B / ((n - k : ℕ) : ℝ) *
        (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
      rw [← Finset.mul_sum]
      by_cases hyA : y.1 ∉ A.1
      · have hzero : ∑ x : CoAlphabet A,
            (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) = 0 := by
          have hcond : ∀ x : CoAlphabet A, (x.1 ∉ B.1 ∧ y.1 ∉ A.1) ↔ x.1 ∉ B.1 := fun _ => and_iff_left hyA
          simp_rw [hcond]
          rw [← Finset.sum_filter, Finset.sum_sub_distrib]
          have hcard_flt : (Finset.univ.filter (fun x : CoAlphabet A => x.1 ∉ B.1)).card =
              (Finset.univ \ (A.1 ∪ B.1)).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx
              simp [x.2, hx.2]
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

/-- Lemma 6 (`eq:extend`): one-element heat-kernel extension identity. -/
theorem slice_extension_identity {n k : ℕ} (h2k : 2 * k + 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (f g : Slice n (k + 1) → ℝ) :
    (sliceLaw n (k + 1) (nextRankLE h2k)).inner f ((sliceGen n (k + 1) (nextRankLE h2k)).heatOp t g) =
      (sliceLaw n k ((Nat.le_succ k).trans (nextRankLE h2k))).expect (fun A =>
        ∑ B : Slice n k, (sliceGen n k ((Nat.le_succ k).trans (nextRankLE h2k))).heatKernel t A B *
          (coLaw A (nextRankLE h2k)).inner (fun x => f (insertSlice A x.1 x.2))
            (condTransMat h2k t A B *ᵥ fun y => g (insertSlice B y.1 y.2))) := by
  let m : ℕ := n - k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hchoose_pos : (0 : ℝ) < Nat.choose n (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchoose_k_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchoose_rel : ((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ) = (m : ℝ) * (Nat.choose n k : ℝ) := by
    have hnat : (k + 1) * Nat.choose n (k + 1) = m * Nat.choose n k := by
      have hsucc := Nat.choose_succ_right_eq n k
      linarith
    exact_mod_cast hnat
  -- Step 1: From upAvg_inner_eq + upAvg_intertwine_heat:
  -- ⟨f, P_{k+1,t} g⟩ = ⟨U f, P_{k,t} (U g)⟩ + (n / ((k+1) m)) * ⟨f, L_{k+1} (P_{k+1,t} g)⟩!
  have h1 := upAvg_inner_eq n k (by omega) f ((sliceGen n (k + 1) (by omega)).heatOp t g)
  rw [upAvg_intertwine_heat n k (by omega) t g] at h1
  -- Step 2: Expand the Dirichlet term via sliceGen_dirichlet_eq_grad_sum + gradOp_intertwine_heat!
  let fExt : Slice n k → Fin n → ℝ := fun A x =>
    if hx : x ∉ A.1 then f (insertSlice A x hx) else 0
  let gExt : Slice n k → Fin n → ℝ := fun B y =>
    if hy : y ∉ B.1 then g (insertSlice B y hy) else 0
  have hgrad_sub : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
      ∑ A : AvoidSlice n k p.1 p.2,
        gradOp p.1 p.2 f A * gradOp p.1 p.2 ((sliceGen n (k + 1) (by omega)).heatOp t g) A =
      ∑ A : Slice n k, ∑ B : Slice n k,
        (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
          ∑ u ∈ Finset.univ \ (A.1 ∪ B.1), ∑ v ∈ Finset.univ \ (A.1 ∪ B.1),
            (fExt A u - fExt A v) * (gExt B u - gExt B v) := by
    have hstep1 : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        ∑ A : AvoidSlice n k p.1 p.2,
          gradOp p.1 p.2 f A * gradOp p.1 p.2 ((sliceGen n (k + 1) (by omega)).heatOp t g) A =
        ∑ A : Slice n k, ∑ B : Slice n k,
          if p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
            (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
              ((fExt A p.1 - fExt A p.2) * (gExt B p.1 - gExt B p.2))
          else 0 := by
      intro p hp
      have huv : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hhe := gradOp_intertwine_heat n k (by omega) huv (by omega) t g
      rw [hhe]
      have hker : ∀ A : AvoidSlice n k p.1 p.2,
          gradOp p.1 p.2 f A * (Real.exp (-t) • (sliceGenAvoid n k huv (by omega)).heatOp t (gradOp p.1 p.2 g)) A =
          ∑ B : AvoidSlice n k p.1 p.2,
            (sliceGen n k (by omega)).heatKernel t A.1 B.1 * bCoeff h2k t A.1 B.1 *
              ((fExt A.1 p.1 - fExt A.1 p.2) * (gExt B.1 p.1 - gExt B.1 p.2)) := by
        intro A
        simp only [Pi.smul_apply, smul_eq_mul, RevGenerator.heatOp, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hPpos : 0 < (sliceGen n k (by omega)).heatKernel t A.1 B.1 :=
          sliceGen_heatKernel_pos n k (by omega) (by omega) ht A.1 B.1
        have hb := bCoeff_eq_any h2k t A.1 B.1 huv A.2 B.2
        have hmul_b : (sliceGen n k (by omega)).heatKernel t A.1 B.1 * bCoeff h2k t A.1 B.1 =
            Real.exp (-t) * (sliceGenAvoid n k huv (by omega)).heatKernel t A B := by
          rw [hb, mul_div_cancel₀ _ (ne_of_gt hPpos)]
        have hfA : gradOp p.1 p.2 f A = fExt A.1 p.1 - fExt A.1 p.2 := by
          simp [gradOp, fExt, A.2.1, A.2.2]
        have hgB : gradOp p.1 p.2 g B = gExt B.1 p.1 - gExt B.1 p.2 := by
          simp [gradOp, gExt, B.2.1, B.2.2]
        rw [hfA, hgB]
        change (fExt A.1 p.1 - fExt A.1 p.2) * (Real.exp (-t) *
            ((sliceGenAvoid n k huv (by omega)).heatKernel t A B * (gExt B.1 p.1 - gExt B.1 p.2))) = _
        rw [hmul_b]; ring
      simp_rw [hker]
      -- Convert sums over AvoidSlice to filtered sums over Slice!
      have hconv_B : ∀ A : Slice n k, (hA : p.1 ∉ A.1 ∧ p.2 ∉ A.1) →
          ∑ B : AvoidSlice n k p.1 p.2,
            (sliceGen n k (by omega)).heatKernel t A B.1 * bCoeff h2k t A B.1 *
              ((fExt A p.1 - fExt A p.2) * (gExt B.1 p.1 - gExt B.1 p.2)) =
          ∑ B : Slice n k,
            if p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
              (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                ((fExt A p.1 - fExt A p.2) * (gExt B p.1 - gExt B p.2))
            else 0 := by
        intro A _
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun B _ => B.1) ?_ ?_ ?_ ?_
        · intro B _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩
        · intro B₁ _ B₂ _ h; exact Subtype.ext h
        · intro B hB; exact ⟨⟨B, (Finset.mem_filter.mp hB).2⟩, Finset.mem_univ _, rfl⟩
        · intro B _; rfl
      have hconv_A : ∑ A : AvoidSlice n k p.1 p.2,
          ∑ B : Slice n k,
            (if p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
              (sliceGen n k (by omega)).heatKernel t A.1 B * bCoeff h2k t A.1 B *
                ((fExt A.1 p.1 - fExt A.1 p.2) * (gExt B p.1 - gExt B p.2))
            else 0) =
          ∑ A : Slice n k, ∑ B : Slice n k,
            if p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
              (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                ((fExt A p.1 - fExt A p.2) * (gExt B p.1 - gExt B p.2))
            else 0 := by
        have hstepA : ∑ A : Slice n k, ∑ B : Slice n k,
            (if p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
              (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                ((fExt A p.1 - fExt A p.2) * (gExt B p.1 - gExt B p.2))
            else 0) =
            ∑ A ∈ (Finset.univ : Finset (Slice n k)).filter (fun A => p.1 ∉ A.1 ∧ p.2 ∉ A.1),
              ∑ B : Slice n k,
                if p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
                  (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                    ((fExt A p.1 - fExt A p.2) * (gExt B p.1 - gExt B p.2))
                else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hA : p.1 ∉ A.1 ∧ p.2 ∉ A.1
          · simp only [hA]
            refine Finset.sum_congr rfl fun B _ => ?_
            exact ite_congr (propext (by tauto)) (fun _ => rfl) (fun _ => rfl)
          · simp only [hA, ite_false]
            refine Finset.sum_eq_zero fun B _ => ?_
            split_ifs with h
            · exact absurd ⟨h.1, h.2.1⟩ hA
            · rfl
        rw [hstepA]
        refine Finset.sum_bij (fun A _ => A.1) ?_ ?_ ?_ ?_
        · intro A _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩
        · intro A₁ _ A₂ _ h; exact Subtype.ext h
        · intro A hA; exact ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩
        · intro A _; rfl
      rw [Finset.sum_congr rfl fun A _ => hconv_B A.1 A.2]
      exact hconv_A
    rw [Finset.sum_congr rfl hstep1]
    -- Re-insert diagonal p.1 = p.2 (zero contribution), then swap sums!
    have hdiag_add : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        ∑ A : Slice n k, ∑ B : Slice n k,
          (if p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
            (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
              ((fExt A p.1 - fExt A p.2) * (gExt B p.1 - gExt B p.2))
          else 0) =
        ∑ p : Fin n × Fin n, ∑ A : Slice n k, ∑ B : Slice n k,
          if p.1 ∉ A.1 ∧ p.2 ∉ A.1 ∧ p.1 ∉ B.1 ∧ p.2 ∉ B.1 then
            (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
              ((fExt A p.1 - fExt A p.2) * (gExt B p.1 - gExt B p.2))
          else 0 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
      rw [hp]; simp
    rw [hdiag_add, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    have hflt : ∑ u : Fin n, ∑ v : Fin n,
        (if u ∉ A.1 ∧ v ∉ A.1 ∧ u ∉ B.1 ∧ v ∉ B.1 then
          (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
            ((fExt A u - fExt A v) * (gExt B u - gExt B v))
        else 0) =
        ∑ u ∈ Finset.univ \ (A.1 ∪ B.1), ∑ v ∈ Finset.univ \ (A.1 ∪ B.1),
          (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
            ((fExt A u - fExt A v) * (gExt B u - gExt B v)) := by
      have hC : ∀ w : Fin n, w ∈ Finset.univ \ (A.1 ∪ B.1) ↔ w ∉ A.1 ∧ w ∉ B.1 := fun w => by
        simp [Finset.mem_sdiff, Finset.mem_union]
      have hset : Finset.univ.filter (fun u : Fin n => u ∉ A.1 ∧ u ∉ B.1) = Finset.univ \ (A.1 ∪ B.1) := by
        ext w; simp [hC]
      have hinner : ∀ u : Fin n,
          ∑ v : Fin n,
            (if u ∉ A.1 ∧ v ∉ A.1 ∧ u ∉ B.1 ∧ v ∉ B.1 then
              (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                ((fExt A u - fExt A v) * (gExt B u - gExt B v))
            else 0) =
          if u ∉ A.1 ∧ u ∉ B.1 then
            ∑ v ∈ Finset.univ \ (A.1 ∪ B.1),
              (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                ((fExt A u - fExt A v) * (gExt B u - gExt B v))
          else 0 := by
        intro u
        by_cases hu : u ∉ A.1 ∧ u ∉ B.1
        · have hrew : ∀ v : Fin n,
              (if u ∉ A.1 ∧ v ∉ A.1 ∧ u ∉ B.1 ∧ v ∉ B.1 then
                (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                  ((fExt A u - fExt A v) * (gExt B u - gExt B v))
              else 0) =
              if v ∉ A.1 ∧ v ∉ B.1 then
                (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                  ((fExt A u - fExt A v) * (gExt B u - gExt B v))
              else 0 := fun v => ite_congr (propext (by tauto)) (fun _ => rfl) (fun _ => rfl)
          rw [ite_eq_left_iff.mpr (fun h => absurd hu h), Finset.sum_congr rfl (fun v _ => hrew v),
            ← Finset.sum_filter, hset]
        · simp only [hu, ite_false]
          refine Finset.sum_eq_zero fun v _ => ?_
          split_ifs with h
          · exact absurd ⟨h.1, h.2.2.1⟩ hu
          · rfl
      simp_rw [hinner, ← Finset.sum_filter, hset]
    rw [hflt]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  -- Algebraic identity on the common complement C = univ \ (A ∪ B):
  -- ∑_{u, v ∈ C} (fExt A u - fExt A v) (gExt B u - gExt B v) =
  --   2 * ∑_{x : CoAlphabet A} ∑_{y : CoAlphabet B} f(A∪{x}) g(B∪{y}) * 1_{x∉B, y∉A} * (c δ_{xy} - 1).
  have hC_alg : ∀ A B : Slice n k,
      ∑ u ∈ Finset.univ \ (A.1 ∪ B.1), ∑ v ∈ Finset.univ \ (A.1 ∪ B.1),
        (fExt A u - fExt A v) * (gExt B u - gExt B v) =
      2 * ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
        f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
          (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
            (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) := by
    intro A B
    let C : Finset (Fin n) := Finset.univ \ (A.1 ∪ B.1)
    have hL : ∑ u ∈ C, ∑ v ∈ C, (fExt A u - fExt A v) * (gExt B u - gExt B v) =
        2 * ((C.card : ℝ) * (∑ u ∈ C, fExt A u * gExt B u) -
          (∑ u ∈ C, fExt A u) * (∑ v ∈ C, gExt B v)) := by
      have hexp : ∀ u v : Fin n, (fExt A u - fExt A v) * (gExt B u - gExt B v) =
          fExt A u * gExt B u + fExt A v * gExt B v - fExt A u * gExt B v - fExt A v * gExt B u :=
        fun _ _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ u ∈ C, ∑ _v ∈ C, fExt A u * gExt B u = (C.card : ℝ) * ∑ u ∈ C, fExt A u * gExt B u := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : ∑ _u ∈ C, ∑ v ∈ C, fExt A v * gExt B v = (C.card : ℝ) * ∑ v ∈ C, fExt A v * gExt B v := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : ∑ u ∈ C, ∑ v ∈ C, fExt A u * gExt B v = (∑ u ∈ C, fExt A u) * (∑ v ∈ C, gExt B v) := by
        rw [Finset.sum_mul_sum]
      have h4 : ∑ u ∈ C, ∑ v ∈ C, fExt A v * gExt B u = (∑ u ∈ C, fExt A u) * (∑ v ∈ C, gExt B v) := by
        rw [Finset.sum_comm]
        have hswap : ∑ v ∈ C, ∑ u ∈ C, fExt A v * gExt B u = ∑ v ∈ C, ∑ u ∈ C, fExt A v * gExt B u := rfl
        rw [Finset.sum_mul_sum]
      rw [h1, h2, h3, h4]; ring
    have hR : ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
        f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
          (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then (C.card : ℝ) else 0) - 1 else 0) =
        (C.card : ℝ) * (∑ u ∈ C, fExt A u * gExt B u) -
          (∑ u ∈ C, fExt A u) * (∑ v ∈ C, gExt B v) := by
      have hrew : ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
          f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
            (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then (C.card : ℝ) else 0) - 1 else 0) =
          ∑ u ∈ C, ∑ v ∈ C, fExt A u * gExt B v * ((if u = v then (C.card : ℝ) else 0) - 1) := by
        have hstep_x : ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
            f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
              (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then (if x.1 = y.1 then (C.card : ℝ) else 0) - 1 else 0) =
            ∑ x ∈ (Finset.univ : Finset (CoAlphabet A)).filter (fun x => x.1 ∉ B.1),
              ∑ y ∈ (Finset.univ : Finset (CoAlphabet B)).filter (fun y => y.1 ∉ A.1),
                f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
                  ((if x.1 = y.1 then (C.card : ℝ) else 0) - 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxB : x.1 ∉ B.1
          · simp only [hxB]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hyA : y.1 ∉ A.1 <;> simp [hyA]
          · simp only [hxB, ite_false]
            refine Finset.sum_eq_zero fun y _ => by simp
        rw [hstep_x]
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and]
          exact ⟨x.2, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro u hu
          simp only [C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hu
          exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
        · intro x hx
          refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
          · intro y hy
            simp only [C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and]
            exact ⟨(Finset.mem_filter.mp hy).2, y.2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro v hv
            simp only [C, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hv
            exact ⟨⟨v, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩
          · intro y _
            dsimp only [fExt, gExt]
            rw [dite_eq_left_of_eq_true (eq_true x.2), dite_eq_left_of_eq_true (eq_true y.2)]
      rw [hrew]
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_mul_sum]
      congr 1
      have hdiag : ∀ u ∈ C, ∑ v ∈ C, fExt A u * gExt B v * (if u = v then (C.card : ℝ) else 0) =
          (C.card : ℝ) * (fExt A u * gExt B u) := by
        intro u hu
        rw [Finset.sum_eq_single u]
        · simp; ring
        · intro v _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hu h
      rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
    rw [hL, hR]
  -- Combine Step 1 and Step 2!
  have hdir_eq : ((n : ℝ) / (((k + 1 : ℕ) : ℝ) * (m : ℝ))) *
      (sliceGen n (k + 1) (by omega)).dirichlet f ((sliceGen n (k + 1) (by omega)).heatOp t g) =
      (sliceLaw n k (by omega)).expect (fun A =>
        ∑ B : Slice n k, (sliceGen n k (by omega)).heatKernel t A B *
          ((m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2) *
            ∑ y : CoAlphabet B, (bCoeff h2k t A B / (m : ℝ)) *
              (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) *
              g (insertSlice B y.1 y.2))) := by
    rw [sliceGen_dirichlet_eq_grad_sum n k (by omega), hgrad_sub]
    simp_rw [hC_alg]
    unfold Law.expect sliceLaw Law.uniform
    have hcard_k : (Fintype.card (Slice n k) : ℝ) = (Nat.choose n k : ℝ) := by rw [card_slice]
    simp only [hcard_k]
    have hcoeff : ((n : ℝ) / (((k + 1 : ℕ) : ℝ) * (m : ℝ))) *
        (2 * (n : ℝ) * (Nat.choose n (k + 1) : ℝ))⁻¹ * 2 =
        (Nat.choose n k : ℝ)⁻¹ * (m : ℝ)⁻¹ * (m : ℝ)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
      have hch0 : (Nat.choose n (k + 1) : ℝ) ≠ 0 := ne_of_gt hchoose_pos
      have hchk0 : (Nat.choose n k : ℝ) ≠ 0 := ne_of_gt hchoose_k_pos
      field_simp [hn0, hm0, hk10, hch0, hchk0]
      nlinarith [hchoose_rel]
    calc ((n : ℝ) / (((k + 1 : ℕ) : ℝ) * (m : ℝ))) *
          ((2 * (n : ℝ) * (Nat.choose n (k + 1) : ℝ))⁻¹ *
            ∑ A : Slice n k, ∑ B : Slice n k,
              (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                (2 * ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
                  f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
                    (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                      (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0)))
        = (((n : ℝ) / (((k + 1 : ℕ) : ℝ) * (m : ℝ))) *
            (2 * (n : ℝ) * (Nat.choose n (k + 1) : ℝ))⁻¹ * 2) *
          ∑ A : Slice n k, ∑ B : Slice n k,
            (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
              ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
                f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
                  (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                    (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) := by
            rw [← mul_assoc]
            have hpull : ∑ A : Slice n k, ∑ B : Slice n k,
                (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                  (2 * ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
                    f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
                      (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                        (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0)) =
                2 * ∑ A : Slice n k, ∑ B : Slice n k,
                  (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                    ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
                      f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
                        (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                          (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by ring
            rw [hpull]; ring
      _ = ∑ A : Slice n k, (Nat.choose n k : ℝ)⁻¹ *
          ∑ B : Slice n k, (sliceGen n k (by omega)).heatKernel t A B *
            ((m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2) *
              ∑ y : CoAlphabet B, (bCoeff h2k t A B / (m : ℝ)) *
                (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                  (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) *
                g (insertSlice B y.1 y.2)) := by
            rw [hcoeff, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            have hA : (Nat.choose n k : ℝ)⁻¹ * (m : ℝ)⁻¹ * (m : ℝ)⁻¹ *
                ∑ B : Slice n k, (sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                  ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
                    f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
                      (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                        (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0) =
                (Nat.choose n k : ℝ)⁻¹ * ∑ B : Slice n k,
                  (m : ℝ)⁻¹ * (m : ℝ)⁻¹ * ((sliceGen n k (by omega)).heatKernel t A B * bCoeff h2k t A B *
                    ∑ x : CoAlphabet A, ∑ y : CoAlphabet B,
                      f (insertSlice A x.1 x.2) * g (insertSlice B y.1 y.2) *
                        (if x.1 ∉ B.1 ∧ y.1 ∉ A.1 then
                          (if x.1 = y.1 then ((Finset.univ \ (A.1 ∪ B.1)).card : ℝ) else 0) - 1 else 0)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun B _ => by ring
            rw [hA]
            congr 1; refine Finset.sum_congr rfl fun B _ => ?_
            conv_lhs => rw [← mul_assoc, Finset.mul_sum]
            conv_rhs => rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            conv_lhs => rw [Finset.mul_sum]
            conv_rhs => rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
  -- Expand the base term ⟨U f, P_{k,t} (U g)⟩!
  have hbase_eq : (sliceLaw n k (by omega)).inner (upAvg f) ((sliceGen n k (by omega)).heatOp t (upAvg g)) =
      (sliceLaw n k (by omega)).expect (fun A =>
        ∑ B : Slice n k, (sliceGen n k (by omega)).heatKernel t A B *
          ((m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2) *
            ∑ y : CoAlphabet B, (m : ℝ)⁻¹ * g (insertSlice B y.1 y.2))) := by
    unfold Law.inner Law.expect RevGenerator.heatOp RevGenerator.heatKernel upAvg
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    conv_lhs => rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by dsimp only [m]; ring
  have htotal : (sliceLaw n (k + 1) (by omega)).inner f ((sliceGen n (k + 1) (by omega)).heatOp t g) =
      (sliceLaw n k (by omega)).inner (upAvg f) ((sliceGen n k (by omega)).heatOp t (upAvg g)) +
        ((n : ℝ) / (((k + 1 : ℕ) : ℝ) * (m : ℝ))) *
          (sliceGen n (k + 1) (by omega)).dirichlet f ((sliceGen n (k + 1) (by omega)).heatOp t g) := by
    linarith
  rw [htotal, hbase_eq, hdir_eq]
  unfold Law.expect Law.inner coLaw Law.uniform condTransMat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← mul_add]
  congr 1
  simp only [card_coAlphabet, Matrix.mulVec, dotProduct, Matrix.of_apply]
  change (m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2) * ∑ y : CoAlphabet B, (m : ℝ)⁻¹ * g (insertSlice B y.1 y.2) +
      (m : ℝ)⁻¹ * ∑ x : CoAlphabet A, f (insertSlice A x.1 x.2) * ∑ y : CoAlphabet B, _ =
    ∑ x : CoAlphabet A, (m : ℝ)⁻¹ * (f (insertSlice A x.1 x.2) * ∑ y : CoAlphabet B, _ * g (insertSlice B y.1 y.2))
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by ring

end LemmaSix

section SpectralGapAndRankOne

/-- Coordinate indicator `1_{i ∈ S}` on `Slice n k`. -/
def coordInd (n k : ℕ) (i : Fin n) (S : Slice n k) : ℝ :=
  if i ∈ S.1 then 1 else 0

/-- Expectation of `coordInd n k i` under `sliceLaw n k` equals `k / n`. -/
theorem sliceLaw_expect_indicator (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (i : Fin n) :
    (sliceLaw n k hk).expect (coordInd n k i) = (k : ℝ) / (n : ℝ) := by
  have hsame : ∀ j : Fin n, (sliceLaw n k hk).expect (coordInd n k j) =
      (sliceLaw n k hk).expect (coordInd n k i) := by
    intro j
    unfold Law.expect sliceLaw Law.uniform
    refine Finset.sum_bij (fun S _ => swapSlice i j S) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ _ S₂ _ h
      have := congrArg (swapSlice i j) h
      simpa [swapSlice_invol] using this
    · intro S _; exact ⟨swapSlice i j S, Finset.mem_univ _, swapSlice_invol i j S⟩
    · intro S _
      congr 1
      simp only [coordInd, mem_swapSlice, Equiv.swap_apply_left]
  have hsum : ∑ j : Fin n, (sliceLaw n k hk).expect (coordInd n k j) = (k : ℝ) := by
    unfold Law.expect
    rw [Finset.sum_comm]
    have hinner : ∀ S : Slice n k, ∑ j : Fin n, (sliceLaw n k hk).prob S * coordInd n k j S =
        (sliceLaw n k hk).prob S * (k : ℝ) := by
      intro S
      rw [← Finset.mul_sum]
      congr 1
      simp only [coordInd, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, S.2]
    simp_rw [hinner, ← Finset.sum_mul, (sliceLaw n k hk).sum_one, one_mul]
  simp_rw [hsame] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [eq_div_iff hn0]
  linarith

/-- Centered coordinate indicator is a `1`-eigenfunction of `L_k`:
`L_k (1_{i ∈ ·} - k/n) = 1_{i ∈ ·} - k/n`. -/
theorem sliceGen_indicator_eigen (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (i : Fin n) :
    sliceGenMat n k *ᵥ (fun S => coordInd n k i S - (k : ℝ) / (n : ℝ)) =
      fun S => coordInd n k i S - (k : ℝ) / (n : ℝ) := by
  ext S
  rw [sliceGenMat_mulVec_exchange]
  have hsub : ∀ x y : Fin n, (coordInd n k i S - (k : ℝ) / (n : ℝ)) -
      (coordInd n k i (swapSlice x y S) - (k : ℝ) / (n : ℝ)) =
      coordInd n k i S - coordInd n k i (swapSlice x y S) := fun _ _ => by ring
  simp_rw [hsub]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  by_cases hi : i ∈ S.1
  · have hsum : ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
        (coordInd n k i S - coordInd n k i (swapSlice x y S)) = ((n - k : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single i]
      · have hterm : ∀ y ∈ Finset.univ \ S.1,
            coordInd n k i S - coordInd n k i (swapSlice i y S) = 1 := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          have hne : i ≠ y := fun h => hy.2 (h ▸ hi)
          have hnot : i ∉ (swapSlice i y S).1 := by
            rw [swapSlice_eq_insert_erase hi hy.2]; simp [hne]
          simp [coordInd, hi, hnot]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ S.1), Finset.card_univ,
          Fintype.card_fin, S.2, nsmul_eq_mul, mul_one]
      · intro x hx hxi
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_sdiff] at hy
        have hin : i ∈ (swapSlice x y S).1 := by
          rw [swapSlice_eq_insert_erase hx hy.2]; simp [hxi.symm, hi]
        simp [coordInd, hi, hin]
      · intro h; exact absurd hi h
    rw [hsum, Nat.cast_sub hk]
    simp only [coordInd, hi, ↓reduceIte]
    field_simp [hn0]
  · have hsum : ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
        (coordInd n k i S - coordInd n k i (swapSlice x y S)) = -(k : ℝ) := by
      have hinner : ∀ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
          (coordInd n k i S - coordInd n k i (swapSlice x y S)) = -1 := by
        intro x hx
        rw [Finset.sum_eq_single i]
        · have hin : i ∈ (swapSlice x i S).1 := by
            rw [swapSlice_eq_insert_erase hx hi]; simp
          simp [coordInd, hi, hin]
        · intro y hy hyi
          rw [Finset.mem_sdiff] at hy
          have hnot : i ∉ (swapSlice x y S).1 := by
            rw [swapSlice_eq_insert_erase hx hy.2]; simp [hyi.symm, hi]
          simp [coordInd, hi, hnot]
        · intro h; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩) h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, S.2, nsmul_eq_mul]
      ring
    rw [hsum]
    simp only [coordInd, hi, ↓reduceIte]
    field_simp [hn0]; ring

/-- Explicit heat-semigroup action on affine functions of a coordinate indicator:
`P_{k,t} (a * 1_{i ∈ ·} + b) = a * (k/n + e^{-t} (1_{i ∈ ·} - k/n)) + b`. -/
theorem sliceGen_indicator_heatOp (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (i : Fin n)
    (a b t : ℝ) :
    (sliceGen n k hk).heatOp t (fun S => a * coordInd n k i S + b) =
      fun S => a * ((k : ℝ) / (n : ℝ) + Real.exp (-t) * (coordInd n k i S - (k : ℝ) / (n : ℝ))) + b := by
  let v : Slice n k → ℝ := fun S => coordInd n k i S - (k : ℝ) / (n : ℝ)
  have hv_heat : (sliceGen n k hk).heatOp t v = Real.exp (-t) • v := by
    let Φ : (Fin 1 → ℝ) →ₗ[ℝ] (Slice n k → ℝ) :=
      { toFun := fun c => c 0 • v
        map_add' := fun c₁ c₂ => by ext S; simp [add_mul]
        map_smul' := fun r c => by ext S; simp [mul_assoc] }
    have hint : ∀ c, Φ ((((-t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ c)) =
        ((-t) • sliceGenMat n k) *ᵥ (Φ c) := by
      intro c
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
      rw [Matrix.mulVec_smul, sliceGen_indicator_eigen n k hn hk i]
      ext S; simp; ring
    have h := matExp_mulVec_intertwine Φ ((-t) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((-t) • sliceGenMat n k) hint (fun _ => (1 : ℝ))
    rw [matExp_smul_one] at h
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, mul_one, one_smul] at h
    exact h.symm
  have hdecomp : (fun S => a * coordInd n k i S + b) =
      a • v + fun _ => a * ((k : ℝ) / (n : ℝ)) + b := by
    ext S; simp [v]; ring
  rw [hdecomp]
  have hadd : (sliceGen n k hk).heatOp t (a • v + fun _ => a * ((k : ℝ) / (n : ℝ)) + b) =
      a • (sliceGen n k hk).heatOp t v +
        (sliceGen n k hk).heatOp t (fun _ => a * ((k : ℝ) / (n : ℝ)) + b) := by
    simp only [RevGenerator.heatOp, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hadd, hv_heat, (sliceGen n k hk).heatOp_const]
  ext S; simp [v]; ring

/-- Symmetry of `sliceGenMat n k`. -/
theorem sliceGenMat_isHermitian (n k : ℕ) (hk : k ≤ n) :
    (sliceGenMat n k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext S T
  simp only [Matrix.transpose_apply]
  have hrev := (sliceGen n k hk).reversible T S
  have hpS : (sliceLaw n k hk).prob S = (Fintype.card (Slice n k) : ℝ)⁻¹ := rfl
  have hpT : (sliceLaw n k hk).prob T = (Fintype.card (Slice n k) : ℝ)⁻¹ := rfl
  have hcard_pos : (0 : ℝ) < Fintype.card (Slice n k) := by
    rw [card_slice]; exact Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hinv_ne : (Fintype.card (Slice n k) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hcard_pos)
  simp only [sliceGen, hpS, hpT] at hrev
  exact mul_left_cancel₀ hinv_ne hrev

/-- Helper: any nonconstant eigenvector of `L_{k' + 1}` has eigenvalue at least `1`. -/
private lemma sliceGen_eigval_ge_one (n k' : ℕ) (hk' : k' + 2 ≤ n) (μval : ℝ)
    (w : Slice n (k' + 1) → ℝ) (hw : sliceGenMat n (k' + 1) *ᵥ w = μval • w)
    (hnc : ∃ S T : Slice n (k' + 1), w S ≠ w T) :
    1 ≤ μval := by
  have hn_pos : 0 < n := by omega
  rcases hnc with ⟨S₀, T₀, hne_val⟩
  have hadj : ∃ S : Slice n (k' + 1), ∃ u ∈ S.1, ∃ v ∈ Finset.univ \ S.1,
      w S ≠ w (swapSlice u v S) := by
    by_contra hno
    push Not at hno
    have hind : ∀ d : ℕ, ∀ S T : Slice n (k' + 1), (S.1 \ T.1).card = d → w S = w T := by
      intro d
      induction d with
      | zero =>
        intro S T hd
        have hsub : S.1 ⊆ T.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
        have heq : S = T := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2]))
        rw [heq]
      | succ d ih =>
        intro S T hd
        have h1 : (S.1 \ T.1).Nonempty := Finset.card_pos.mp (by omega)
        have h2 : (T.1 \ S.1).Nonempty := by
          have hc1 := Finset.card_sdiff_add_card_inter S.1 T.1
          have hc2 := Finset.card_sdiff_add_card_inter T.1 S.1
          rw [Finset.inter_comm] at hc2
          rw [S.2] at hc1; rw [T.2] at hc2
          exact Finset.card_pos.mp (by omega)
        rcases h1 with ⟨u, hu⟩
        rcases h2 with ⟨v, hv⟩
        rw [Finset.mem_sdiff] at hu hv
        have hstep := hno S u hu.1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv.2⟩)
        rw [hstep]
        apply ih (swapSlice u v S) T
        have hsdiff : (swapSlice u v S).1 \ T.1 = (S.1 \ T.1).erase u := by
          rw [swapSlice_eq_insert_erase hu.1 hv.2]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hzu, hzS⟩, hzT⟩
            · exact absurd hv.1 hzT
            · exact ⟨hzu, hzS, hzT⟩
          · rintro ⟨hzu, hzS, hzT⟩
            exact ⟨Or.inr ⟨hzu, hzS⟩, hzT⟩
        rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu), hd]
        omega
    exact hne_val (hind (S₀.1 \ T₀.1).card S₀ T₀ rfl)
  rcases hadj with ⟨S, u, huS, v, hvS, hdiff⟩
  rw [Finset.mem_sdiff] at hvS
  have huv : u ≠ v := fun h => hvS.2 (h ▸ huS)
  have hgrad_ne : gradOp u v w ⟨eraseSlice S u huS, by simp [eraseSlice, hvS.2]⟩ ≠ 0 := by
    have h1 : insertSlice (eraseSlice S u huS) u (by simp [eraseSlice]) = S := by
      apply Subtype.ext; simp [insertSlice, eraseSlice, Finset.insert_erase huS]
    have h2 : insertSlice (eraseSlice S u huS) v (by simp [eraseSlice, hvS.2]) = swapSlice u v S := by
      apply Subtype.ext; simp [insertSlice, eraseSlice, swapSlice_eq_insert_erase huS hvS.2]
    simp only [gradOp, h1, h2]
    exact sub_ne_zero.mpr hdiff
  have hint := gradOp_intertwine_gen n k' hn_pos huv w
  rw [hw] at hint
  have hgrad_smul : gradOp u v (μval • w) = μval • gradOp u v w := by
    ext A; simp [gradOp]; ring
  rw [hgrad_smul] at hint
  let ψ := gradOp u v w
  let μA := avoidSliceLaw n k' huv hk'
  have hnorm_pos : 0 < μA.inner ψ ψ := by
    unfold Law.inner Law.expect
    refine Finset.sum_pos' (fun A _ => mul_nonneg (μA.nonneg A) (mul_self_nonneg (ψ A))) ?_
    refine ⟨⟨eraseSlice S u huS, by simp [eraseSlice, hvS.2]⟩, Finset.mem_univ _, ?_⟩
    exact mul_pos (μA.pos _) (mul_self_pos.mpr hgrad_ne)
  have hdir_nn : 0 ≤ (sliceGenAvoid n k' huv hk').dirichlet ψ ψ :=
    (sliceGenAvoid n k' huv hk').dirichlet_self_nonneg ψ
  have hinner_eq : μval * μA.inner ψ ψ = μA.inner ψ ψ +
      (sliceGenAvoid n k' huv hk').dirichlet ψ ψ := by
    have h1 : μA.inner ψ (μval • ψ) = μval * μA.inner ψ ψ := by
      unfold Law.inner Law.expect; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by simp; ring
    have h2 : μA.inner ψ (((1 + sliceGenAvoidMat n k' u v) *ᵥ ψ)) =
        μA.inner ψ ψ + (sliceGenAvoid n k' huv hk').dirichlet ψ ψ := by
      unfold RevGenerator.dirichlet Law.inner Law.expect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [sliceGenAvoid, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
      ring
    rw [← h1, ← h2]
    exact congrArg (μA.inner ψ) hint
  nlinarith

/-- Spectral gap of the transposition walk on `Ω_{n,k}` is at least `1`:
`Var(f) ≤ ⟨f, L_k f⟩` for all `0 ≤ k ≤ n` and `f : Slice n k → ℝ`. -/
theorem sliceGen_poincare (n k : ℕ) (hk : k ≤ n) (f : Slice n k → ℝ) :
    variance (sliceLaw n k hk) f ≤ (sliceGen n k hk).dirichlet f f := by
  by_cases hk0 : k = 0 ∨ k = n
  · -- Subsingleton slice: variance is 0 ≤ dirichlet!
    have hsub : Subsingleton (Slice n k) := by
      constructor; intro S T
      apply Subtype.ext
      rcases hk0 with rfl | rfl
      · rw [Finset.card_eq_zero.mp S.2, Finset.card_eq_zero.mp T.2]
      · have hS : S.1 = Finset.univ := Finset.eq_univ_of_card S.1 (by rw [S.2, Fintype.card_fin])
        have hT : T.1 = Finset.univ := Finset.eq_univ_of_card T.1 (by rw [T.2, Fintype.card_fin])
        rw [hS, hT]
    have hvar0 : variance (sliceLaw n k hk) f = 0 := by
      unfold variance Law.expect
      refine Finset.sum_eq_zero fun S _ => ?_
      have hmean : (∑ T : Slice n k, (sliceLaw n k hk).prob T * f T) = f S := by
        have hconst : ∀ T : Slice n k, f T = f S := fun T => congrArg f (Subsingleton.elim T S)
        simp_rw [hconst, ← Finset.sum_mul, (sliceLaw n k hk).sum_one, one_mul]
      dsimp only
      rw [hmean, sub_self, sq, mul_zero, mul_zero]
    rw [hvar0]
    exact (sliceGen n k hk).dirichlet_self_nonneg f
  · push Not at hk0
    cases k with
    | zero => exact absurd rfl hk0.1
    | succ k' =>
      have hk'_lt : k' + 2 ≤ n := by omega
      have hH := sliceGenMat_isHermitian n (k' + 1) hk
      let e := hH.eigenvectorBasis
      let μ := hH.eigenvalues
      let g : Slice n (k' + 1) → ℝ := fun S => f S - (sliceLaw n (k' + 1) hk).expect f
      have heig_dichot : ∀ i : Slice n (k' + 1), (∀ S T : Slice n (k' + 1), e i S = e i T) ∨ 1 ≤ μ i := by
        intro i
        by_cases hconst : ∀ S T : Slice n (k' + 1), e i S = e i T
        · exact Or.inl hconst
        · right
          push Not at hconst
          exact sliceGen_eigval_ge_one n k' hk'_lt (μ i) (fun X => e i X)
            (by simpa [e, μ] using hH.mulVec_eigenvectorBasis i) hconst
      set c : Slice n (k' + 1) → ℝ := fun i => ∑ S : Slice n (k' + 1), e i S * g S
      have hexpand : ∀ S : Slice n (k' + 1), g S = ∑ i : Slice n (k' + 1), c i * e i S := by
        have hg_eq := e.sum_repr' ((WithLp.equiv 2 (Slice n (k' + 1) → ℝ)).symm g)
        intro S
        have hS := congrArg (fun v : EuclideanSpace ℝ (Slice n (k' + 1)) => v.ofLp S) hg_eq
        change (∑ i : Slice n (k' + 1), (inner ℝ (e i) ((WithLp.equiv 2 (Slice n (k' + 1) → ℝ)).symm g) • e i)).ofLp S = g S at hS
        rw [← hS, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hinner : inner ℝ (e i) ((WithLp.equiv 2 (Slice n (k' + 1) → ℝ)).symm g) = c i := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, c, mul_comm]
        rw [hinner]
      have hL_g : ∀ S : Slice n (k' + 1), (sliceGenMat n (k' + 1) *ᵥ g) S =
          ∑ i : Slice n (k' + 1), (μ i * c i) * e i S := by
        have hg_vec : g = ∑ i : Slice n (k' + 1), c i • (fun S => e i S) := by
          ext S; simp [hexpand S]
        intro S
        rw [hg_vec, Matrix.mulVec_sum]
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul]
        have heig : sliceGenMat n (k' + 1) *ᵥ (fun X => e i X) = μ i • (fun X => e i X) := by
          simpa [e, μ] using hH.mulVec_eigenvectorBasis i
        rw [heig]
        simp; ring
      have hparseval_var : ∑ S : Slice n (k' + 1), (g S) ^ 2 = ∑ i : Slice n (k' + 1), (c i) ^ 2 := by
        have h1 : ∑ S : Slice n (k' + 1), (g S) ^ 2 =
            ∑ S : Slice n (k' + 1), g S * ∑ i : Slice n (k' + 1), c i * e i S :=
          Finset.sum_congr rfl fun S _ => by rw [sq, ← hexpand S]
        rw [h1]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∑ S : Slice n (k' + 1), g S * (c i * e i S) =
            c i * ∑ S : Slice n (k' + 1), e i S * g S := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
        rw [this, sq]
      have hparseval_dir : ∑ S : Slice n (k' + 1), g S * (sliceGenMat n (k' + 1) *ᵥ g) S =
          ∑ i : Slice n (k' + 1), μ i * (c i) ^ 2 := by
        have hstep : ∀ S : Slice n (k' + 1), g S * (sliceGenMat n (k' + 1) *ᵥ g) S =
            ∑ i : Slice n (k' + 1), g S * ((μ i * c i) * e i S) := fun S => by
          rw [hL_g S]; exact Finset.mul_sum _ _ _
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hterm : ∑ S : Slice n (k' + 1), g S * ((μ i * c i) * e i S) =
            (μ i * c i) * ∑ S : Slice n (k' + 1), e i S * g S := by
          rw [Finset.mul_sum (s := Finset.univ) (a := μ i * c i)]
          refine Finset.sum_congr rfl fun S _ => by ring
        rw [hterm, show (∑ S : Slice n (k' + 1), e i S * g S) = c i from rfl, sq]; ring
      have hdir_g : (sliceGen n (k' + 1) hk).dirichlet f f = (sliceGen n (k' + 1) hk).dirichlet g g := by
        rw [(sliceGen n (k' + 1) hk).dirichlet_eq_edge_sum, (sliceGen n (k' + 1) hk).dirichlet_eq_edge_sum]
        congr 1
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
        simp only [g]; ring
      rw [hdir_g]
      have hsum_g0 : ∑ S : Slice n (k' + 1), g S = 0 := by
        have hcard_pos : (0 : ℝ) < Fintype.card (Slice n (k' + 1)) := by
          rw [card_slice]; exact Nat.cast_pos.mpr (Nat.choose_pos hk)
        have hmean : (sliceLaw n (k' + 1) hk).expect f =
            (Fintype.card (Slice n (k' + 1)) : ℝ)⁻¹ * ∑ S : Slice n (k' + 1), f S := by
          unfold Law.expect sliceLaw Law.uniform; rw [← Finset.mul_sum]
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmean]
        rw [mul_inv_cancel_left₀ (ne_of_gt hcard_pos)]
        ring
      have hterm_le : ∀ i : Slice n (k' + 1), (c i) ^ 2 ≤ μ i * (c i) ^ 2 := by
        intro i
        rcases heig_dichot i with hconst | hge1
        · have hci0 : c i = 0 := by
            rcases (sliceLaw n (k' + 1) hk).nonempty with ⟨S₀⟩
            have hrew : ∀ S : Slice n (k' + 1), e i S * g S = e i S₀ * g S := fun S => by rw [hconst S S₀]
            rw [show c i = ∑ S, e i S * g S from rfl, Finset.sum_congr rfl fun S _ => hrew S,
              ← Finset.mul_sum, hsum_g0, mul_zero]
          rw [hci0]; simp
        · nlinarith [sq_nonneg (c i)]
      have hsum_le : ∑ i : Slice n (k' + 1), (c i) ^ 2 ≤ ∑ i : Slice n (k' + 1), μ i * (c i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm_le i
      have hLHS : variance (sliceLaw n (k' + 1) hk) f =
          (Fintype.card (Slice n (k' + 1)) : ℝ)⁻¹ * ∑ S : Slice n (k' + 1), (g S) ^ 2 := by
        unfold variance Law.expect sliceLaw Law.uniform
        rw [← Finset.mul_sum]
        rfl
      have hRHS : (sliceGen n (k' + 1) hk).dirichlet g g =
          (Fintype.card (Slice n (k' + 1)) : ℝ)⁻¹ *
            ∑ S : Slice n (k' + 1), g S * (sliceGenMat n (k' + 1) *ᵥ g) S := by
        unfold RevGenerator.dirichlet Law.inner Law.expect sliceLaw Law.uniform
        simp only [sliceGen]
        rw [← Finset.mul_sum]
      have hcard_nn : (0 : ℝ) ≤ (Fintype.card (Slice n (k' + 1)) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      rw [hLHS, hRHS, hparseval_var, hparseval_dir]
      exact mul_le_mul_of_nonneg_left hsum_le hcard_nn

/-- Canonical bijection `Fin n ≃ Slice n 1` sending `i` to `{i}`. -/
noncomputable def sliceOneEquiv (n : ℕ) : Fin n ≃ Slice n 1 where
  toFun i := ⟨{i}, Finset.card_singleton i⟩
  invFun S := (Finset.card_eq_one.mp S.2).choose
  left_inv i := Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm
  right_inv S := Subtype.ext (Finset.card_eq_one.mp S.2).choose_spec.symm

/-- For `k = 1`, `sliceGen n 1` is isomorphic to the uniform independent resampling generator `I - Π`
on `Fin n`, so their reverse hypercontractivity times coincide identically. -/
theorem sliceGen_rank_one_time_eq {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (sliceGen n 1 hn).revHyperTime p q =
      (RevGenerator.resamplingGen (Law.uniform (Fin n))).revHyperTime p q := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e : Fin n ≃ Slice n 1 := sliceOneEquiv n
  have hmat : ∀ i j : Fin n,
      sliceGenMat n 1 (e i) (e j) = (RevGenerator.resamplingGen (Law.uniform (Fin n))).mat i j := by
    intro i j
    rw [sliceGenMat_apply]
    simp only [RevGenerator.resamplingGen, Matrix.of_apply, Law.uniform, Fintype.card_fin]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Nat.one_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hn0]
    · have hne : e j ≠ e i := fun h => hji (e.injective h)
      have hcard : ((e i).1 \ (e j).1).card = 1 := by
        have hsdiff : ({i} : Finset (Fin n)) \ {j} = {i} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact Ne.symm hji
        simp [e, sliceOneEquiv, hsdiff]
      simp [hne, Ne.symm hji, hcard]
  have hheat : ∀ (t : ℝ) (f : Fin n → ℝ) (i : Fin n),
      (sliceGen n 1 hn).heatOp t (f ∘ e.symm) (e i) =
        (RevGenerator.resamplingGen (Law.uniform (Fin n))).heatOp t f i := by
    intro t f i
    let Φ : (Fin n → ℝ) →ₗ[ℝ] (Slice n 1 → ℝ) :=
      { toFun := fun g => g ∘ e.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hint : ∀ g, Φ (((-t) • (RevGenerator.resamplingGen (Law.uniform (Fin n))).mat) *ᵥ g) =
        ((-t) • sliceGenMat n 1) *ᵥ (Φ g) := by
      intro g
      ext S
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hS : S = e (e.symm S) := (e.apply_symm_apply S).symm
      conv_rhs => rw [hS]
      simp only [Matrix.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
      rw [hmat]; ring
    have h := matExp_mulVec_intertwine Φ ((-t) • (RevGenerator.resamplingGen (Law.uniform (Fin n))).mat)
      ((-t) • sliceGenMat n 1) hint f
    have h2 := congrFun h (e i)
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Equiv.symm_apply_apply] at h2
    exact h2.symm
  have hmean_eq : ∀ (r : ℝ) (h : Slice n 1 → ℝ),
      powerMean (sliceLaw n 1 hn) r h = powerMean (Law.uniform (Fin n)) r (fun i => h (e i)) := by
    intro r h
    have hexp : ∀ φ : Slice n 1 → ℝ,
        (sliceLaw n 1 hn).expect φ = (Law.uniform (Fin n)).expect (fun i => φ (e i)) := by
      intro φ
      unfold Law.expect sliceLaw Law.uniform
      simp only [card_slice, Nat.choose_one_right, Fintype.card_fin]
      exact (Equiv.sum_comp e _).symm
    by_cases hr : r = 0
    · simp only [powerMean, hr, ↓reduceIte]; congr 1; exact hexp (fun S => Real.log (h S))
    · simp only [powerMean, hr, ↓reduceIte]; congr 1; exact hexp (fun S => (h S) ^ r)
  unfold RevGenerator.revHyperTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl, hbound⟩
    refine ⟨s, hs, rfl, fun f hf => ?_⟩
    have hf' : ∀ S, 0 < (f ∘ e.symm) S := fun S => hf (e.symm S)
    have h1 := hbound (f ∘ e.symm) hf'
    rw [hmean_eq p, hmean_eq q] at h1
    have hp : (fun i => (f ∘ e.symm) (e i)) = f := by ext i; simp
    have hq : (fun i => (sliceGen n 1 hn).heatOp s (f ∘ e.symm) (e i)) =
        (RevGenerator.resamplingGen (Law.uniform (Fin n))).heatOp s f := by
      ext i; exact hheat s f i
    rwa [hp, hq] at h1
  · rintro ⟨s, hs, rfl, hbound⟩
    refine ⟨s, hs, rfl, fun g hg => ?_⟩
    have h1 := hbound (fun i => g (e i)) (fun i => hg (e i))
    have hgeq : (fun i => g (e i)) ∘ e.symm = g := by ext S; simp
    rw [hmean_eq p, hmean_eq q]
    have hq : (fun i => (sliceGen n 1 hn).heatOp s g (e i)) =
        (RevGenerator.resamplingGen (Law.uniform (Fin n))).heatOp s (fun i => g (e i)) := by
      ext i; conv_lhs => rw [← hgeq]; exact hheat s (fun j => g (e j)) i
    rwa [hq]

end SpectralGapAndRankOne

end SliceRevHyper
