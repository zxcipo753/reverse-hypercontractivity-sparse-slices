module

public import SliceRevHyper.Markov

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

section SliceDef

/-- Half rank implies that the slice exists. -/
lemma rankLE {n k : ℕ} (h : 2 * k ≤ n) : k ≤ n :=
  (Nat.le_add_right k k).trans ((two_mul k).symm.le.trans h)

/-- The next rank also exists under the extension hypothesis. -/
lemma nextRankLE {n k : ℕ} (h : 2 * k + 2 ≤ n) : k + 1 ≤ n :=
  rankLE (k := k + 1) h

/-- The lower rank fits inside the alphabet after deleting two labels. -/
lemma deletedRankLE {n k : ℕ} (h : 2 * k + 2 ≤ n) : k + 2 ≤ n :=
  (add_le_add (rankLE (k := k) (le_refl (2 * k))) (le_refl 2)).trans h

/-- The slice `Ω_{n,k} = {S ⊆ Fin n : |S| = k}`. -/
abbrev Slice (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- Slices of size `k` avoiding two distinct labels `u, v`. -/
abbrev AvoidSlice (n k : ℕ) (u v : Fin n) := {S : Slice n k // u ∉ S.1 ∧ v ∉ S.1}

/-- The complement alphabet `D_A = [n] \ A`. -/
abbrev CoAlphabet {n k : ℕ} (A : Slice n k) := {x : Fin n // x ∉ A.1}

theorem card_slice (n k : ℕ) : Fintype.card (Slice n k) = Nat.choose n k := by
  have h1 : Fintype.card (Slice n k) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem slice_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (Slice n k) := by
  have hcard : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  rcases Finset.exists_subset_card_eq hcard with ⟨S, _, hScard⟩
  exact ⟨⟨S, hScard⟩⟩

theorem avoidSlice_nonempty {n k : ℕ} {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) :
    Nonempty (AvoidSlice n k u v) := by
  let U : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hUcard : U.card = n - 2 := by
    have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq (show k ≤ U.card by omega) with ⟨S, hSU, hScard⟩
  refine ⟨⟨⟨S, hScard⟩, ?_, ?_⟩⟩
  · intro hu
    have := hSU hu
    simp [U] at this
  · intro hv
    have := hSU hv
    simp [U] at this

theorem card_coAlphabet {n k : ℕ} (A : Slice n k) :
    Fintype.card (CoAlphabet A) = n - k := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : Fin n => x ∉ A.1) = Finset.univ \ A.1 := by
    ext x; simp
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ A.1), Finset.card_univ, Fintype.card_fin, A.2]

theorem coAlphabet_nonempty {n k : ℕ} (A : Slice n k) (hk : k < n) :
    Nonempty (CoAlphabet A) := by
  have hcard : 0 < Fintype.card (CoAlphabet A) := by rw [card_coAlphabet]; omega
  exact Fintype.card_pos_iff.mp hcard

/-- Uniform probability law on `Ω_{n,k}`. -/
noncomputable def sliceLaw (n k : ℕ) (hk : k ≤ n) : Law (Slice n k) :=
  @Law.uniform (Slice n k) inferInstance (slice_nonempty hk)

/-- Uniform probability law on `Ω_{n,k}^{(-uv)}`. -/
noncomputable def avoidSliceLaw (n k : ℕ) {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) :
    Law (AvoidSlice n k u v) :=
  @Law.uniform (AvoidSlice n k u v) inferInstance (avoidSlice_nonempty huv hk)

/-- Uniform probability law on `D_A = [n] \ A`. -/
noncomputable def coLaw {n k : ℕ} (A : Slice n k) (hk : k < n) : Law (CoAlphabet A) :=
  @Law.uniform (CoAlphabet A) inferInstance (coAlphabet_nonempty A hk)

/-- A permutation preserves the rank. -/
theorem permSlice_card {n k : ℕ} (σ : Equiv.Perm (Fin n)) (S : Slice n k) :
    (S.1.map σ.toEmbedding).card = k := by simp [S.2]

/-- Action of a permutation `σ` of `Fin n` on `Ω_{n,k}`. -/
def permSlice {n k : ℕ} (σ : Equiv.Perm (Fin n)) (S : Slice n k) : Slice n k :=
  ⟨S.1.map σ.toEmbedding, permSlice_card σ S⟩

/-- Action of a transposition `(x y)` on `Ω_{n,k}`. -/
def swapSlice {n k : ℕ} (x y : Fin n) (S : Slice n k) : Slice n k :=
  permSlice (Equiv.swap x y) S

theorem permSlice_one {n k : ℕ} (S : Slice n k) : permSlice 1 S = S := by
  apply Subtype.ext; ext z; simp [permSlice, Equiv.Perm.one_def]

theorem permSlice_mul {n k : ℕ} (σ τ : Equiv.Perm (Fin n)) (S : Slice n k) :
    permSlice (σ * τ) S = permSlice σ (permSlice τ S) := by
  apply Subtype.ext; ext z
  simp only [permSlice, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨τ w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩

theorem swapSlice_comm {n k : ℕ} (x y : Fin n) (S : Slice n k) :
    swapSlice x y S = swapSlice y x S := by
  simp [swapSlice, Equiv.swap_comm]

theorem swapSlice_self {n k : ℕ} (x : Fin n) (S : Slice n k) :
    swapSlice x x S = S := by
  apply Subtype.ext; ext z; simp [swapSlice, permSlice]

theorem swapSlice_invol {n k : ℕ} (x y : Fin n) (S : Slice n k) :
    swapSlice x y (swapSlice x y S) = S := by
  rw [swapSlice, swapSlice, ← permSlice_mul, Equiv.swap_mul_self, permSlice_one]

theorem mem_swapSlice {n k : ℕ} (x y z : Fin n) (S : Slice n k) :
    z ∈ (swapSlice x y S).1 ↔ Equiv.swap x y z ∈ S.1 := by
  simp only [swapSlice, permSlice, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, hw, rfl⟩; simpa using hw
  · intro h; exact ⟨Equiv.swap x y z, h, by simp⟩

theorem swapSlice_eq_self_of_mem {n k : ℕ} {x y : Fin n} {S : Slice n k}
    (hx : x ∈ S.1) (hy : y ∈ S.1) : swapSlice x y S = S := by
  apply Subtype.ext; ext z
  rw [mem_swapSlice]
  by_cases hzx : z = x
  · subst hzx; simp [hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hx, hy]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

theorem swapSlice_eq_self_of_not_mem {n k : ℕ} {x y : Fin n} {S : Slice n k}
    (hx : x ∉ S.1) (hy : y ∉ S.1) : swapSlice x y S = S := by
  apply Subtype.ext; ext z
  rw [mem_swapSlice]
  by_cases hzx : z = x
  · subst hzx; simp [hx, hy]
  · by_cases hzy : z = y
    · subst hzy; simp [hx, hy]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]

theorem swapSlice_eq_insert_erase {n k : ℕ} {x y : Fin n} {S : Slice n k}
    (hx : x ∈ S.1) (hy : y ∉ S.1) :
    (swapSlice x y S).1 = insert y (S.1.erase x) := by
  ext z
  rw [mem_swapSlice, Finset.mem_insert, Finset.mem_erase]
  by_cases hzy : z = y
  · subst hzy; simp [hx]
  · by_cases hzx : z = x
    · subst hzx; simp [hy, hzy]
    · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx, hzy]

/-- Insert an element `x ∉ A` into `A ∈ Ω_{n,k}` to get `A ∪ {x} ∈ Ω_{n,k+1}`. -/
def insertSlice {n k : ℕ} (A : Slice n k) (x : Fin n) (hx : x ∉ A.1) : Slice n (k + 1) :=
  ⟨insert x A.1, (Finset.card_insert_of_notMem hx).trans (congrArg Nat.succ A.2)⟩

/-- Erase an element `x ∈ S` from `S ∈ Ω_{n,k+1}` to get `S \ {x} ∈ Ω_{n,k}`. -/
def eraseSlice {n k : ℕ} (S : Slice n (k + 1)) (x : Fin n) (hx : x ∈ S.1) : Slice n k :=
  ⟨S.1.erase x, (Finset.card_erase_of_mem hx).trans (congrArg (fun m : ℕ => m - 1) S.2)⟩

/-- Generator matrix `L_k = (1/n) ∑_{x < y} (I - S_{xy})` on `Ω_{n,k}`. -/
noncomputable def sliceGenMat (n k : ℕ) : Matrix (Slice n k) (Slice n k) ℝ :=
  ((n : ℝ)⁻¹) • ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    (1 - Matrix.of fun S T : Slice n k => if T = swapSlice p.1 p.2 S then (1 : ℝ) else 0)

/-- Deleted-pair generator matrix `L_k^{(-uv)}` on `AvoidSlice n k u v` (denominator still `n`). -/
noncomputable def sliceGenAvoidMat (n k : ℕ) (u v : Fin n) :
    Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ :=
  ((n : ℝ)⁻¹) • ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v),
    (1 - Matrix.of fun S T : AvoidSlice n k u v =>
      if T.1 = swapSlice p.1 p.2 S.1 then (1 : ℝ) else 0)

theorem sliceGenMat_mulVec (n k : ℕ) (f : Slice n k → ℝ) (S : Slice n k) :
    (sliceGenMat n k *ᵥ f) S =
      (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (f S - f (swapSlice p.1 p.2 S)) := by
  simp only [sliceGenMat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']

/-- Symmetric double-sum formula: `(L_k f)(S) = (2n)⁻¹ ∑_x ∑_y (f S - f (S_{xy} S))`. -/
theorem sliceGenMat_mulVec_double (n k : ℕ) (f : Slice n k → ℝ) (S : Slice n k) :
    (sliceGenMat n k *ᵥ f) S =
      (2 * (n : ℝ))⁻¹ * ∑ x : Fin n, ∑ y : Fin n, (f S - f (swapSlice x y S)) := by
  rw [sliceGenMat_mulVec]
  have hsum : ∑ x : Fin n, ∑ y : Fin n, (f S - f (swapSlice x y S)) =
      2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (f S - f (swapSlice p.1 p.2 S)) := by
    rw [← Fintype.sum_prod_type']
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hdisj1 : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    have hdisj2 : Disjoint ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h <;> rw [hp2] at h <;> exact lt_irrefl _ h
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
        (f S - f (swapSlice p.1 p.2 S)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp only [Finset.mem_filter] at hp
        rw [hp.2, swapSlice_self, sub_self]
    have hsym : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
        (f S - f (swapSlice p.1 p.2 S)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (f S - f (swapSlice p.1 p.2 S)) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro p _; rw [swapSlice_comm]
    rw [hdiag, add_zero, hsym, ← two_mul]
  rw [hsum]
  ring

/-- Exchange-neighbor formula: `(L_k f)(S) = n⁻¹ ∑_{x ∈ S} ∑_{y ∉ S} (f S - f (S_{xy} S))`. -/
theorem sliceGenMat_mulVec_exchange (n k : ℕ) (f : Slice n k → ℝ) (S : Slice n k) :
    (sliceGenMat n k *ᵥ f) S =
      (n : ℝ)⁻¹ * ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1, (f S - f (swapSlice x y S)) := by
  rw [sliceGenMat_mulVec_double]
  have hsplit : ∑ x : Fin n, ∑ y : Fin n, (f S - f (swapSlice x y S)) =
      2 * ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1, (f S - f (swapSlice x y S)) := by
    have hinner : ∀ x : Fin n, ∑ y : Fin n, (f S - f (swapSlice x y S)) =
        (∑ y ∈ S.1, (f S - f (swapSlice x y S))) +
        (∑ y ∈ Finset.univ \ S.1, (f S - f (swapSlice x y S))) := fun x =>
      (Finset.sum_sdiff (Finset.subset_univ S.1)).symm.trans (add_comm _ _)
    simp_rw [hinner, Finset.sum_add_distrib]
    have houter : ∀ g : Fin n → ℝ, ∑ x : Fin n, g x =
        (∑ x ∈ S.1, g x) + (∑ x ∈ Finset.univ \ S.1, g x) := fun g =>
      (Finset.sum_sdiff (Finset.subset_univ S.1)).symm.trans (add_comm _ _)
    rw [houter (fun x => ∑ y ∈ S.1, (f S - f (swapSlice x y S))),
        houter (fun x => ∑ y ∈ Finset.univ \ S.1, (f S - f (swapSlice x y S)))]
    have h1 : ∑ x ∈ S.1, ∑ y ∈ S.1, (f S - f (swapSlice x y S)) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
        rw [swapSlice_eq_self_of_mem hx hy, sub_self]
    have h4 : ∑ x ∈ Finset.univ \ S.1, ∑ y ∈ Finset.univ \ S.1, (f S - f (swapSlice x y S)) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
        rw [Finset.mem_sdiff] at hx hy
        rw [swapSlice_eq_self_of_not_mem hx.2 hy.2, sub_self]
    have hswap : ∑ x ∈ Finset.univ \ S.1, ∑ y ∈ S.1, (f S - f (swapSlice x y S)) =
        ∑ y ∈ S.1, ∑ x ∈ Finset.univ \ S.1, (f S - f (swapSlice y x S)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
        rw [swapSlice_comm]
    rw [h1, h4, zero_add, add_zero, hswap, two_mul]
  rw [hsplit]
  ring

/-- Entrywise characterization of `sliceGenMat n k`. -/
theorem sliceGenMat_apply (n k : ℕ) (S T : Slice n k) :
    sliceGenMat n k S T =
      if T = S then ((k * (n - k) : ℕ) : ℝ) / (n : ℝ)
      else if (S.1 \ T.1).card = 1 then -(n : ℝ)⁻¹
      else 0 := by
  have hrow : sliceGenMat n k S T = (sliceGenMat n k *ᵥ (Pi.single T (1 : ℝ) : Slice n k → ℝ)) S := by
    simp [Matrix.mulVec_single]
  rw [hrow, sliceGenMat_mulVec_exchange]
  by_cases hTS : T = S
  · subst hTS
    simp only [↓reduceIte]
    have hsum : ∑ x ∈ T.1, ∑ y ∈ Finset.univ \ T.1,
        ((Pi.single T (1 : ℝ) : Slice n k → ℝ) T - (Pi.single T (1 : ℝ) : Slice n k → ℝ) (swapSlice x y T)) =
        ((k * (n - k) : ℕ) : ℝ) := by
      have hterm : ∀ x ∈ T.1, ∀ y ∈ Finset.univ \ T.1,
          (Pi.single T (1 : ℝ) : Slice n k → ℝ) T - (Pi.single T (1 : ℝ) : Slice n k → ℝ) (swapSlice x y T) = 1 := by
        intro x hx y hy
        rw [Finset.mem_sdiff] at hy
        have hne : swapSlice x y T ≠ T := by
          intro heq
          have hyin : y ∈ (swapSlice x y T).1 := by
            rw [swapSlice_eq_insert_erase hx hy.2]; exact Finset.mem_insert_self y _
          rw [heq] at hyin
          exact hy.2 hyin
        simp [hne]
      calc ∑ x ∈ T.1, ∑ y ∈ Finset.univ \ T.1,
              ((Pi.single T (1 : ℝ) : Slice n k → ℝ) T - (Pi.single T (1 : ℝ) : Slice n k → ℝ) (swapSlice x y T))
          = ∑ x ∈ T.1, ∑ _y ∈ Finset.univ \ T.1, (1 : ℝ) :=
              Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
        _ = (T.1.card : ℝ) * ((Finset.univ \ T.1).card : ℝ) := by simp
        _ = ((k * (n - k) : ℕ) : ℝ) := by
            rw [T.2, Finset.card_sdiff_of_subset (Finset.subset_univ T.1), Finset.card_univ,
              Fintype.card_fin, T.2, Nat.cast_mul]
    rw [hsum, div_eq_inv_mul]
  · simp only [hTS, ↓reduceIte]
    have hPiS : (Pi.single T (1 : ℝ) : Slice n k → ℝ) S = 0 := by simp [Ne.symm hTS]
    simp_rw [hPiS, zero_sub, Finset.sum_neg_distrib, mul_neg]
    by_cases hdist : (S.1 \ T.1).card = 1
    · simp only [hdist, ↓reduceIte]
      have hTS_card : (T.1 \ S.1).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S.1 T.1
        have h2 := Finset.card_sdiff_add_card_inter T.1 S.1
        rw [Finset.inter_comm] at h2
        rw [S.2] at h1
        rw [T.2] at h2
        omega
      rcases Finset.card_eq_one.mp hdist with ⟨x0, hx0⟩
      rcases Finset.card_eq_one.mp hTS_card with ⟨y0, hy0⟩
      have hx0_mem : x0 ∈ S.1 ∧ x0 ∉ T.1 := Finset.mem_sdiff.mp (by rw [hx0]; simp)
      have hy0_mem : y0 ∈ T.1 ∧ y0 ∉ S.1 := Finset.mem_sdiff.mp (by rw [hy0]; simp)
      have hswap_eq : swapSlice x0 y0 S = T := by
        apply Subtype.ext
        rw [swapSlice_eq_insert_erase hx0_mem.1 hy0_mem.2]
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hzx, hzS⟩)
          · exact hy0_mem.1
          · by_contra hzT
            have : z ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hzS, hzT⟩
            rw [hx0, Finset.mem_singleton] at this
            exact hzx this
        · intro hzT
          by_cases hzy : z = y0
          · exact Or.inl hzy
          · right
            refine ⟨fun hzx => hx0_mem.2 (hzx ▸ hzT), ?_⟩
            by_contra hzS
            have : z ∈ T.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hzT, hzS⟩
            rw [hy0, Finset.mem_singleton] at this
            exact hzy this
      have hsum1 : ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
          (Pi.single T (1 : ℝ) : Slice n k → ℝ) (swapSlice x y S) = 1 := by
        rw [Finset.sum_eq_single x0]
        · rw [Finset.sum_eq_single y0]
          · simp [hswap_eq]
          · intro y hy hne
            rw [Finset.mem_sdiff] at hy
            have hneT : swapSlice x0 y S ≠ T := by
              intro heq
              have hyT : y ∈ T.1 := by
                rw [← heq, swapSlice_eq_insert_erase hx0_mem.1 hy.2]
                exact Finset.mem_insert_self y _
              have : y ∈ T.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hyT, hy.2⟩
              rw [hy0, Finset.mem_singleton] at this
              exact hne this
            simp [hneT]
          · intro hy0'; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y0, hy0_mem.2⟩) hy0'
        · intro x hx hne
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [Finset.mem_sdiff] at hy
          have hneT : swapSlice x y S ≠ T := by
            intro heq
            have hx_not_T : x ∉ T.1 := by
              rw [← heq, swapSlice_eq_insert_erase hx hy.2]
              simp [show x ≠ y from fun h => hy.2 (h ▸ hx)]
            have : x ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hx, hx_not_T⟩
            rw [hx0, Finset.mem_singleton] at this
            exact hne this
          simp [hneT]
        · intro hx0'; exact absurd hx0_mem.1 hx0'
      rw [hsum1, mul_one]
    · simp only [hdist, ↓reduceIte]
      have hsum0 : ∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
          (Pi.single T (1 : ℝ) : Slice n k → ℝ) (swapSlice x y S) = 0 := by
        refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_sdiff] at hy
        have hneT : swapSlice x y S ≠ T := by
          intro heq
          apply hdist
          have hsdiff : S.1 \ T.1 = {x} := by
            rw [← heq, swapSlice_eq_insert_erase hx hy.2]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ⟨hzS, hnot⟩
              push Not at hnot
              by_contra hzx
              exact absurd hzS (hnot.2 hzx)
            · rintro rfl
              exact ⟨hx, fun h => by
                rcases h with rfl | ⟨h1, _⟩
                · exact hy.2 hx
                · exact h1 rfl⟩
          rw [hsdiff, Finset.card_singleton]
        simp [hneT]
      rw [hsum0, mul_zero, neg_zero]

/-- The exchange matrix is reversible for the uniform slice law. -/
theorem sliceGen_valid (n k : ℕ) (hk : k ≤ n) :
    IsRevMatrix (sliceLaw n k hk) (sliceGenMat n k) := by
  unfold IsRevMatrix
  refine ⟨?_, ?_, ?_⟩
  · intro S T hST
    rw [sliceGenMat_apply]
    simp only [Ne.symm hST, ↓reduceIte]
    split_ifs
    · exact neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n))
    · exact le_refl 0
  · intro S
    have h := sliceGenMat_mulVec n k (fun _ => 1) S
    simpa [Matrix.mulVec, dotProduct] using h
  · intro S T
    have hprob : (sliceLaw n k hk).prob S = (sliceLaw n k hk).prob T := by
      simp [sliceLaw, Law.uniform]
    rw [hprob]
    congr 1
    rw [sliceGenMat_apply, sliceGenMat_apply]
    by_cases hST : T = S
    · subst hST; simp
    · have hTS : S ≠ T := Ne.symm hST
      simp only [hST, hTS, ↓reduceIte]
      have hcard_eq : (S.1 \ T.1).card = (T.1 \ S.1).card := by
        have h1 := Finset.card_sdiff_add_card_inter S.1 T.1
        have h2 := Finset.card_sdiff_add_card_inter T.1 S.1
        rw [Finset.inter_comm] at h2
        rw [S.2] at h1; rw [T.2] at h2
        omega
      rw [hcard_eq]

/-- The slice exchange generator `L_k` as a `RevGenerator` for `sliceLaw n k`. -/
noncomputable def sliceGen (n k : ℕ) (hk : k ≤ n) : RevGenerator (sliceLaw n k hk) :=
  ⟨sliceGenMat n k, (sliceGen_valid n k hk).1, (sliceGen_valid n k hk).2.1, (sliceGen_valid n k hk).2.2⟩

theorem sliceGenMat_isSymm (n k : ℕ) : (sliceGenMat n k)ᵀ = sliceGenMat n k := by
  ext S T
  rw [Matrix.transpose_apply, sliceGenMat_apply, sliceGenMat_apply]
  by_cases hST : S = T
  · subst hST; simp
  · have hTS : T ≠ S := Ne.symm hST
    simp only [hST, hTS, ↓reduceIte]
    have hcard_eq : (T.1 \ S.1).card = (S.1 \ T.1).card := by
      have h1 := Finset.card_sdiff_add_card_inter S.1 T.1
      have h2 := Finset.card_sdiff_add_card_inter T.1 S.1
      rw [Finset.inter_comm] at h2
      rw [S.2] at h1; rw [T.2] at h2
      omega
    rw [hcard_eq]

lemma swapAvoid_mem {n k : ℕ} {u v x y : Fin n} (S : AvoidSlice n k u v)
    (h : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v) :
    u ∉ (swapSlice x y S.1).1 ∧ v ∉ (swapSlice x y S.1).1 := by
  constructor
  · rw [mem_swapSlice, Equiv.swap_apply_of_ne_of_ne h.1.symm h.2.2.1.symm]; exact S.2.1
  · rw [mem_swapSlice, Equiv.swap_apply_of_ne_of_ne h.2.1.symm h.2.2.2.symm]; exact S.2.2

/-- Action of a transposition avoiding `{u, v}` on `AvoidSlice n k u v`. -/
def swapAvoid {n k : ℕ} {u v : Fin n} (x y : Fin n) (S : AvoidSlice n k u v) :
    AvoidSlice n k u v :=
  if h : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v then
    ⟨swapSlice x y S.1, swapAvoid_mem S h⟩
  else S

theorem swapAvoid_val {n k : ℕ} {u v x y : Fin n} (h : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v)
    (S : AvoidSlice n k u v) :
    (swapAvoid x y S).1 = swapSlice x y S.1 := by
  simp [swapAvoid, h]

theorem swapAvoid_comm {n k : ℕ} {u v : Fin n} (x y : Fin n) (S : AvoidSlice n k u v) :
    swapAvoid x y S = swapAvoid y x S := by
  by_cases h : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v
  · have h' : y ≠ u ∧ y ≠ v ∧ x ≠ u ∧ x ≠ v := ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    apply Subtype.ext
    simp [swapAvoid, h, swapSlice_comm]
  · have h' : ¬(y ≠ u ∧ y ≠ v ∧ x ≠ u ∧ x ≠ v) := fun hc => h ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩
    simp [swapAvoid, h, h']

theorem swapAvoid_self {n k : ℕ} {u v : Fin n} (x : Fin n) (S : AvoidSlice n k u v) :
    swapAvoid x x S = S := by
  by_cases h : x ≠ u ∧ x ≠ v ∧ x ≠ u ∧ x ≠ v
  · apply Subtype.ext; simp [swapAvoid, h, swapSlice_self]
  · simp [swapAvoid, h]

/-- Symmetric double-sum formula for `sliceGenAvoidMat`. -/
theorem sliceGenAvoidMat_mulVec_double (n k : ℕ) {u v : Fin n} (f : AvoidSlice n k u v → ℝ)
    (S : AvoidSlice n k u v) :
    (sliceGenAvoidMat n k u v *ᵥ f) S =
      (2 * (n : ℝ))⁻¹ * ∑ x : Fin n, ∑ y : Fin n, (f S - f (swapAvoid x y S)) := by
  have hmul : (sliceGenAvoidMat n k u v *ᵥ f) S =
      (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 < p.2 ∧ p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v),
        (f S - f (swapAvoid p.1 p.2 S)) := by
    simp only [sliceGenAvoidMat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hgood : p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v := hp.2
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    have hrew : ∀ T : AvoidSlice n k u v,
        (if T.1 = swapSlice p.1 p.2 S.1 then f T else 0) =
        (if T = swapAvoid p.1 p.2 S then f T else 0) := by
      intro T
      have hiff : T.1 = swapSlice p.1 p.2 S.1 ↔ T = swapAvoid p.1 p.2 S := by
        rw [← swapAvoid_val hgood S]
        exact Subtype.ext_iff.symm
      simp [hiff]
    simp_rw [hrew]
    simp [Finset.sum_ite_eq']
  rw [hmul]
  have hsum : ∑ x : Fin n, ∑ y : Fin n, (f S - f (swapAvoid x y S)) =
      2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 < p.2 ∧ p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v),
        (f S - f (swapAvoid p.1 p.2 S)) := by
    rw [← Fintype.sum_prod_type']
    let G : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v)
    have hrestrict : ∑ p : Fin n × Fin n, (f S - f (swapAvoid p.1 p.2 S)) =
        ∑ p ∈ G, (f S - f (swapAvoid p.1 p.2 S)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ G) fun p _ hpG => ?_
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hpG
      simp [swapAvoid, hpG]
    rw [hrestrict]
    let L1 := G.filter (fun p : Fin n × Fin n => p.1 < p.2)
    let L2 := G.filter (fun p : Fin n × Fin n => p.2 < p.1)
    let L0 := G.filter (fun p : Fin n × Fin n => p.1 = p.2)
    have hsplit : G = L1 ∪ L2 ∪ L0 := by
      ext p
      simp only [L1, L2, L0, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl ⟨hp, h⟩)
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl (Or.inr ⟨hp, h⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint L1 L2 := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    have hd2 : Disjoint (L1 ∪ L2) L0 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [L1, L2, L0, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hp2.2] at h <;> exact lt_irrefl _ h
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hL0 : ∑ p ∈ L0, (f S - f (swapAvoid p.1 p.2 S)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp only [L0, Finset.mem_filter] at hp
        rw [hp.2, swapAvoid_self, sub_self]
    have hL2 : ∑ p ∈ L2, (f S - f (swapAvoid p.1 p.2 S)) =
        ∑ p ∈ L1, (f S - f (swapAvoid p.1 p.2 S)) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [L1, L2, G, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1.2.2.1, hp.1.2.2.2, hp.1.1, hp.1.2.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [L1, L2, G, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨⟨hq.1.2.2.1, hq.1.2.2.2, hq.1.1, hq.1.2.1⟩, hq.2⟩
      · intro p _; rw [swapAvoid_comm]
    have hL1_eq : L1 = (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v) := by
      ext p; simp only [L1, G, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hL0, add_zero, hL2, hL1_eq, ← two_mul]
  rw [hsum]
  ring

/-- Entrywise relation between `sliceGenAvoidMat` and `sliceGenMat`:
on avoiding sets, off-diagonals match and the diagonal decreases by `2k/n`. -/
theorem sliceGenAvoidMat_apply (n k : ℕ) {u v : Fin n} (huv : u ≠ v)
    (S T : AvoidSlice n k u v) :
    sliceGenAvoidMat n k u v S T =
      sliceGenMat n k S.1 T.1 - (if T = S then (2 * (k : ℝ)) / (n : ℝ) else 0) := by
  let eT : AvoidSlice n k u v → ℝ := Pi.single T (1 : ℝ)
  let eT1 : Slice n k → ℝ := Pi.single T.1 (1 : ℝ)
  have hrow1 : sliceGenAvoidMat n k u v S T = (sliceGenAvoidMat n k u v *ᵥ eT) S := by
    simp [eT, Matrix.mulVec_single]
  have hrow2 : sliceGenMat n k S.1 T.1 = (sliceGenMat n k *ᵥ eT1) S.1 := by
    simp [eT1, Matrix.mulVec_single]
  rw [hrow1, hrow2, sliceGenAvoidMat_mulVec_double, sliceGenMat_mulVec_double]
  -- Compare the double sums over (x, y)!
  have hdiff : ∑ x : Fin n, ∑ y : Fin n,
      ((eT1 S.1 - eT1 (swapSlice x y S.1)) - (eT S - eT (swapAvoid x y S))) =
      if T = S then 4 * (k : ℝ) else 0 := by
    have hterm : ∀ x y : Fin n,
        (eT1 S.1 - eT1 (swapSlice x y S.1)) - (eT S - eT (swapAvoid x y S)) =
        if (x ∈ S.1.1 ∧ (y = u ∨ y = v)) ∨ (y ∈ S.1.1 ∧ (x = u ∨ x = v)) then
          if T = S then (1 : ℝ) else 0
        else 0 := by
      intro x y
      have hST : eT1 S.1 = eT S := by
        by_cases h : S = T
        · subst h; simp [eT, eT1]
        · have h1 : S.1 ≠ T.1 := fun heq => h (Subtype.ext heq)
          simp [eT, eT1, h, h1]
      by_cases hgood : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v
      · have hnot : ¬((x ∈ S.1.1 ∧ (y = u ∨ y = v)) ∨ (y ∈ S.1.1 ∧ (x = u ∨ x = v))) := by
          rintro (⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩) <;> [exact hgood.2.2.1 rfl; exact hgood.2.2.2 rfl;
            exact hgood.1 rfl; exact hgood.2.1 rfl]
        simp only [hnot, ↓reduceIte]
        have heq_swap : eT1 (swapSlice x y S.1) = eT (swapAvoid x y S) := by
          have hiff : swapSlice x y S.1 = T.1 ↔ swapAvoid x y S = T := by
            rw [← swapAvoid_val hgood S]
            exact Subtype.ext_iff.symm
          by_cases h : swapAvoid x y S = T
          · simp [eT, eT1, h, hiff.mpr h]
          · simp [eT, eT1, h, mt hiff.mp h]
        rw [hST, heq_swap]; ring
      · -- At least one of x, y is in {u, v}. Then swapAvoid x y S = S.
        have havoid : swapAvoid x y S = S := by simp [swapAvoid, hgood]
        rw [havoid, sub_self, sub_zero]
        by_cases hcase : (x ∈ S.1.1 ∧ (y = u ∨ y = v)) ∨ (y ∈ S.1.1 ∧ (x = u ∨ x = v))
        · simp only [hcase, ↓reduceIte]
          -- swapSlice x y S.1 contains u or v, so it ≠ T.1 (since T avoids u and v)!
          have hneT : swapSlice x y S.1 ≠ T.1 := by
            intro heq
            rcases hcase with ⟨hxS, hyu | hyv⟩ | ⟨hyS, hxu | hxv⟩
            · have hyin : u ∈ (swapSlice x y S.1).1 := by rw [hyu, mem_swapSlice]; simpa using hxS
              rw [heq] at hyin; exact T.2.1 hyin
            · have hyin : v ∈ (swapSlice x y S.1).1 := by rw [hyv, mem_swapSlice]; simpa using hxS
              rw [heq] at hyin; exact T.2.2 hyin
            · have hxin : u ∈ (swapSlice x y S.1).1 := by rw [hxu, mem_swapSlice]; simpa using hyS
              rw [heq] at hxin; exact T.2.1 hxin
            · have hxin : v ∈ (swapSlice x y S.1).1 := by rw [hxv, mem_swapSlice]; simpa using hyS
              rw [heq] at hxin; exact T.2.2 hxin
          rw [hST]
          by_cases hTS : T = S
          · subst hTS; simp [eT, eT1, hneT]
          · simp [eT, eT1, hTS, Ne.symm hTS, hneT]
        · -- Neither (x ∈ S ∧ y ∈ {u,v}) nor (y ∈ S ∧ x ∈ {u,v}), while one of x, y ∈ {u,v}:
          -- Since u, v ∉ S, BOTH x ∉ S and y ∉ S! So swapSlice x y S.1 = S.1!
          simp only [hcase, ↓reduceIte]
          have hnotS : x ∉ S.1.1 ∧ y ∉ S.1.1 := by
            push Not at hcase
            by_cases hxu : x = u ∨ x = v
            · refine ⟨?_, fun hy => ?_⟩
              · rcases hxu with rfl | rfl
                · exact S.2.1
                · exact S.2.2
              · rcases hxu with h1 | h1
                · exact (hcase.2 hy).1 h1
                · exact (hcase.2 hy).2 h1
            · have hyu : y = u ∨ y = v := by
                by_contra hy; push Not at hy hxu
                exact hgood ⟨hxu.1, hxu.2, hy.1, hy.2⟩
              refine ⟨fun hx => ?_, ?_⟩
              · rcases hyu with h1 | h1
                · exact (hcase.1 hx).1 h1
                · exact (hcase.1 hx).2 h1
              · rcases hyu with rfl | rfl
                · exact S.2.1
                · exact S.2.2
          rw [swapSlice_eq_self_of_not_mem hnotS.1 hnotS.2, sub_self]
    simp_rw [hterm]
    -- Count pairs (x, y) with (x ∈ S ∧ y ∈ {u, v}) ∨ (y ∈ S ∧ x ∈ {u, v}): disjoint since u, v ∉ S!
    by_cases hTS : T = S
    · simp only [hTS, ↓reduceIte]
      have hcount : ∀ x y : Fin n,
          (if (x ∈ S.1.1 ∧ (y = u ∨ y = v)) ∨ (y ∈ S.1.1 ∧ (x = u ∨ x = v)) then (1 : ℝ) else 0) =
          (if x ∈ S.1.1 ∧ y = u then 1 else 0) + (if x ∈ S.1.1 ∧ y = v then 1 else 0) +
          (if y ∈ S.1.1 ∧ x = u then 1 else 0) + (if y ∈ S.1.1 ∧ x = v then 1 else 0) := by
        intro x y
        by_cases hxu : x = u
        · by_cases hy : y ∈ S.1.1 <;> simp [hxu, S.2.1, huv, hy]
        · by_cases hxv : x = v
          · by_cases hy : y ∈ S.1.1 <;> simp [hxv, S.2.2, huv.symm, hy]
          · by_cases hyu : y = u
            · by_cases hx : x ∈ S.1.1 <;> simp [hyu, S.2.1, huv, hx, hxu, hxv]
            · by_cases hyv : y = v
              · by_cases hx : x ∈ S.1.1 <;> simp [hyv, S.2.2, huv.symm, hx, hxu, hxv]
              · simp [hxu, hxv, hyu, hyv]
      simp_rw [hcount, Finset.sum_add_distrib]
      have h1 : ∑ x : Fin n, ∑ y : Fin n, (if x ∈ S.1.1 ∧ y = u then (1 : ℝ) else 0) = k := by
        have : ∀ x : Fin n, ∑ y : Fin n, (if x ∈ S.1.1 ∧ y = u then (1 : ℝ) else 0) =
            if x ∈ S.1.1 then 1 else 0 := fun x => by
          by_cases hx : x ∈ S.1.1 <;> simp [hx]
        simp_rw [this]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, S.1.2]
      have h2 : ∑ x : Fin n, ∑ y : Fin n, (if x ∈ S.1.1 ∧ y = v then (1 : ℝ) else 0) = k := by
        have : ∀ x : Fin n, ∑ y : Fin n, (if x ∈ S.1.1 ∧ y = v then (1 : ℝ) else 0) =
            if x ∈ S.1.1 then 1 else 0 := fun x => by
          by_cases hx : x ∈ S.1.1 <;> simp [hx]
        simp_rw [this]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, S.1.2]
      have h3 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ S.1.1 ∧ x = u then (1 : ℝ) else 0) = k := by
        rw [Finset.sum_comm]; exact h1
      have h4 : ∑ x : Fin n, ∑ y : Fin n, (if y ∈ S.1.1 ∧ x = v then (1 : ℝ) else 0) = k := by
        rw [Finset.sum_comm]; exact h2
      rw [h1, h2, h3, h4]; ring
    · simp [hTS]
  have hsub : ∑ x : Fin n, ∑ y : Fin n, (eT1 S.1 - eT1 (swapSlice x y S.1)) -
      ∑ x : Fin n, ∑ y : Fin n, (eT S - eT (swapAvoid x y S)) =
      if T = S then 4 * (k : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    exact hdiff
  by_cases hTS : T = S
  · simp only [hTS, ↓reduceIte] at hsub ⊢
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · have : (2 * (n : ℝ))⁻¹ * (4 * (k : ℝ)) = 2 * (k : ℝ) / (n : ℝ) := by field_simp [hn]; ring
      linarith [congrArg (fun z => (2 * (n : ℝ))⁻¹ * z) hsub]
  · simp only [hTS, ↓reduceIte, sub_zero] at hsub ⊢
    have hEq : ∑ x : Fin n, ∑ y : Fin n, (eT S - eT (swapAvoid x y S)) =
        ∑ x : Fin n, ∑ y : Fin n, (eT1 S.1 - eT1 (swapSlice x y S.1)) := by linarith
    rw [hEq]

/-- The deleted-pair matrix is reversible on the avoiding slice. -/
theorem sliceGenAvoid_valid (n k : ℕ) {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) :
    IsRevMatrix (avoidSliceLaw n k huv hk) (sliceGenAvoidMat n k u v) := by
  unfold IsRevMatrix
  refine ⟨?_, ?_, ?_⟩
  · intro S T hST
    rw [sliceGenAvoidMat_apply n k huv S T]
    simp only [Ne.symm hST, ↓reduceIte, sub_zero]
    exact (sliceGen n k (by omega)).offDiag_nonpos S.1 T.1 (fun h => hST (Subtype.ext h))
  · intro S
    have h := sliceGenAvoidMat_mulVec_double n k (fun _ => 1) S
    simpa [Matrix.mulVec, dotProduct] using h
  · intro S T
    have hprob : (avoidSliceLaw n k huv hk).prob S = (avoidSliceLaw n k huv hk).prob T := by
      simp [avoidSliceLaw, Law.uniform]
    rw [hprob]
    congr 1
    rw [sliceGenAvoidMat_apply n k huv S T, sliceGenAvoidMat_apply n k huv T S]
    have hsym : sliceGenMat n k S.1 T.1 = sliceGenMat n k T.1 S.1 := by
      have h := congrFun (congrFun (sliceGenMat_isSymm n k) T.1) S.1
      simpa using h
    rw [hsym]
    by_cases hST : T = S
    · subst hST; simp
    · simp [hST, Ne.symm hST]

/-- The deleted-pair generator `L_k^{(-uv)}` as a `RevGenerator` for `avoidSliceLaw`. -/
noncomputable def sliceGenAvoid (n k : ℕ) {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n) :
    RevGenerator (avoidSliceLaw n k huv hk) :=
  ⟨sliceGenAvoidMat n k u v, (sliceGenAvoid_valid n k huv hk).1,
    (sliceGenAvoid_valid n k huv hk).2.1, (sliceGenAvoid_valid n k huv hk).2.2⟩

/-- Killed-semigroup inequality: `exp(-2kt/n) P_{k,t}^{(-uv)}(A, B) ≤ P_{k,t}(A, B)` for `t ≥ 0`. -/
theorem sliceGen_killed_bound (n k : ℕ) {u v : Fin n} (huv : u ≠ v) (hk : k + 2 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (A B : AvoidSlice n k u v) :
    Real.exp (-(2 * (k : ℝ) * t / (n : ℝ))) * (sliceGenAvoid n k huv hk).heatKernel t A B ≤
      (sliceGen n k ((Nat.le_add_right k 2).trans hk)).heatKernel t A.1 B.1 := by
  let c : ℝ := 1 + ((k * (n - k) : ℕ) : ℝ) / (n : ℝ)
  let Q : Matrix (Slice n k) (Slice n k) ℝ := c • 1 - sliceGenMat n k
  let Qtilde : Matrix (Slice n k) (Slice n k) ℝ := Matrix.of fun S T =>
    if hS : u ∉ S.1 ∧ v ∉ S.1 then
      if hT : u ∉ T.1 ∧ v ∉ T.1 then
        (c - (2 * (k : ℝ)) / (n : ℝ)) * (if S = T then 1 else 0) -
          sliceGenAvoidMat n k u v ⟨S, hS⟩ ⟨T, hT⟩
      else 0
    else 0
  have hQ_nn : ∀ S T, 0 ≤ Q S T := by
    intro S T
    simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sliceGenMat_apply]
    by_cases hTS : T = S
    · subst hTS; simp only [Matrix.one_apply_eq, mul_one, ↓reduceIte, c]; linarith
    · simp only [Matrix.one_apply_ne (Ne.symm hTS), mul_zero, hTS, ↓reduceIte, zero_sub]
      split_ifs
      · simp
      · simp
  have hQt_le_Q : ∀ S T, 0 ≤ Qtilde S T ∧ Qtilde S T ≤ Q S T := by
    intro S T
    by_cases hS : u ∉ S.1 ∧ v ∉ S.1
    · by_cases hT : u ∉ T.1 ∧ v ∉ T.1
      · have hval : Qtilde S T = Q S T := by
          simp only [Qtilde, Matrix.of_apply, Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          rw [dite_eq_left_of_eq_true (eq_true hS), dite_eq_left_of_eq_true (eq_true hT),
            sliceGenAvoidMat_apply n k huv ⟨S, hS⟩ ⟨T, hT⟩]
          by_cases hST : S = T
          · subst hST; simp
          · have hne : (⟨T, hT⟩ : AvoidSlice n k u v) ≠ ⟨S, hS⟩ := fun h => hST (congrArg Subtype.val h).symm
            simp [hST, hne]
        rw [hval]
        exact ⟨hQ_nn S T, le_refl _⟩
      · have h0 : Qtilde S T = 0 := by
          simp only [Qtilde, Matrix.of_apply]
          rw [dite_eq_left_of_eq_true (eq_true hS), dite_eq_right_of_eq_false (eq_false hT)]
        rw [h0]
        exact ⟨le_refl 0, hQ_nn S T⟩
    · have h0 : Qtilde S T = 0 := by
        simp only [Qtilde, Matrix.of_apply]
        rw [dite_eq_right_of_eq_false (eq_false hS)]
      rw [h0]
      exact ⟨le_refl 0, hQ_nn S T⟩
  -- Compare exp(t Qtilde) on avoiding block with exp(t Q)!
  let Qavoid : Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ :=
    (c - (2 * (k : ℝ)) / (n : ℝ)) • 1 - sliceGenAvoidMat n k u v
  let incl : Matrix (AvoidSlice n k u v) (Slice n k) ℝ :=
    Matrix.of fun S T => if S.1 = T then 1 else 0
  have hint : incl * (t • Qtilde) = (t • Qavoid) * incl := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, incl, Matrix.of_apply]
    have hL : ∑ X : Slice n k, (if S.1 = X then (1 : ℝ) else 0) * (t * Qtilde X T) =
        t * Qtilde S.1 T := by
      simp [ite_mul, one_mul, zero_mul]
    rw [hL]
    by_cases hT : u ∉ T.1 ∧ v ∉ T.1
    · have hR : ∑ Y : AvoidSlice n k u v, (t * Qavoid S Y) * (if Y.1 = T then 1 else 0) =
          t * Qavoid S ⟨T, hT⟩ := by
        rw [Finset.sum_eq_single ⟨T, hT⟩]
        · simp
        · intro Y _ hne
          have : Y.1 ≠ T := fun h => hne (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hR]
      congr 1
      simp only [Qtilde, Matrix.of_apply, Qavoid, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [dite_eq_left_of_eq_true (eq_true S.2), dite_eq_left_of_eq_true (eq_true hT)]
      have h1 : (1 : Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ) S ⟨T, hT⟩ =
          if S = ⟨T, hT⟩ then 1 else 0 := Matrix.one_apply
      rw [h1]
      by_cases hST : S.1 = T
      · have hEq : S = ⟨T, hT⟩ := Subtype.ext hST
        simp [hEq]
      · have hne : S ≠ ⟨T, hT⟩ := fun h => hST (congrArg Subtype.val h)
        simp [hST, hne]
    · have hR : ∑ Y : AvoidSlice n k u v, (t * Qavoid S Y) * (if Y.1 = T then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun Y _ => by
          have : Y.1 ≠ T := fun h => hT (h ▸ Y.2)
          simp [this]
      rw [hR]
      simp only [Qtilde, Matrix.of_apply]
      rw [dite_eq_left_of_eq_true (eq_true S.2), dite_eq_right_of_eq_false (eq_false hT), mul_zero]
  have hexp_int := matExp_intertwine incl (t • Qtilde) (t • Qavoid) hint
  have hblock : matExp (t • Qavoid) A B = matExp (t • Qtilde) A.1 B.1 := by
    have h := congrFun (congrFun hexp_int A) B.1
    simp only [Matrix.mul_apply, incl, Matrix.of_apply] at h
    have hL : ∑ X : Slice n k, (if A.1 = X then (1 : ℝ) else 0) * matExp (t • Qtilde) X B.1 =
        matExp (t • Qtilde) A.1 B.1 := by simp [ite_mul, one_mul, zero_mul]
    have hR : ∑ Y : AvoidSlice n k u v, matExp (t • Qavoid) A Y * (if Y.1 = B.1 then 1 else 0) =
        matExp (t • Qavoid) A B := by
      rw [Finset.sum_eq_single B]
      · simp
      · intro Y _ hne
        have : Y.1 ≠ B.1 := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at h
    exact h.symm
  have hle_exp : matExp (t • Qtilde) A.1 B.1 ≤ matExp (t • Q) A.1 B.1 :=
    matExp_entrywise_le (fun S T => mul_nonneg ht (hQt_le_Q S T).1)
      (fun S T => mul_le_mul_of_nonneg_left (hQt_le_Q S T).2 ht) A.1 B.1
  -- Relate matExp (t • Q) to P_{k,t} and matExp (t • Qavoid) to P_{k,t}^{(-uv)}!
  have hQ_ker : (sliceGen n k (by omega)).heatKernel t = Real.exp (-(t * c)) • matExp (t • Q) := by
    unfold RevGenerator.heatKernel sliceGen
    have hsplit : (-t) • sliceGenMat n k = (-(t * c)) • (1 : Matrix (Slice n k) (Slice n k) ℝ) + t • Q := by
      ext S T; simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have hcomm : Commute ((-(t * c)) • (1 : Matrix (Slice n k) (Slice n k) ℝ)) (t • Q) := by
      ext S T; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit, matExp_add_of_commute hcomm, matExp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have hQa_ker : (sliceGenAvoid n k huv hk).heatKernel t =
      Real.exp (-(t * (c - 2 * (k : ℝ) / (n : ℝ)))) • matExp (t • Qavoid) := by
    unfold RevGenerator.heatKernel sliceGenAvoid
    have hsplit : (-t) • sliceGenAvoidMat n k u v =
        (-(t * (c - 2 * (k : ℝ) / (n : ℝ)))) • (1 : Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ) +
          t • Qavoid := by
      ext S T; simp only [Qavoid, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have hcomm : Commute ((-(t * (c - 2 * (k : ℝ) / (n : ℝ)))) •
        (1 : Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ)) (t • Qavoid) := by
      ext S T; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit, matExp_add_of_commute hcomm, matExp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [hQ_ker, hQa_ker, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Real.exp_add, hblock]
  have hexp_eq : -(2 * (k : ℝ) * t / (n : ℝ)) + -(t * (c - 2 * (k : ℝ) / (n : ℝ))) = -(t * c) := by ring
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_left hle_exp (le_of_lt (Real.exp_pos _))

/-- Permutation equivariance of `sliceGen` heat kernel. -/
theorem sliceGen_heatKernel_perm (n k : ℕ) (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) (t : ℝ)
    (A B : Slice n k) :
    (sliceGen n k hk).heatKernel t (permSlice σ A) (permSlice σ B) =
      (sliceGen n k hk).heatKernel t A B := by
  let P : Matrix (Slice n k) (Slice n k) ℝ := Matrix.of fun S T => if T = permSlice σ S then 1 else 0
  have hP : P * ((-t) • sliceGenMat n k) = ((-t) • sliceGenMat n k) * P := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply]
    have hL : ∑ X : Slice n k, (if X = permSlice σ S then (1 : ℝ) else 0) * (-t * sliceGenMat n k X T) =
        -t * sliceGenMat n k (permSlice σ S) T := by
      simp [ite_mul, one_mul, zero_mul]
    have hR : ∑ X : Slice n k, (-t * sliceGenMat n k S X) * (if T = permSlice σ X then 1 else 0) =
        -t * sliceGenMat n k S (permSlice σ⁻¹ T) := by
      rw [Finset.sum_eq_single (permSlice σ⁻¹ T)]
      · simp [← permSlice_mul, permSlice_one]
      · intro X _ hne
        have : T ≠ permSlice σ X := by
          intro h
          apply hne
          rw [h, ← permSlice_mul, inv_mul_cancel, permSlice_one]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    congr 1
    rw [sliceGenMat_apply, sliceGenMat_apply]
    have hEq_iff : T = permSlice σ S ↔ permSlice σ⁻¹ T = S := by
      constructor
      · intro h; rw [h, ← permSlice_mul, inv_mul_cancel, permSlice_one]
      · intro h; rw [← h, ← permSlice_mul, mul_inv_cancel, permSlice_one]
    have hcard_eq : ((permSlice σ S).1 \ T.1).card = (S.1 \ (permSlice σ⁻¹ T).1).card := by
      have hmap : (permSlice σ S).1 \ T.1 = (S.1 \ (permSlice σ⁻¹ T).1).map σ.toEmbedding := by
        ext z
        simp only [permSlice, Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hzT⟩
          refine ⟨w, ⟨hw, ?_⟩, rfl⟩
          rintro ⟨y, hy, hyw⟩
          apply hzT
          have : σ w = y := by rw [← hyw]; exact Equiv.apply_symm_apply σ y
          rwa [this]
        · rintro ⟨w, ⟨hw, hnot⟩, rfl⟩
          refine ⟨⟨w, hw, rfl⟩, fun hσw => hnot ⟨σ w, hσw, by simp⟩⟩
      rw [hmap, Finset.card_map]
    simp [hEq_iff, hcard_eq]
  have hint := matExp_intertwine P ((-t) • sliceGenMat n k) ((-t) • sliceGenMat n k) hP
  have h := congrFun (congrFun hint A) (permSlice σ B)
  simp only [Matrix.mul_apply, P, Matrix.of_apply] at h
  have hL : ∑ X : Slice n k, (if X = permSlice σ A then (1 : ℝ) else 0) *
      matExp ((-t) • sliceGenMat n k) X (permSlice σ B) =
      matExp ((-t) • sliceGenMat n k) (permSlice σ A) (permSlice σ B) := by
    simp [ite_mul, one_mul, zero_mul]
  have hR : ∑ X : Slice n k, matExp ((-t) • sliceGenMat n k) A X *
      (if permSlice σ B = permSlice σ X then 1 else 0) =
      matExp ((-t) • sliceGenMat n k) A B := by
    rw [Finset.sum_eq_single B]
    · simp
    · intro X _ hne
      have : permSlice σ B ≠ permSlice σ X := by
        intro heq
        apply hne
        have := congrArg (permSlice σ⁻¹) heq
        simpa [← permSlice_mul, permSlice_one] using this.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR] at h
  exact h

/-- Strict positivity of the slice heat kernel `P_{k,t}(A, B) > 0` for all `t > 0`. -/
theorem sliceGen_heatKernel_pos (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) {t : ℝ} (ht : 0 < t)
    (A B : Slice n k) :
    0 < (sliceGen n k hk).heatKernel t A B := by
  let c : ℝ := 1 + ((k * (n - k) : ℕ) : ℝ) / (n : ℝ)
  let Q : Matrix (Slice n k) (Slice n k) ℝ := c • 1 - sliceGenMat n k
  have hQ_nn : ∀ S T, 0 ≤ Q S T := by
    intro S T
    simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sliceGenMat_apply]
    by_cases hTS : T = S
    · subst hTS; simp only [Matrix.one_apply_eq, mul_one, ↓reduceIte, c]; linarith
    · simp only [Matrix.one_apply_ne (Ne.symm hTS), mul_zero, hTS, ↓reduceIte, zero_sub]
      split_ifs <;> simp
  have hQ_adj : ∀ S T : Slice n k, (S.1 \ T.1).card = 1 → 0 < Q S T := by
    intro S T hdist
    have hne : T ≠ S := by
      intro heq; subst heq; simp at hdist
    simp only [Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hne),
      smul_eq_mul, mul_zero, zero_sub]
    rw [sliceGenMat_apply]
    simp only [hne, hdist, ↓reduceIte, neg_neg]
    exact inv_pos.mpr (Nat.cast_pos.mpr hn)
  -- By induction on d = (S.1 \ T.1).card, ((t • Q) ^ d) S T > 0!
  have hpath : ∀ d : ℕ, ∀ S T : Slice n k, (S.1 \ T.1).card = d → 0 < ((t • Q) ^ d) S T := by
    intro d
    induction d with
    | zero =>
      intro S T h0
      have hST : S = T := by
        apply Subtype.ext
        have hsub : S.1 ⊆ T.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        exact Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])
      subst hST; simp
    | succ d ih =>
      intro S T hd
      have hne_sdiff : (S.1 \ T.1).Nonempty := Finset.card_pos.mp (by omega)
      have hTS_card : (T.1 \ S.1).card = d + 1 := by
        have h1 := Finset.card_sdiff_add_card_inter S.1 T.1
        have h2 := Finset.card_sdiff_add_card_inter T.1 S.1
        rw [Finset.inter_comm] at h2
        rw [S.2] at h1; rw [T.2] at h2
        omega
      have hne_ts : (T.1 \ S.1).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne_sdiff with ⟨x, hx⟩
      rcases hne_ts with ⟨y, hy⟩
      rw [Finset.mem_sdiff] at hx hy
      let M : Slice n k := swapSlice x y S
      have hSM_dist : (S.1 \ M.1).card = 1 := by
        have hset : S.1 \ M.1 = {x} := by
          ext z
          simp only [M, Finset.mem_sdiff, swapSlice_eq_insert_erase hx.1 hy.2, Finset.mem_insert,
            Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hnot⟩
            push Not at hnot
            by_contra hzx
            exact absurd hzS (hnot.2 hzx)
          · rintro rfl
            exact ⟨hx.1, fun h => by rcases h with rfl | ⟨h1, _⟩ <;> [exact hy.2 hx.1; exact h1 rfl]⟩
        rw [hset, Finset.card_singleton]
      have hMT_dist : (M.1 \ T.1).card = d := by
        have hset : M.1 \ T.1 = (S.1 \ T.1).erase x := by
          ext z
          simp only [M, Finset.mem_sdiff, swapSlice_eq_insert_erase hx.1 hy.2, Finset.mem_insert,
            Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hzx, hzS⟩, hzT⟩
            · exact absurd hy.1 hzT
            · exact ⟨hzx, hzS, hzT⟩
          · rintro ⟨hzx, hzS, hzT⟩
            exact ⟨Or.inr ⟨hzx, hzS⟩, hzT⟩
        rw [hset, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx), hd]
        omega
      have hstep1 : 0 < (t • Q) S M := by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact mul_pos ht (hQ_adj S M hSM_dist)
      have hstep2 : 0 < ((t • Q) ^ d) M T := ih M T hMT_dist
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_pos' (fun Z _ => mul_nonneg (mul_nonneg (le_of_lt ht) (hQ_nn S Z)) ?_)
        ⟨M, Finset.mem_univ M, mul_pos hstep1 hstep2⟩
      -- Nonnegativity of ((t • Q)^d) Z T:
      have hpow_nn : ∀ m : ℕ, ∀ U V : Slice n k, 0 ≤ ((t • Q) ^ m) U V := by
        intro m
        induction m with
        | zero => intro U V; by_cases h : U = V <;> simp [h]
        | succ m ihm =>
          intro U V
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun W _ => mul_nonneg (ihm U W) (mul_nonneg (le_of_lt ht) (hQ_nn W V))
      exact hpow_nn d Z T
  have hQ_ker : (sliceGen n k hk).heatKernel t = Real.exp (-(t * c)) • matExp (t • Q) := by
    unfold RevGenerator.heatKernel sliceGen
    have hsplit : (-t) • sliceGenMat n k = (-(t * c)) • (1 : Matrix (Slice n k) (Slice n k) ℝ) + t • Q := by
      ext S T; simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have hcomm : Commute ((-(t * c)) • (1 : Matrix (Slice n k) (Slice n k) ℝ)) (t • Q) := by
      ext S T; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit, matExp_add_of_commute hcomm, matExp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [hQ_ker, Matrix.smul_apply, smul_eq_mul]
  refine mul_pos (Real.exp_pos _) ?_
  let d := (A.1 \ B.1).card
  have hge := matExp_entry_ge_pow_term (fun S T => mul_nonneg (le_of_lt ht) (hQ_nn S T)) d A B
  have hpos : 0 < ((d.factorial : ℝ)⁻¹) * ((t • Q) ^ d) A B :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))) (hpath d A B rfl)
  exact lt_of_lt_of_le hpos hge

/-- Independence of `P^{(-uv)}_{k,t}(A, B)` from the choice of distinct deleted labels `u, v ∉ A ∪ B`. -/
theorem sliceGenAvoid_heatKernel_indep (n k : ℕ) {u v u' v' : Fin n}
    (huv : u ≠ v) (huv' : u' ≠ v') (hk : k + 2 ≤ n) (t : ℝ)
    (A B : Slice n k)
    (hA : u ∉ A.1 ∧ v ∉ A.1) (hB : u ∉ B.1 ∧ v ∉ B.1)
    (hA' : u' ∉ A.1 ∧ v' ∉ A.1) (hB' : u' ∉ B.1 ∧ v' ∉ B.1) :
    (sliceGenAvoid n k huv hk).heatKernel t ⟨A, hA⟩ ⟨B, hB⟩ =
      (sliceGenAvoid n k huv' hk).heatKernel t ⟨A, hA'⟩ ⟨B, hB'⟩ := by
  -- Construct permutation σ mapping u ↦ u', v ↦ v', fixing A ∪ B pointwise!
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap u u'
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ v) v'
  let σ : Equiv.Perm (Fin n) := σ₂ * σ₁
  have hσ_u : σ u = u' := by
    simp only [σ, Equiv.Perm.mul_apply, σ₁, σ₂, Equiv.swap_apply_left]
    have hne1 : u' ≠ Equiv.swap u u' v := by
      intro h
      have := congrArg (Equiv.swap u u') h
      simp [Equiv.swap_apply_right] at this
      exact huv this
    exact Equiv.swap_apply_of_ne_of_ne hne1 huv'
  have hσ_v : σ v = v' := by
    simp [σ, Equiv.Perm.mul_apply, σ₂]
  have hσ_fix : ∀ z ∈ A.1 ∪ B.1, σ z = z := by
    intro z hz
    have hzu : z ≠ u := fun h => by
      subst h; rcases Finset.mem_union.mp hz with h | h <;> [exact hA.1 h; exact hB.1 h]
    have hzv : z ≠ v := fun h => by
      subst h; rcases Finset.mem_union.mp hz with h | h <;> [exact hA.2 h; exact hB.2 h]
    have hzu' : z ≠ u' := fun h => by
      subst h; rcases Finset.mem_union.mp hz with h | h <;> [exact hA'.1 h; exact hB'.1 h]
    have hzv' : z ≠ v' := fun h => by
      subst h; rcases Finset.mem_union.mp hz with h | h <;> [exact hA'.2 h; exact hB'.2 h]
    have h1 : σ₁ z = z := Equiv.swap_apply_of_ne_of_ne hzu hzu'
    have hz_neq : z ≠ σ₁ v := by
      intro h
      have := congrArg σ₁ h
      rw [h1, Equiv.swap_apply_self] at this
      -- Wait: σ₁ (σ₁ v) = v, so σ₁ z = v, hence z = v!
      have h1' : σ₁ (σ₁ v) = v := Equiv.swap_apply_self u u' v
      have : z = v := by rw [← h1, h, h1']
      exact hzv this
    simp only [σ, Equiv.Perm.mul_apply, h1, σ₂]
    exact Equiv.swap_apply_of_ne_of_ne hz_neq hzv'
  -- Map AvoidSlice n k u v ≃ AvoidSlice n k u' v' via σ!
  let mapAvoid : AvoidSlice n k u v → AvoidSlice n k u' v' := fun S =>
    ⟨permSlice σ S.1, by
      constructor
      · intro hu'
        simp only [permSlice, Finset.mem_map, Equiv.coe_toEmbedding] at hu'
        rcases hu' with ⟨w, hw, hσw⟩
        have : w = u := σ.injective (by rw [hσw, hσ_u])
        exact S.2.1 (this ▸ hw)
      · intro hv'
        simp only [permSlice, Finset.mem_map, Equiv.coe_toEmbedding] at hv'
        rcases hv' with ⟨w, hw, hσw⟩
        have : w = v := σ.injective (by rw [hσw, hσ_v])
        exact S.2.2 (this ▸ hw)⟩
  let invAvoid : AvoidSlice n k u' v' → AvoidSlice n k u v := fun T =>
    ⟨permSlice σ⁻¹ T.1, by
      constructor
      · intro hu
        simp only [permSlice, Finset.mem_map, Equiv.coe_toEmbedding] at hu
        rcases hu with ⟨w, hw, hσw⟩
        have : w = u' := by rw [← hσ_u, ← hσw]; exact (Equiv.apply_symm_apply σ w).symm
        exact T.2.1 (this ▸ hw)
      · intro hv
        simp only [permSlice, Finset.mem_map, Equiv.coe_toEmbedding] at hv
        rcases hv with ⟨w, hw, hσw⟩
        have : w = v' := by rw [← hσ_v, ← hσw]; exact (Equiv.apply_symm_apply σ w).symm
        exact T.2.2 (this ▸ hw)⟩
  have hinv_left : ∀ S, invAvoid (mapAvoid S) = S := fun S =>
    Subtype.ext (by simp [invAvoid, mapAvoid, ← permSlice_mul, permSlice_one])
  have hinv_right : ∀ T, mapAvoid (invAvoid T) = T := fun T =>
    Subtype.ext (by simp [invAvoid, mapAvoid, ← permSlice_mul, permSlice_one])
  let P : Matrix (AvoidSlice n k u v) (AvoidSlice n k u' v') ℝ :=
    Matrix.of fun S T => if T = mapAvoid S then 1 else 0
  have hP : P * ((-t) • sliceGenAvoidMat n k u' v') = ((-t) • sliceGenAvoidMat n k u v) * P := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply]
    have hL : ∑ X : AvoidSlice n k u' v',
        (if X = mapAvoid S then (1 : ℝ) else 0) * (-t * sliceGenAvoidMat n k u' v' X T) =
        -t * sliceGenAvoidMat n k u' v' (mapAvoid S) T := by
      simp [ite_mul, one_mul, zero_mul]
    have hR : ∑ X : AvoidSlice n k u v,
        (-t * sliceGenAvoidMat n k u v S X) * (if T = mapAvoid X then 1 else 0) =
        -t * sliceGenAvoidMat n k u v S (invAvoid T) := by
      rw [Finset.sum_eq_single (invAvoid T)]
      · simp [hinv_right]
      · intro X _ hne
        have : T ≠ mapAvoid X := fun h => hne (by rw [h, hinv_left])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    congr 1
    rw [sliceGenAvoidMat_apply n k huv' (mapAvoid S) T,
        sliceGenAvoidMat_apply n k huv S (invAvoid T),
        sliceGenMat_apply, sliceGenMat_apply]
    have hEq1 : T = mapAvoid S ↔ invAvoid T = S := by
      constructor
      · intro h; rw [h, hinv_left]
      · intro h; rw [← h, hinv_right]
    have hEq2 : T.1 = (mapAvoid S).1 ↔ (invAvoid T).1 = S.1 := by
      rw [← Subtype.ext_iff, ← Subtype.ext_iff]; exact hEq1
    have hcard : ((mapAvoid S).1.1 \ T.1.1).card = (S.1.1 \ (invAvoid T).1.1).card := by
      have hmap : (mapAvoid S).1.1 \ T.1.1 = (S.1.1 \ (invAvoid T).1.1).map σ.toEmbedding := by
        ext z
        simp only [mapAvoid, invAvoid, permSlice, Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hzT⟩
          refine ⟨w, ⟨hw, ?_⟩, rfl⟩
          rintro ⟨y, hy, hyw⟩
          apply hzT
          have : σ w = y := by rw [← hyw]; exact Equiv.apply_symm_apply σ y
          rwa [this]
        · rintro ⟨w, ⟨hw, hnot⟩, rfl⟩
          refine ⟨⟨w, hw, rfl⟩, fun hσw => hnot ⟨σ w, hσw, by simp⟩⟩
      rw [hmap, Finset.card_map]
    simp [hEq1, hEq2, hcard]
  have hint := matExp_intertwine P ((-t) • sliceGenAvoidMat n k u' v') ((-t) • sliceGenAvoidMat n k u v) hP
  have hA_fix : mapAvoid ⟨A, hA⟩ = ⟨A, hA'⟩ := by
    apply Subtype.ext; apply Subtype.ext; ext z
    simp only [mapAvoid, permSlice, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; rwa [hσ_fix w (Finset.mem_union_left _ hw)]
    · intro hz; exact ⟨z, hz, hσ_fix z (Finset.mem_union_left _ hz)⟩
  have hB_fix : mapAvoid ⟨B, hB⟩ = ⟨B, hB'⟩ := by
    apply Subtype.ext; apply Subtype.ext; ext z
    simp only [mapAvoid, permSlice, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; rwa [hσ_fix w (Finset.mem_union_right _ hw)]
    · intro hz; exact ⟨z, hz, hσ_fix z (Finset.mem_union_right _ hz)⟩
  have h := congrFun (congrFun hint ⟨A, hA⟩) ⟨B, hB'⟩
  simp only [Matrix.mul_apply, P, Matrix.of_apply] at h
  have hL : ∑ X : AvoidSlice n k u' v',
      (if X = mapAvoid ⟨A, hA⟩ then (1 : ℝ) else 0) *
        matExp ((-t) • sliceGenAvoidMat n k u' v') X ⟨B, hB'⟩ =
      matExp ((-t) • sliceGenAvoidMat n k u' v') ⟨A, hA'⟩ ⟨B, hB'⟩ := by
    rw [hA_fix]; simp [ite_mul, one_mul, zero_mul]
  have hR : ∑ X : AvoidSlice n k u v,
      matExp ((-t) • sliceGenAvoidMat n k u v) ⟨A, hA⟩ X *
        (if (⟨B, hB'⟩ : AvoidSlice n k u' v') = mapAvoid X then 1 else 0) =
      matExp ((-t) • sliceGenAvoidMat n k u v) ⟨A, hA⟩ ⟨B, hB⟩ := by
    rw [Finset.sum_eq_single ⟨B, hB⟩]
    · simp [hB_fix]
    · intro X _ hne
      have : (⟨B, hB'⟩ : AvoidSlice n k u' v') ≠ mapAvoid X := fun heq =>
        hne (by rw [← hinv_left X, ← heq, ← hB_fix, hinv_left])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR] at h
  exact h.symm

/-- Discrete gradient `∇_{uv} f(A) = f(A ∪ {u}) - f(A ∪ {v})` on `AvoidSlice n k u v`. -/
def gradOp {n k : ℕ} (u v : Fin n) (f : Slice n (k + 1) → ℝ) : AvoidSlice n k u v → ℝ :=
  fun A => f (insertSlice A.1 u A.2.1) - f (insertSlice A.1 v A.2.2)

/-- Equation `(eq:grad)`: `∇_{uv} L_{k+1} = (I + L_k^{(-uv)}) ∇_{uv}`. -/
theorem gradOp_intertwine_gen (n k : ℕ) (hn : 0 < n) {u v : Fin n} (huv : u ≠ v)
    (f : Slice n (k + 1) → ℝ) :
    gradOp u v (sliceGenMat n (k + 1) *ᵥ f) =
      ((1 + sliceGenAvoidMat n k u v) *ᵥ gradOp u v f) := by
  ext A
  simp only [gradOp, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  rw [sliceGenMat_mulVec_double, sliceGenMat_mulVec_double, sliceGenAvoidMat_mulVec_double]
  let Au : Slice n (k + 1) := insertSlice A.1 u A.2.1
  let Av : Slice n (k + 1) := insertSlice A.1 v A.2.2
  -- Compute the difference of double sums over (x, y) ∈ Fin n × Fin n!
  let term : Fin n → Fin n → ℝ := fun x y =>
    (f Au - f (swapSlice x y Au)) - (f Av - f (swapSlice x y Av))
  let termA : Fin n → Fin n → ℝ := fun x y =>
    (f Au - f Av) - (f (insertSlice (swapAvoid x y A).1 u (swapAvoid x y A).2.1) -
      f (insertSlice (swapAvoid x y A).1 v (swapAvoid x y A).2.2))
  -- Show ∑ x, ∑ y, (term x y - termA x y) = 2 * n * (f Au - f Av)!
  have hdiff_sum : ∑ x : Fin n, ∑ y : Fin n, (term x y - termA x y) =
      2 * (n : ℝ) * (f Au - f Av) := by
    -- Case 1: x, y ∉ {u, v}: term x y = termA x y (exact cancellation!).
    have hcase_good : ∀ x y : Fin n, x ≠ u → x ≠ v → y ≠ u → y ≠ v → term x y - termA x y = 0 := by
      intro x y hxu hxv hyu hyv
      have hgood : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := ⟨hxu, hxv, hyu, hyv⟩
      have hAu : swapSlice x y Au = insertSlice (swapAvoid x y A).1 u (swapAvoid x y A).2.1 := by
        apply Subtype.ext; ext z
        simp only [Au, insertSlice, mem_swapSlice, Finset.mem_insert]
        rw [swapAvoid_val hgood, mem_swapSlice]
        by_cases hzu : z = u
        · subst hzu; simp [Equiv.swap_apply_of_ne_of_ne hxu.symm hyu.symm]
        · simp [hzu, show Equiv.swap x y z ≠ u from fun h =>
            hzu (by rw [← Equiv.swap_apply_self x y z, h, Equiv.swap_apply_of_ne_of_ne hxu.symm hyu.symm])]
      have hAv : swapSlice x y Av = insertSlice (swapAvoid x y A).1 v (swapAvoid x y A).2.2 := by
        apply Subtype.ext; ext z
        simp only [Av, insertSlice, mem_swapSlice, Finset.mem_insert]
        rw [swapAvoid_val hgood, mem_swapSlice]
        by_cases hzv : z = v
        · subst hzv; simp [Equiv.swap_apply_of_ne_of_ne hxv.symm hyv.symm]
        · simp [hzv, show Equiv.swap x y z ≠ v from fun h =>
            hzv (by rw [← Equiv.swap_apply_self x y z, h, Equiv.swap_apply_of_ne_of_ne hxv.symm hyv.symm])]
      simp only [term, termA, hAu, hAv]; ring
    -- Case 2: (x, y) = (u, v) or (v, u): term = 2(f Au - f Av), termA = 0.
    have hswap_uv_Au : swapSlice u v Au = Av := by
      apply Subtype.ext; ext z
      simp only [Au, Av, insertSlice, mem_swapSlice, Finset.mem_insert]
      by_cases hzu : z = u
      · subst hzu; simp [huv, huv.symm, A.2.1, A.2.2]
      · by_cases hzv : z = v
        · subst hzv; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hzu hzv, hzu, hzv]
    have hswap_uv_Av : swapSlice u v Av = Au := by
      rw [← hswap_uv_Au, swapSlice_invol]
    have hcase_uv : term u v - termA u v = 2 * (f Au - f Av) := by
      have hng : ¬(u ≠ u ∧ u ≠ v ∧ v ≠ u ∧ v ≠ v) := fun h => h.1 rfl
      simp only [term, termA, swapAvoid, hng, ↓reduceDIte, hswap_uv_Au, hswap_uv_Av]; ring
    have hcase_vu : term v u - termA v u = 2 * (f Au - f Av) := by
      have hng : ¬(v ≠ u ∧ v ≠ v ∧ u ≠ u ∧ u ≠ v) := fun h => h.2.1 rfl
      simp only [term, termA, swapAvoid, hng, ↓reduceDIte, swapSlice_comm v u,
        hswap_uv_Au, hswap_uv_Av]; ring
    -- Case 3: For each z ∉ {u, v}, (u, z) + (v, z) contributes f Au - f Av!
    have hcase_z : ∀ z : Fin n, z ≠ u → z ≠ v →
        (term u z - termA u z) + (term v z - termA v z) = f Au - f Av := by
      intro z hzu hzv
      have hng1 : ¬(u ≠ u ∧ u ≠ v ∧ z ≠ u ∧ z ≠ v) := fun h => h.1 rfl
      have hng2 : ¬(v ≠ u ∧ v ≠ v ∧ z ≠ u ∧ z ≠ v) := fun h => h.2.1 rfl
      simp only [term, termA, swapAvoid, hng1, hng2, ↓reduceDIte]
      by_cases hzA : z ∈ A.1.1
      · have h1 : swapSlice u z Au = Au := swapSlice_eq_self_of_mem
          (by simp [Au, insertSlice]) (by simp [Au, insertSlice, hzA])
        have h2 : swapSlice v z Av = Av := swapSlice_eq_self_of_mem
          (by simp [Av, insertSlice]) (by simp [Av, insertSlice, hzA])
        have h3 : swapSlice u z Av = swapSlice v z Au := by
          apply Subtype.ext; ext w
          simp only [Au, Av, insertSlice, mem_swapSlice, Finset.mem_insert]
          by_cases hwu : w = u
          · subst hwu; simp [Equiv.swap_apply_of_ne_of_ne huv hzu.symm, hzA]
          · by_cases hwv : w = v
            · subst hwv; simp [Equiv.swap_apply_of_ne_of_ne huv.symm hzv.symm, hzA]
            · by_cases hwz : w = z
              · subst hwz; simp [huv, huv.symm, A.2.1, A.2.2]
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwz, Equiv.swap_apply_of_ne_of_ne hwv hwz,
                  hwu, hwv]
        rw [h1, h2, h3]; ring
      · have h1 : swapSlice u z Av = Av := swapSlice_eq_self_of_not_mem
          (by simp [Av, insertSlice, huv, A.2.1]) (by simp [Av, insertSlice, hzv, hzA])
        have h2 : swapSlice v z Au = Au := swapSlice_eq_self_of_not_mem
          (by simp [Au, insertSlice, huv.symm, A.2.2]) (by simp [Au, insertSlice, hzu, hzA])
        have h3 : swapSlice u z Au = swapSlice v z Av := by
          apply Subtype.ext; ext w
          simp only [Au, Av, insertSlice, mem_swapSlice, Finset.mem_insert]
          by_cases hwu : w = u
          · subst hwu; simp [Equiv.swap_apply_of_ne_of_ne huv hzu.symm, hzu, huv, hzA, A.2.1]
          · by_cases hwv : w = v
            · subst hwv; simp [Equiv.swap_apply_of_ne_of_ne huv.symm hzv.symm, hzv, huv.symm, hzA, A.2.2]
            · by_cases hwz : w = z
              · subst hwz; simp
              · simp [Equiv.swap_apply_of_ne_of_ne hwu hwz, Equiv.swap_apply_of_ne_of_ne hwv hwz,
                  hwu, hwv]
        rw [h1, h2, h3]; ring
    -- Split the outer sum over x into u, v, and z ∈ (univ.erase u).erase v!
    let U : Finset (Fin n) := (Finset.univ.erase u).erase v
    have hUcard : U.card = n - 2 := by
      have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hn2 : 2 ≤ n := by
      have hcard : 2 ≤ Fintype.card (Fin n) := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair huv, Finset.card_univ] at hc
        exact hc
      simpa using hcard
    have hsplit_fin : ∀ g : Fin n → ℝ, ∑ x : Fin n, g x = g u + g v + ∑ z ∈ U, g z := by
      intro g
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ u)]
      have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase u) g hv]
      ring
    have hsym_pair : ∀ x y : Fin n, term x y - termA x y = term y x - termA y x := by
      intro x y
      simp only [term, termA, swapSlice_comm, swapAvoid_comm]
    have hdiag0 : ∀ x : Fin n, term x x - termA x x = 0 := by
      intro x
      simp only [term, termA, swapSlice_self, swapAvoid_self]; ring
    rw [hsplit_fin (fun x => ∑ y : Fin n, (term x y - termA x y))]
    rw [hsplit_fin (fun y => term u y - termA u y), hsplit_fin (fun y => term v y - termA v y)]
    rw [hdiag0 u, hdiag0 v, hcase_uv, hcase_vu]
    have hrow_z : ∑ z ∈ U, ∑ y : Fin n, (term z y - termA z y) =
        ∑ z ∈ U, ((term u z - termA u z) + (term v z - termA v z)) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hsplit_fin (fun y => term z y - termA z y)]
      have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
      have hrest : ∑ w ∈ U, (term z w - termA z w) = 0 :=
        Finset.sum_eq_zero fun w hw =>
          hcase_good z w hzu hzv (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            (Finset.mem_erase.mp hw).1
      rw [hrest, add_zero, hsym_pair z u, hsym_pair z v]
    rw [hrow_z]
    have hsumU : ∑ z ∈ U, ((term u z - termA u z) + (term v z - termA v z)) =
        ((n - 2 : ℕ) : ℝ) * (f Au - f Av) := by
      have : ∑ z ∈ U, ((term u z - termA u z) + (term v z - termA v z)) =
          ∑ _z ∈ U, (f Au - f Av) :=
        Finset.sum_congr rfl fun z hz =>
          hcase_z z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 (Finset.mem_erase.mp hz).1
      rw [this, Finset.sum_const, hUcard, nsmul_eq_mul]
    have hsumU_split : (∑ z ∈ U, (term u z - termA u z)) + (∑ z ∈ U, (term v z - termA v z)) =
        ((n - 2 : ℕ) : ℝ) * (f Au - f Av) := by
      rw [← Finset.sum_add_distrib]; exact hsumU
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn2, Nat.cast_ofNat]
    rw [hcast] at hsumU hsumU_split
    linarith
  have hsub_eq : ∑ x : Fin n, ∑ y : Fin n, term x y -
      ∑ x : Fin n, ∑ y : Fin n, termA x y = 2 * (n : ℝ) * (f Au - f Av) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]; exact hdiff_sum
  have hL : (2 * (n : ℝ))⁻¹ * ∑ x : Fin n, ∑ y : Fin n, (f Au - f (swapSlice x y Au)) -
      (2 * (n : ℝ))⁻¹ * ∑ x : Fin n, ∑ y : Fin n, (f Av - f (swapSlice x y Av)) =
      (2 * (n : ℝ))⁻¹ * ∑ x : Fin n, ∑ y : Fin n, term x y := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => by simp only [term, Finset.sum_sub_distrib]
  rw [hL]
  have hmul_eq : (2 * (n : ℝ))⁻¹ * (2 * (n : ℝ) * (f Au - f Av)) = f Au - f Av := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hn0]
  have hR : ∑ x : Fin n, ∑ y : Fin n, term x y =
      2 * (n : ℝ) * (f Au - f Av) + ∑ x : Fin n, ∑ y : Fin n, termA x y := by linarith
  rw [hR, mul_add, hmul_eq]
  rfl

/-- Exponential gradient intertwining: `∇_{uv} P_{k+1,t} = e^{-t} P_{k,t}^{(-uv)} ∇_{uv}`. -/
theorem gradOp_intertwine_heat (n k : ℕ) (hn : 0 < n) {u v : Fin n} (huv : u ≠ v)
    (hk : k + 2 ≤ n) (t : ℝ) (f : Slice n (k + 1) → ℝ) :
    gradOp u v ((sliceGen n (k + 1) ((Nat.le_succ (k + 1)).trans hk)).heatOp t f) =
      Real.exp (-t) • (sliceGenAvoid n k huv hk).heatOp t (gradOp u v f) := by
  let Φ : (Slice n (k + 1) → ℝ) →ₗ[ℝ] (AvoidSlice n k u v → ℝ) :=
    { toFun := gradOp u v
      map_add' := fun f g => by ext A; simp only [gradOp, Pi.add_apply]; ring
      map_smul' := fun c f => by ext A; simp only [gradOp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hint : ∀ g, Φ (((-t) • sliceGenMat n (k + 1)) *ᵥ g) =
      ((-t) • (1 + sliceGenAvoidMat n k u v)) *ᵥ (Φ g) := by
    intro g
    simp only [Matrix.smul_mulVec, map_smul, Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradOp_intertwine_gen n k hn huv g]
  have hexp := matExp_mulVec_intertwine Φ ((-t) • sliceGenMat n (k + 1))
    ((-t) • (1 + sliceGenAvoidMat n k u v)) hint f
  have hsplit : (-t) • (1 + sliceGenAvoidMat n k u v) =
      (-t) • (1 : Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ) +
        (-t) • sliceGenAvoidMat n k u v := smul_add _ _ _
  have hcomm : Commute ((-t) • (1 : Matrix (AvoidSlice n k u v) (AvoidSlice n k u v) ℝ))
      ((-t) • sliceGenAvoidMat n k u v) := by
    ext S T; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul]
  rw [hsplit, matExp_add_of_commute hcomm, matExp_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec] at hexp
  exact hexp

end SliceDef

end SliceRevHyper
