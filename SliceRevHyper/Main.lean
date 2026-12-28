module

public import SliceRevHyper.SliceTime
public import SliceRevHyper.SliceCost

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix ENNReal

namespace SliceRevHyper

/-- **Theorem 1 (`thm:slice`, Exchange on the slice)**:
for fixed finite `q < p < 1`:
1. `(eq:finite)` For every `1 ≤ k ≤ n / 2`, `T⁻_{p,q}(L_k) ≤ τ(p, q) / (1 - 2(k - 1)/n)`.
2. `(eq:limit)` As `k / n → 0` with `1 ≤ k ≤ n / 2`, `T⁻_{p,q}(L_k) = τ(p, q) + O_{p,q}(k / n)`.
3. For conjugate orders `(1 - p)(1 - q) = 1`, `τ(p, q) = -log(1 - p)` and `T⁻_{p,q}(L_k) ≥ τ(p, q)`.
4. Away from conjugacy, `τ(p, q) - T⁻_{p,q}(L_1) = Θ_{p,q}(1 / n)` and the `O(k / n)` error
   cannot be replaced uniformly by `o(k / n)`. -/
theorem thm_slice {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    (∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
        ENNReal.ofReal (tau p q / (1 - ((2 : ℕ) : ℝ) * ((k : ℝ) - 1) / (n : ℝ)))) ∧
    (∃ δ > 0, ∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      (k : ℝ) / (n : ℝ) ≤ δ →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≠ ⊤ ∧
      |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤
        C * ((k : ℝ) / (n : ℝ))) ∧
    (IsConjugate p q →
      tau p q = -Real.log (1 - p) ∧
      ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
        ENNReal.ofReal (tau p q) ≤ (sliceGen n k (rankLE h2k)).revHyperTime p q) ∧
    (¬ IsConjugate p q →
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
        let T := (sliceGen n 1 ((Nat.le_succ 1).trans hn)).revHyperTime p q
        T ≠ ⊤ ∧ c₁ / (n : ℝ) ≤ tau p q - T.toReal ∧ tau p q - T.toReal ≤ c₂ / (n : ℝ)) ∧
      ¬ (∀ c > 0, ∃ δ > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
        (k : ℝ) / (n : ℝ) ≤ δ →
        |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤
          c * ((k : ℝ) / (n : ℝ)))) :=
  ⟨fun _ _ hk1 h2k => by simpa only [Nat.cast_ofNat] using slice_time_finite_bound hqp hp1 hk1 h2k,
   slice_time_asymptotic hqp hp1,
   fun hconj =>
     ⟨(slice_time_conjugate hqp hp1 hconj (n := 2) (k := 1) (le_refl 1) (le_refl 2)).1,
      fun _ _ hk1 h2k => (slice_time_conjugate hqp hp1 hconj hk1 h2k).2⟩,
   fun hnc => ⟨slice_time_nonconjugate_rank_one hqp hp1 hnc, slice_time_not_little_o hqp hp1 hnc⟩⟩

/-- **Theorem 2 (`thm:cost`, Strict loss for all-input inequalities)**:
for fixed finite `q < p < 1`:
1. `(eq:uniform)` Uniformly in `r ∈ [q, p]` and `1 ≤ k ≤ n / 2`, `B_r(L_k) = B(r) + O_{p,q}(k / n)`.
2. For every `1 ≤ k ≤ n / 2`, `r ↦ (B_r(L_k)).toReal` is integrable on `[q, p]` and
   `T⁻_{p,q}(L_k) ≤ ∫_q^p B_r(L_k) dr`.
3. `(eq:sep)` `∫_q^p B_r(L_k) dr = I_{p,q} + O_{p,q}(k / n)` and `τ(p, q) < I_{p,q}`. -/
theorem thm_cost {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      ∀ r ∈ Set.Icc q p,
        (sliceGen n k (rankLE h2k)).powerEntropyCost r ≠ ⊤ ∧
        |((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal - scalarCostB r| ≤
          C * ((k : ℝ) / (n : ℝ))) ∧
    (∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      IntervalIntegrable (fun r => ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal)
        MeasureTheory.volume q p ∧
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
        ENNReal.ofReal (∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal)) ∧
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      |(∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) - integratedCostI p q| ≤
        C * ((k : ℝ) / (n : ℝ))) ∧
    tau p q < integratedCostI p q := by
  have hunif := slice_cost_uniform_asymptotic hqp hp1
  have hint_asy := slice_integrated_cost_asymptotic hqp hp1
  refine ⟨hunif, fun n k hk1 h2k => ?_, hint_asy.1, hint_asy.2⟩
  have hint := slice_cost_intervalIntegrable hqp hp1 hk1 h2k
  rcases hunif with ⟨_, _, hbound⟩
  refine ⟨hint, revHyperTime_le_integral_cost (sliceGen n k (rankLE h2k)) hqp hp1
    (fun r hr => (hbound n k hk1 h2k r hr).1) hint⟩

/-- **Lemma 3 (`lem:scalar`)**:
sharp scalar resampling constant `0 < ρ_* ≤ ρ₀ < 1`, equality iff `(1 - p)(1 - q) = 1`,
unique strict-curvature contact off conjugacy, and universal admissibility for every finite law `π`. -/
theorem lem_scalar {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    (0 < rhoStar p q ∧ rhoStar p q ≤ rhoZero p q ∧ rhoZero p q < 1) ∧
    (rhoStar p q = rhoZero p q ↔ IsConjugate p q) ∧
    (¬ IsConjugate p q →
      ∃ xstar : ℝ, (0 < xstar ∧ xstar ≠ 1 ∧ deltaRho p q (rhoStar p q) xstar = 0 ∧
        0 < (1 - p) * xstar ^ (p - ((2 : ℕ) : ℝ)) -
          (rhoStar p q) ^ 2 * (1 - q) * (1 + rhoStar p q * (xstar - 1)) ^ (q - ((2 : ℕ) : ℝ))) ∧
        ∀ y : ℝ, 0 < y ∧ y ≠ 1 ∧ deltaRho p q (rhoStar p q) y = 0 → y = xstar) ∧
    (∀ {α : Type} [Fintype α] (π : Law α) {ρ : ℝ}, 0 ≤ ρ → ρ ≤ rhoStar p q →
      ∀ f : α → ℝ, (∀ x, 0 < f x) →
        powerMean π p f ≤ powerMean π q (resamplingOp π ρ f)) :=
  ⟨⟨rhoStar_pos hqp hp1, rhoStar_le_rhoZero hqp hp1, (rhoZero_pos_lt_one hqp hp1).2⟩,
   rhoStar_eq_rhoZero_iff_conjugate hqp hp1,
   fun hnc => by simpa only [Nat.cast_ofNat] using exists_unique_contact hqp hp1 hnc,
   by intro α _ π ρ hρ0 hρ f hf; exact powerMean_resampling_ge π hqp hp1 hρ0 hρ hf⟩

/-- **Lemma 4 (`lem:rare`, A rare event)**:
on a two-point law with masses `ε, 1 - ε`, admissibility of `R_ρ` implies `ρ ≤ ρ₀` for all `ε ∈ (0, 1)`
and `ρ ≤ ρ_* + C ε` for small `ε`. -/
theorem lem_rare {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    (∀ {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1), 0 ≤ ρ → ρ ≤ 1 →
      (∀ f : Bool → ℝ, (∀ b, 0 < f b) →
        powerMean (Law.twoPoint ε hε0 hε1) p f ≤
          powerMean (Law.twoPoint ε hε0 hε1) q (resamplingOp (Law.twoPoint ε hε0 hε1) ρ f)) →
      ρ ≤ rhoZero p q) ∧
    (∃ C > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ε (h0 : 0 < ε) (h1 : ε < 1), ε < ε₀ →
        ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
          (∀ f : Bool → ℝ, (∀ b, 0 < f b) →
            powerMean (Law.twoPoint ε h0 h1) p f ≤
              powerMean (Law.twoPoint ε h0 h1) q (resamplingOp (Law.twoPoint ε h0 h1) ρ f)) →
          ρ ≤ rhoStar p q + C * ε) :=
  ⟨fun hε0 hε1 hρ0 hρ1 hadm => rare_event_le_rhoZero hqp hp1 hε0 hε1 hρ0 hρ1 hadm,
   rare_event_upper hqp hp1⟩

/-- **Proposition 5 (`prop:one`, Rank-one nonconjugate gap)**:
away from conjugacy, uniform resampling on `Fin n` satisfies reverse hypercontractivity at
`ρ = ρ_* + c / n` and its threshold satisfies `τ(p, q) - T⁻_{p,q}(I - Π_n) = Θ_{p,q}(1 / n)`. -/
theorem prop_one {p q : ℝ} (hqp : q < p) (hp1 : p < 1) (hnc : ¬ IsConjugate p q) :
    (∃ c > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
      let _ : Nonempty (Fin n) := ⟨⟨0, (Nat.le_succ 1).trans hn⟩⟩
      rhoStar p q + c / (n : ℝ) ≤ 1 ∧
      ∀ f : Fin n → ℝ, (∀ i, 0 < f i) →
        powerMean (Law.uniform (Fin n)) p f ≤
          powerMean (Law.uniform (Fin n)) q
            (resamplingOp (Law.uniform (Fin n)) (rhoStar p q + c / (n : ℝ)) f)) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, (hn : 2 ≤ n) →
      let _ : Nonempty (Fin n) := ⟨⟨0, (Nat.le_succ 1).trans hn⟩⟩
      let T := (RevGenerator.resamplingGen (Law.uniform (Fin n))).revHyperTime p q
      T ≠ ⊤ ∧ c₁ / (n : ℝ) ≤ tau p q - T.toReal ∧ tau p q - T.toReal ≤ c₂ / (n : ℝ)) :=
  ⟨rank_one_margin hqp hp1 hnc, rank_one_time_gap hqp hp1 hnc⟩

/-- **Lemma 6 (`lem:extend`, One-element extension)**:
for `2k + 2 ≤ n` and `t > 0`, the conditional matrices `T_{AB}` are doubly stochastic,
the coefficients satisfy `0 ≤ b_{AB} ≤ e^{-(1 - 2k/n) t}`, and the exact extension identity
`(eq:extend)` holds for all `f, g : Slice n (k + 1) → ℝ`. -/
theorem lem_extend {n k : ℕ} (h2k : 2 * k + 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    (∀ A B : Slice n k,
      (∀ x y, 0 ≤ condTransMat h2k t A B x y) ∧
      (∀ x, ∑ y : CoAlphabet B, condTransMat h2k t A B x y = 1) ∧
      (∀ y, ∑ x : CoAlphabet A, condTransMat h2k t A B x y = 1)) ∧
    (∀ A B : Slice n k,
      0 ≤ bCoeff h2k t A B ∧ bCoeff h2k t A B ≤ Real.exp (-t * (1 - ((2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)))) ∧
    (∀ f g : Slice n (k + 1) → ℝ,
      (sliceLaw n (k + 1) (nextRankLE h2k)).inner f ((sliceGen n (k + 1) (nextRankLE h2k)).heatOp t g) =
        (sliceLaw n k ((Nat.le_succ k).trans (nextRankLE h2k))).expect (fun A =>
          ∑ B : Slice n k, (sliceGen n k ((Nat.le_succ k).trans (nextRankLE h2k))).heatKernel t A B *
            (coLaw A (nextRankLE h2k)).inner (fun x => f (insertSlice A x.1 x.2))
              (condTransMat h2k t A B *ᵥ fun y => g (insertSlice B y.1 y.2)))) :=
  ⟨fun A B => condTransMat_doubly_stochastic h2k ht A B,
   fun A B => by simpa only [Nat.cast_ofNat] using bCoeff_bounds h2k ht A B,
   fun f g => slice_extension_identity h2k ht f g⟩

/-- **Lemma 7 (`lem:B`)**:
continuity of `B` on `[q, p] ⊂ (-∞, 1)`, common compact maximizer interval `[a, b] ⊂ (0, ∞)`,
`B(0) = 1 / 2`, strict local gap `B(r) > 1 / (2(1 - r))` for `r ≠ 0`, and independent resampling bound
`B_r(I - Π) ≤ B(r)`. -/
theorem lem_B {p q : ℝ} (hqp : q ≤ p) (hp1 : p < 1) :
    ContinuousOn scalarCostB (Set.Icc q p) ∧
    (∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∀ r ∈ Set.Icc q p, (∃ x ∈ Set.Icc a b, costJ r x = scalarCostB r) ∧
        ∀ x > 0, costJ r x = scalarCostB r → x ∈ Set.Icc a b) ∧
    scalarCostB 0 = 1 / ((2 : ℕ) : ℝ) ∧
    (∀ r < 1, r ≠ 0 → (((2 : ℕ) : ℝ) * (1 - r))⁻¹ < scalarCostB r) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (π : Law α) {r : ℝ}, r < 1 →
      (RevGenerator.resamplingGen π).powerEntropyCost r ≤ ENNReal.ofReal (scalarCostB r)) :=
  ⟨(scalarCostB_continuousOn hqp hp1).1,
   (scalarCostB_continuousOn hqp hp1).2,
   by simpa only [Nat.cast_ofNat] using scalarCostB_zero,
   fun _ hr hr0 => by simpa only [Nat.cast_ofNat] using scalarCostB_gt_local hr hr0,
   by intro α _ _ π r hr; exact resampling_cost_le_B π hr⟩

/-- **Proposition 8 (`prop:upper`, `eq:harmonic`)**:
for `1 ≤ k ≤ n / 2` and `r < 1`, `B_0(L_k) = 1 / 2` and
`B_r(L_k) ≤ B(r) * (n / k) * ∑_{j=1}^k 1/(n - k + j) ≤ B(r) / (1 - k / n)`. -/
theorem prop_upper {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    (sliceGen n k (rankLE h2k)).powerEntropyCost 0 = ENNReal.ofReal (1 / ((2 : ℕ) : ℝ)) ∧
    ∀ {r : ℝ}, r < 1 →
      let harm : ℝ := ((n : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (((n - k : ℕ) + j : ℕ) : ℝ)⁻¹
      (sliceGen n k (rankLE h2k)).powerEntropyCost r ≤ ENNReal.ofReal (scalarCostB r * harm) ∧
        scalarCostB r * harm ≤ scalarCostB r / (1 - (k : ℝ) / (n : ℝ)) :=
  ⟨by simpa only [Nat.cast_ofNat] using (slice_cost_zero_eq_half hk1
      ((add_le_add (le_refl k) hk1).trans ((two_mul k).symm.le.trans h2k))),
   fun hr => slice_cost_harmonic_upper hk1 h2k hr⟩

/-- The Poincaré inequality for every rank together with the finite and sparse time bounds,
the uniform and integrated cost estimates, and strict separation of the limiting constants.
The conjugate and nonconjugate refinements are separate clauses of `thm_slice`. -/
theorem main {p q : ℝ} (hqp : q < p) (hp1 : p < 1) :
    (∀ n k : ℕ, (hk : k ≤ n) → ∀ f : Slice n k → ℝ,
      variance (sliceLaw n k hk) f ≤ (sliceGen n k hk).dirichlet f f) ∧
    (∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
        ENNReal.ofReal (tau p q / (1 - ((2 : ℕ) : ℝ) * ((k : ℝ) - 1) / (n : ℝ)))) ∧
    (∃ δ > 0, ∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      (k : ℝ) / (n : ℝ) ≤ δ →
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≠ ⊤ ∧
      |((sliceGen n k (rankLE h2k)).revHyperTime p q).toReal - tau p q| ≤
        C * ((k : ℝ) / (n : ℝ))) ∧
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      ∀ r ∈ Set.Icc q p,
        (sliceGen n k (rankLE h2k)).powerEntropyCost r ≠ ⊤ ∧
        |((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal - scalarCostB r| ≤
          C * ((k : ℝ) / (n : ℝ))) ∧
    (∃ C > 0, ∀ n k : ℕ, (hk1 : 1 ≤ k) → (h2k : 2 * k ≤ n) →
      IntervalIntegrable (fun r => ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal)
        MeasureTheory.volume q p ∧
      (sliceGen n k (rankLE h2k)).revHyperTime p q ≤
        ENNReal.ofReal (∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) ∧
      |(∫ r in q..p, ((sliceGen n k (rankLE h2k)).powerEntropyCost r).toReal) - integratedCostI p q| ≤
        C * ((k : ℝ) / (n : ℝ))) ∧
    tau p q < integratedCostI p q := by
  have hT := thm_slice hqp hp1
  have hC := thm_cost hqp hp1
  rcases hC.2.2.1 with ⟨C, hCpos, hint_err⟩
  refine ⟨fun n k hk f => sliceGen_poincare n k hk f, hT.1, hT.2.1, hC.1,
    ⟨C, hCpos, fun n k hk1 h2k =>
      ⟨(hC.2.1 n k hk1 h2k).1, (hC.2.1 n k hk1 h2k).2, hint_err n k hk1 h2k⟩⟩,
    hC.2.2.2⟩

end SliceRevHyper
