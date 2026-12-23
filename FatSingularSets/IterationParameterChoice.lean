module

public import FatSingularSets.IterationContact

@[expose] public section

/-!
# Choice of the iteration size

One integer realizes all three scale requirements, including the marker
condition in (choicem). It can be taken to be the least such integer.
-/

namespace FatSingularSets

open CellCutoff (transitionScale etaFrozen)

/-- The three conditions in (choicem). The marker threshold is expressed in
terms of the chosen tolerance `δ`; it equals the threshold of the paper for
`δ = σ₀ μ / 8`. -/
structure IterationSizeChoice (l m : ℕ) (s α R K T ε μ δ c₁ cLower cUpper : ℝ) : Prop where
  copies_ge : 2 ≤ m
  separation : 40 * R * m * lengthScale s m ≤ 1
  collar : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m
  marker : 1 + μ * etaFrozen (transitionScale T ε) / δ ≤ gradientScale s α m
  comparison_gap : 12 * (l : ℝ) * c₁ * cLower * cUpper * transitionScale T ε ≤ gradientScale s α m

/-- The marker scale condition gives the uniform admissibility bound used in
(xiw2). -/
theorem IterationSizeChoice.marker_admissible
    {l m : ℕ} {s α R K T ε μ δ c₁ cLower cUpper : ℝ}
    (h : IterationSizeChoice l m s α R K T ε μ δ c₁ cLower cUpper)
    (hs : 0 < s) (hα : 0 < α) (hδ : 0 < δ) :
    μ * etaFrozen (transitionScale T ε) / (gradientScale s α m - 1) ≤ δ := by
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from Nat.lt_of_succ_le h.copies_ge)
  have hr : 0 < lengthScale s m := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : lengthScale s m < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 1 < gradientScale s α m :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr₁ (neg_neg_of_pos hα)
  have hdiv : μ * etaFrozen (transitionScale T ε) / δ ≤ gradientScale s α m - 1 := by
    linarith only [h.marker]
  apply (div_le_iff₀ (sub_pos.mpr hΛ)).2
  simpa only [mul_comm δ] using (div_le_iff₀ hδ).1 hdiv

/-- All three scale conditions hold simultaneously for a least iteration size. -/
theorem exists_least_iterationSize (l : ℕ) {s α : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hα : 0 < α)
    (R K T ε μ δ c₁ cLower cUpper : ℝ) :
    ∃ m : ℕ, IterationSizeChoice l m s α R K T ε μ δ c₁ cLower cUpper ∧
      ∀ n : ℕ, IterationSizeChoice l n s α R K T ε μ δ c₁ cLower cUpper → m ≤ n := by
  classical
  have hex : ∃ m : ℕ, IterationSizeChoice l m s α R K T ε μ δ c₁ cLower cUpper := by
    obtain ⟨m, hm, hs, hc, hδ, hq⟩ := exists_iteration_size hs hs₁ hα R
      (4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α))
      (1 + μ * etaFrozen (transitionScale T ε) / δ)
      (12 * (l : ℝ) * c₁ * cLower * cUpper * transitionScale T ε)
    exact ⟨m, hm, hs, hc, hδ, hq⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hn => Nat.find_min' hex hn⟩

/-- For the paper's choice `δ₀ = σ₀ μ / 8`, the marker threshold is exactly
the one in (choicem). -/
theorem iteration_marker_threshold_eq {σ μ T ε : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) :
    1 + μ * etaFrozen (transitionScale T ε) / (σ * μ / 8) =
      1 + 8 * etaFrozen (transitionScale T ε) / σ := by
  field_simp [hσ.ne', hμ.ne']


open CellCutoff (center)
open CellMap (phi initialProfile firstReplacement)
open CellQuadratic (GradientBlocks)
open NearComparison (HasSingleCellBounds)

/-- Uniform single-cell estimates yield the contact integrand at the selected
iteration size, with no separate scale-choice or marker assumption. -/
theorem exists_cellIteration_contactIntegrand_of_uniformSingleCell (l : ℕ)
    {s α R K T ε μ δ c₁ cLower cUpper : ℝ} (hl : 2 ≤ l)
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 4 ≤ T) (hε : 0 < ε) (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (h₁ : 1 ≤ c₁) (hLower : 1 ≤ cLower) (hUpper : 1 ≤ cUpper)
    (hCell : ∀ {m : ℕ}, 2 ≤ m → (∀ i : Fin m, Function.Injective (phi R i)) ∧
      HasSingleCellBounds l m R K (s / 2 + α) T ε μ δ c₁ cLower cUpper) :
    ∃ m : ℕ, IterationSizeChoice l m s α R K T ε μ δ c₁ cLower cUpper ∧
      (∀ i : Fin m, Function.Injective (phi R i)) ∧
      let r := lengthScale s m
      let Λ := gradientScale s α m
      let γ := s / 2 + α
      let U₀ := initialProfile l m R K γ
      let U₁ := firstReplacement l m R K γ T ε μ r Λ
      let U := iterationLimit r (r * Λ) (center m) U₀ U₁
      let C := cantorNested R r (center m)
      let J := liftedGradientImage U C
      let P := liftedQ l m
      ∃ (ν L : ℝ) (G : LiftedGradientSpace (GradientBlocks l m) → ℝ),
        0 < ν ∧ ν ≤ L ∧ (l : ℝ) ≤ L ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
        (∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
          fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2) ∧
        ∀ x ∈ J, G x = P x ∧ fderiv ℝ G x = fderiv ℝ P x := by
  have hs₁ : s < 1 := by linarith only [hα, hα']
  obtain ⟨m, hm, _⟩ := exists_least_iterationSize l hs hs₁ hα R K T ε μ δ c₁ cLower cUpper
  obtain ⟨hφ, hmCell⟩ := hCell hm.copies_ge
  have hT₀ : 0 ≤ T := by linarith only [hT]
  have hτ : 1 ≤ transitionScale T ε := (show 1 ≤ T by linarith only [hT]).trans
    (CellCutoff.le_transitionScale hT₀ hε.le)
  have hν : 0 ≤ μ * etaFrozen (transitionScale T ε) :=
    mul_nonneg hμ ((zero_le_one.trans hτ).trans (CellCutoff.etaFrozen_mem_Icc hτ).1)
  refine ⟨m, hm, hφ, ?_⟩
  exact exists_cellIteration_contactIntegrand_of_singleCell l m hl hs hα hα' hm.copies_ge
    hR hK (by linarith only [hT]) hε hτ hφ hm.separation hm.collar h₁ hLower hUpper
    hm.comparison_gap hν (hm.marker_admissible hs hα hδ) hmCell

end FatSingularSets
