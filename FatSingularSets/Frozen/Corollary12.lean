module

public import FatSingularSets.DimensionRealization
public import FatSingularSets.PartialRegularity

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

namespace FatSingularSets

/-- Corollary 1.2, with the approved supremum instance made explicit. -/
theorem singular_set_dimension_supremum :
  ∀ n : ℕ, 3 ≤ n →
  let dimensions : Set ℝ≥0∞ :=
    {d | ∃ (N : ℕ) (Ω : Set (Euclidean n)) (ν L : ℝ) (F : GradientMatrix N n → ℝ)
      (u : Euclidean n → Euclidean N) (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      0 < N ∧ IsOpen Ω ∧ IsUniformlyConvexIntegrand ν L F ∧ IsLocalMinimizer F Ω u G ∧
      d = dimH (singularSet Ω G)}
  @sSup ℝ≥0∞
      (ENNReal.instCompleteLinearOrder.toConditionallyCompleteLinearOrderBot
        |>.toConditionallyCompleteLinearOrder
        |>.toConditionallyCompleteLattice
        |>.toConditionallyCompletePartialOrder
        |>.toConditionallyCompletePartialOrderSup
        |>.toSupSet)
      dimensions = ENNReal.ofReal ((n : ℝ) - 2) ∧
    ENNReal.ofReal ((n : ℝ) - 2) ∉ dimensions := by
  intro n hn
  change sSup (localSingularDimensions n) = ENNReal.ofReal ((n : ℝ) - 2) ∧
    ENNReal.ofReal ((n : ℝ) - 2) ∉ localSingularDimensions n
  refine localSingularDimensions_supremum_of_strict hn ?_
  rintro d ⟨N, Ω, ν, L, F, u, G, _, hΩ, hF, hmin, rfl⟩
  exact hmin.dimH_singularSet_lt hn hF hΩ

end FatSingularSets
