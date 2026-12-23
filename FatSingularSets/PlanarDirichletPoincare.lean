module

public import FatSingularSets.DirichletPoincare

@[expose] public section

/-!
# Planar Dirichlet Poincaré inequality
-/

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace FatSingularSets

private noncomputable def planarDirichletConstant (N : ℕ) (Ω : Set (Euclidean 2)) : ℝ≥0 :=
  eLpNormLESNormFDerivOfLeConst (Euclidean N) volume Ω 1 2 * (volume Ω).toNNReal ^ (1 / 2 : ℝ)

set_option synthInstance.maxHeartbeats 100000 in
private theorem eLpNorm_smooth_le_planarDirichletConstant {N : ℕ}
    {Ω : Set (Euclidean 2)} (hΩ : Bornology.IsBounded Ω)
    {ψ : Euclidean 2 → Euclidean N} (hψ : SmoothCompactlySupportedIn Ω ψ) :
    eLpNorm ψ 2 (volume.restrict Ω) ≤ (planarDirichletConstant N Ω : ℝ≥0∞) *
      eLpNorm (fderiv ℝ ψ) 2 (volume.restrict Ω) := by
  let μ : Measure (Euclidean 2) := volume.restrict Ω
  let D := fderiv ℝ ψ
  have hψ₁ : ContDiff ℝ 1 ψ := contDiff_infty.mp hψ.1 1
  have hs : Function.support ψ ⊆ Ω := (subset_tsupport ψ).trans hψ.2.2
  have hds : Function.support D ⊆ Ω := (support_fderiv_subset ℝ).trans hψ.2.2
  have hDm : AEStronglyMeasurable D volume :=
    (hψ₁.continuous_fderiv (by norm_num)).aestronglyMeasurable
  have hdim : (1 : ℝ≥0) < Module.finrank ℝ (Euclidean 2) := by simp
  have hpq : (1 : ℝ)⁻¹ - (Module.finrank ℝ (Euclidean 2) : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hP := eLpNorm_le_eLpNorm_fderiv_of_le (μ := (volume : Measure (Euclidean 2)))
    (p := 1) (q := 2) hψ₁ hs le_rfl hdim hpq hΩ
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
    (hDm.restrict (s := Ω))
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num] at hcmp
  have hΩfin : volume Ω ≠ ⊤ := hΩ.measure_lt_top.ne
  calc
    eLpNorm ψ 2 μ = eLpNorm ψ 2 volume :=
      eLpNorm_restrict_eq_of_support_subset hψ.1.continuous.aestronglyMeasurable hs
    _ ≤ (eLpNormLESNormFDerivOfLeConst (Euclidean N) volume Ω 1 2 : ℝ≥0∞) *
        eLpNorm D 1 volume := by exact_mod_cast hP
    _ = _ * eLpNorm D 1 μ := by
      rw [eLpNorm_restrict_eq_of_support_subset hDm hds]
    _ ≤ _ * (eLpNorm D 2 μ * (volume Ω) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl hcmp
    _ = (planarDirichletConstant N Ω : ℝ≥0∞) * eLpNorm D 2 μ := by
      rw [planarDirichletConstant, ENNReal.coe_mul,
        ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_toNNReal hΩfin]
      ac_rfl

/-- Every bounded planar domain admits a finite Poincaré constant for
zero-trace Sobolev maps. -/
theorem exists_planar_dirichlet_poincare_constant (N : ℕ)
    {Ω : Set (Euclidean 2)} (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ {u : Euclidean 2 → Euclidean N} {G : Euclidean 2 → Euclidean 2 →L[ℝ] Euclidean N},
      HasW1pZeroGradient 2 Ω u G →
        eLpNorm u 2 (volume.restrict Ω) ≤ (C : ℝ≥0∞) * eLpNorm G 2 (volume.restrict Ω) := by
  refine ⟨planarDirichletConstant N Ω, ?_⟩
  intro u G hu
  apply eLpNorm_le_mul_of_approx hu.1.1.aestronglyMeasurable hu.1.2.1.aestronglyMeasurable
  intro δ hδ
  obtain ⟨ψ, hψ, huψ, hGψ⟩ := hu.2 δ hδ
  refine ⟨ψ, fderiv ℝ ψ, hψ.1.continuous.aestronglyMeasurable,
    (hψ.1.continuous_fderiv (by simp)).aestronglyMeasurable, huψ, hGψ, ?_⟩
  exact eLpNorm_smooth_le_planarDirichletConstant hΩ hψ

end FatSingularSets
