module

public import FatSingularSets.Variational
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

@[expose] public section

/-!
# Zero-trace Poincaré inequality

This supplies the uniqueness step after the energy gap in the proof of Theorem 1.1.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace FatSingularSets

/-- An estimate on paired norm approximations passes to their limits. -/
theorem eLpNorm_le_mul_of_approx {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X}
    {u : X → E} {G : X → F} (_hu : AEStronglyMeasurable u μ) (_hG : AEStronglyMeasurable G μ)
    (C : ℝ≥0)
    (happrox : ∀ δ : ℝ≥0∞, 0 < δ → ∃ (ψ : X → E) (Dψ : X → F),
      AEStronglyMeasurable ψ μ ∧ AEStronglyMeasurable Dψ μ ∧
      eLpNorm (ψ - u) 2 μ < δ ∧ eLpNorm (Dψ - G) 2 μ < δ ∧
      eLpNorm ψ 2 μ ≤ (C : ℝ≥0∞) * eLpNorm Dψ 2 μ) :
    eLpNorm u 2 μ ≤ (C : ℝ≥0∞) * eLpNorm G 2 μ := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let δ : ℝ≥0 := ε / (1 + C)
  have hc : 0 < 1 + C := by positivity
  have hδ : 0 < (δ : ℝ≥0∞) := by exact_mod_cast (div_pos hε hc)
  have hδsum : (C : ℝ≥0∞) * (δ : ℝ≥0∞) + (δ : ℝ≥0∞) = ε := by
    exact_mod_cast (show C * δ + δ = ε by
      calc
        _ = (1 + C) * δ := by ring
        _ = ε := mul_div_cancel₀ _ hc.ne')
  obtain ⟨ψ, Dψ, hψ, hDψ, huψ, hGψ, hB⟩ := happrox δ hδ
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hψu : eLpNorm u 2 μ ≤ eLpNorm ψ 2 μ + δ := by
    calc
      eLpNorm u 2 μ = eLpNorm (ψ - (ψ - u)) 2 μ := by rw [sub_sub_cancel]
      _ ≤ eLpNorm ψ 2 μ + eLpNorm (ψ - u) 2 μ := eLpNorm_sub_le htwo
      _ ≤ _ := add_le_add le_rfl huψ.le
  have hdψG : eLpNorm Dψ 2 μ ≤ eLpNorm G 2 μ + δ := by
    calc
      eLpNorm Dψ 2 μ = eLpNorm (G + (Dψ - G)) 2 μ := by rw [add_sub_cancel]
      _ ≤ eLpNorm G 2 μ + eLpNorm (Dψ - G) 2 μ := eLpNorm_add_le htwo
      _ ≤ _ := add_le_add le_rfl hGψ.le
  calc
    _ ≤ eLpNorm ψ 2 μ + δ := hψu
    _ ≤ (C : ℝ≥0∞) * (eLpNorm G 2 μ + δ) + δ := by
      have hm : (C : ℝ≥0∞) * eLpNorm Dψ 2 μ ≤ (C : ℝ≥0∞) * (eLpNorm G 2 μ + δ) := by
        gcongr
      exact add_le_add (hB.trans hm) le_rfl
    _ = _ := by rw [mul_add, add_assoc, hδsum]

/-- Bounded-domain Poincaré inequality in the zero-trace Dirichlet class. -/
theorem HasW1pZeroGradient.eLpNorm_le {n N : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : Bornology.IsBounded Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pZeroGradient 2 Ω u G) :
    eLpNorm u 2 (volume.restrict Ω) ≤
      eLpNormLESNormFDerivOfLeConst (Euclidean N) volume Ω 2 2 *
        eLpNorm G 2 (volume.restrict Ω) := by
  let C := eLpNormLESNormFDerivOfLeConst (Euclidean N) volume Ω 2 2
  let μ := (volume : Measure (Euclidean n)).restrict Ω
  apply eLpNorm_le_mul_of_approx hu.1.1.aestronglyMeasurable hu.1.2.1.aestronglyMeasurable
  intro δ hδ
  obtain ⟨ψ, hψ, huψ, hGψ⟩ := hu.2 δ hδ
  have hψ₀ : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨ψ, fderiv ℝ ψ, hψ.1.continuous.aestronglyMeasurable,
    (hψ.1.continuous_fderiv hψ₀).aestronglyMeasurable, huψ, hGψ, ?_⟩
  have hs : Function.support ψ ⊆ Ω := (subset_tsupport ψ).trans hψ.2.2
  have hds : Function.support (fderiv ℝ ψ) ⊆ Ω :=
    (support_fderiv_subset ℝ).trans hψ.2.2
  have hdim : (2 : ℝ≥0) < Module.finrank ℝ (Euclidean n) := by
    have h : 2 < n := by omega
    simpa using h
  have hψ_norm : eLpNorm ψ 2 μ = eLpNorm ψ 2 volume :=
    eLpNorm_restrict_eq_of_support_subset hψ.1.continuous.aestronglyMeasurable hs
  have hdψ_norm : eLpNorm (fderiv ℝ ψ) 2 μ = eLpNorm (fderiv ℝ ψ) 2 volume :=
    eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ ψ)
      (hψ.1.continuous_fderiv (by simp)).aestronglyMeasurable hds
  change eLpNorm ψ 2 μ ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ ψ) 2 μ
  rw [hψ_norm, hdψ_norm]
  exact eLpNorm_le_eLpNorm_fderiv volume (contDiff_infty.mp hψ.1 1) hs
    (by norm_num) hdim hΩ

/-- A zero-trace variation with zero weak gradient vanishes almost everywhere. -/
theorem HasW1pZeroGradient.ae_eq_zero_of_gradient {n N : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : Bornology.IsBounded Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pZeroGradient 2 Ω u G) (hG : G =ᵐ[volume.restrict Ω] 0) :
    u =ᵐ[volume.restrict Ω] 0 := by
  have h := HasW1pZeroGradient.eLpNorm_le (n := n) (N := N) (u := u) (G := G) hn hΩ hu
  have hG' : eLpNorm G 2 (volume.restrict Ω) = 0 :=
    eLpNorm_eq_zero_of_ae_zero (f := G) hG
  rw [hG', mul_zero] at h
  exact (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp (le_zero_iff.mp h)

end FatSingularSets
