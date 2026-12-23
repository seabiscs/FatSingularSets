module

public import FatSingularSets.NullLagrangian
public import FatSingularSets.StationarityDensity
public import FatSingularSets.DirichletMinimality

@[expose] public section

/-!
# Stationarity from agreement with the null Lagrangian

The smooth-test part of the proof of (EL3).
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace FatSingularSets

/-- On an open set containing the support of a smooth compactly supported map,
the integral of its derivative vanishes. -/
theorem integral_fderiv_smoothTest_eq_zero {n N : ℕ} {Ω : Set (Euclidean n)}
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ) :
    (∫ x in Ω, fderiv ℝ φ x) = 0 := by
  let ψ := fderiv ℝ φ
  have hc : Continuous ψ := hφ.1.continuous_fderiv (by simp)
  have hcpt : HasCompactSupport ψ := hφ.2.1.fderiv ℝ
  have hint : Integrable ψ := hc.integrable_of_hasCompactSupport hcpt
  change (∫ x in Ω, ψ x) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
    (fun x hx => fderiv_of_notMem_tsupport ℝ fun h => hx (hφ.2.2 h))]
  apply ContinuousLinearMap.ext
  intro v
  let L := ContinuousLinearMap.apply ℝ (Euclidean N) v
  change L (∫ x, ψ x) = 0
  rw [← L.integral_comp_comm hint]
  change (∫ x, fderiv ℝ φ x v) = 0
  have hv : (∫ x, (1 : ℝ) • fderiv ℝ φ x v) =
      -(∫ x, (fderiv ℝ (fun _ : Euclidean n => (1 : ℝ)) x v) • φ x) := by
    apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    · simp
    · simp only [one_smul]
      change Integrable (fun x => L (ψ x))
      exact L.integrable_comp hint
    · simpa only [one_smul] using hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
    · exact fun _ _ => differentiableAt_const _
    · exact fun y _ => hφ.1.differentiable (by simp) y
  simpa only [one_smul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul, integral_zero, neg_zero] using hv

/-- Matching the first derivative of a linear combination of minors along
the weak gradient, up to a constant linear functional, gives stationarity
for every smooth compactly supported variation. -/
theorem smooth_stationarity_of_minor_contact {n N : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Fin N) (i j : ι → Fin n) (c : ι → ℝ)
    {Ω : Set (Euclidean n)} {F : GradientMatrix N n → ℝ}
    {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasWeakFDerivOn Ω u G) (A : GradientMatrix N n →L[ℝ] ℝ)
    (hcontact : ∀ᵐ x ∂volume.restrict Ω,
      fderiv ℝ F (gradientMatrix (G x)) =
        fderiv ℝ (fun Z => ∑ t, c t * twoByTwoMinor (a t) (b t) (i t) (j t) Z)
          (gradientMatrix (G x)) - A)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ) :
    (∫ x in Ω, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  let Q : GradientMatrix N n → ℝ := fun Z => ∑ t, c t * twoByTwoMinor (a t) (b t) (i t) (j t) Z
  let φm := fun x => gradientMatrix (fderiv ℝ φ x)
  let f := fun x => fderiv ℝ Q (gradientMatrix (G x)) (φm x)
  let B := A.comp (gradientMatrixCLM n N)
  obtain ⟨hf, hf₀⟩ := integral_fderiv_minor_sum_eq_zero a b i j c hu hφ
  change IntegrableOn f Ω at hf
  change (∫ x in Ω, f x) = 0 at hf₀
  have hφint : IntegrableOn (fderiv ℝ φ) Ω :=
    ((hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv ℝ)).integrableOn
  calc
    _ = ∫ x in Ω, f x - B (fderiv ℝ φ x) := by
      apply integral_congr_ae
      filter_upwards [hcontact] with x hx
      rw [hx, sub_apply]
      rfl
    _ = (∫ x in Ω, f x) - B (∫ x in Ω, fderiv ℝ φ x) := by
      rw [integral_sub hf (B.integrable_comp hφint), B.integral_comp_comm hφint]
    _ = 0 := by rw [hf₀, integral_fderiv_smoothTest_eq_zero hφ, map_zero, sub_zero]

/-- The contact relation, together with the Sobolev regularity and ellipticity
of the constructed data, implies the unique Dirichlet minimality assertion. -/
theorem unique_dirichlet_minimizer_of_minor_contact {n N : ℕ} (hn : 3 ≤ n)
    {ι : Type*} [Fintype ι] (a b : ι → Fin N) (i j : ι → Fin n) (c : ι → ℝ)
    {Ω : Set (Euclidean n)} (hΩ : Bornology.IsBounded Ω) {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 Ω u G) (A : GradientMatrix N n →L[ℝ] ℝ)
    (hcontact : ∀ᵐ x ∂volume.restrict Ω,
      fderiv ℝ F (gradientMatrix (G x)) =
        fderiv ℝ (fun Z => ∑ t, c t * twoByTwoMinor (a t) (b t) (i t) (j t) Z)
          (gradientMatrix (G x)) - A) :
    IsUniqueDirichletMinimizer F Ω u G := by
  apply isUniqueDirichletMinimizer_of_stationary hn hΩ hF hzero hder_zero hu
  intro φ H hφ
  exact integrand_stationary_on_W12Zero_of_smooth hF hzero hder_zero hu.2.1
    (fun _ hψ => smooth_stationarity_of_minor_contact a b i j c hu.2.2 A hcontact hψ) hφ

end FatSingularSets
