module

public import FatSingularSets.DirichletPoincare
public import FatSingularSets.EnergyGap

@[expose] public section

/-!
# From stationarity to the unique Dirichlet minimizer

The last step of the minimality argument in Theorem 1.1.
-/

open Filter MeasureTheory Set

namespace FatSingularSets

/-- The matrix in standard coordinates determines the linear derivative. -/
theorem gradientMatrix_injective {n N : ℕ} :
    Function.Injective (@gradientMatrix n N) := by
  intro A B h
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro j
  change A (EuclideanSpace.basisFun (Fin n) ℝ j) =
    B (EuclideanSpace.basisFun (Fin n) ℝ j)
  rw [EuclideanSpace.basisFun_apply]
  apply PiLp.ext
  intro i
  exact congrArg (fun Z : GradientMatrix N n => Z (i, j)) h

/-- A stationary map in a bounded domain is the unique Dirichlet minimizer
for a normalized uniformly convex smooth integrand. -/
theorem isUniqueDirichletMinimizer_of_stationary {n N : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : Bornology.IsBounded Ω) {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 Ω u G)
    (hstat : ∀ φ H, HasW1pZeroGradient 2 Ω φ H →
      (∫ x in Ω, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (H x))) = 0) :
    IsUniqueDirichletMinimizer F Ω u G := by
  refine ⟨hu, ?_⟩
  intro φ H hφ
  have hgap := energy_gap_of_stationary_variation hF hzero hder_zero
    hu.2.1 hφ.1.2.1 (hstat φ H hφ)
  let W := fun x => ‖gradientMatrix (H x)‖ ^ 2
  have hWnonneg : 0 ≤ W := fun x => sq_nonneg _
  have hν : 0 < ν / 2 := by linarith only [hF.1]
  have hI : 0 ≤ ∫ x in Ω, W x := integral_nonneg hWnonneg
  change (ν / 2) * (∫ x in Ω, W x) ≤ energy F Ω (G + H) - energy F Ω G at hgap
  refine ⟨sub_nonneg.mp ((mul_nonneg hν.le hI).trans hgap), ?_⟩
  intro heq
  rw [heq, sub_self] at hgap
  have hIz : (∫ x in Ω, W x) = 0 :=
    (nonpos_of_mul_nonpos_right hgap hν).antisymm hI
  have hWlp : MemLp (fun x => gradientMatrix (H x)) 2 (volume.restrict Ω) :=
    hφ.1.2.1.continuousLinearMap_comp (gradientMatrixCLM n N)
  have hWz : W =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg hWnonneg (hWlp.integrable_norm_pow (by decide))).mp hIz
  apply hφ.ae_eq_zero_of_gradient hn hΩ
  filter_upwards [hWz] with x hx
  have hz : gradientMatrix (H x) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  apply gradientMatrix_injective
  change gradientMatrix (H x) = gradientMatrix 0
  rw [hz]
  ext ij
  rfl

end FatSingularSets
