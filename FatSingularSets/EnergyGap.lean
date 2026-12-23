module

public import FatSingularSets.StrongConvexity
public import FatSingularSets.Variational
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# Energy gap at a stationary gradient

The quadratic growth bound for the normalized integrand and the integrated
lower bound used to prove minimality in Theorem 1.1.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal

namespace FatSingularSets

/-- The matrix of a continuous linear map, regarded as a continuous linear
map between the space of derivatives and the space of matrices. -/
noncomputable def gradientMatrixCLM (n N : ℕ) :
    (Euclidean n →L[ℝ] Euclidean N) →L[ℝ] GradientMatrix N n :=
  ({
    toFun := gradientMatrix
    map_add' := by
      intro A B
      ext ij
      rfl
    map_smul' := by
      intro r A
      ext ij
      rfl } : (Euclidean n →L[ℝ] Euclidean N) →ₗ[ℝ] GradientMatrix N n).toContinuousLinearMap

@[simp]
theorem gradientMatrixCLM_apply {n N : ℕ} (A : Euclidean n →L[ℝ] Euclidean N) :
    gradientMatrixCLM n N A = gradientMatrix A := rfl

private theorem integrand_le_quadratic_tangent_upper {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (x y : GradientMatrix N n) :
    F y ≤ F x + fderiv ℝ F x (y - x) + L * ‖y - x‖ ^ 2 / 2 := by
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hhi := quadratic_tangent_le_of_hessian_lower_bound (F := -F) hC2.neg (ν := -L)
    (fun z ξ => by
      change -L * ‖ξ‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (-F) z (fun _ => ξ)
      rw [iteratedFDeriv_neg_apply, neg_apply, neg_mul, neg_le_neg_iff]
      exact (hF.2.2.2 z ξ).2) x y
  simp only [Pi.neg_apply, fderiv_neg, neg_apply] at hhi
  linarith only [hhi]

/-- The quadratic bounds in (growthF) for an integrand normalized at zero. -/
theorem normalized_integrand_quadratic_bounds {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0) (z : GradientMatrix N n) :
    ν * ‖z‖ ^ 2 / 2 ≤ F z ∧ F z ≤ L * ‖z‖ ^ 2 / 2 := by
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hlo := quadratic_tangent_le_of_hessian_lower_bound hC2
    (fun z ξ => (hF.2.2.2 z ξ).1) 0 z
  have hhi := integrand_le_quadratic_tangent_upper hF 0 z
  exact ⟨by simpa only [hzero, hder_zero, zero_apply, zero_add, sub_zero] using hlo,
    by simpa only [hzero, hder_zero, zero_apply, zero_add, sub_zero] using hhi⟩

/-- The derivative norm estimate in (growthF). Optimizing the quadratic
upper bound in any direction controls the directional derivative. -/
theorem normalized_integrand_derivative_norm_le {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0) (z : GradientMatrix N n) :
    ‖fderiv ℝ F z‖ ≤ L * ‖z‖ := by
  have hνpos : 0 < ν := hF.1
  have hLpos : 0 < L := hνpos.trans_le hF.2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  by_cases hξ : ξ = 0
  · simp [hξ]
  let a := fderiv ℝ F z ξ
  let B := L * ‖ξ‖ ^ 2
  have hξnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hB : 0 < B := by dsimp [B]; positivity
  let t := -a / B
  have hshift := integrand_le_quadratic_tangent_upper hF z (z + t • ξ)
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    at hshift
  have hpoly : t * a + B * t ^ 2 / 2 = -a ^ 2 / (2 * B) := by
    dsimp only [t]
    field_simp [hB.ne']
    ring
  have hvalue : F (z + t • ξ) ≤ F z - a ^ 2 / (2 * B) := by
    calc
      _ ≤ _ := hshift
      _ = F z + (t * a + B * t ^ 2 / 2) := by dsimp only [a, B]; ring
      _ = _ := by rw [hpoly, sub_eq_add_neg, neg_div]
  have hnonneg : 0 ≤ F (z + t • ξ) :=
    (by positivity : 0 ≤ ν * ‖z + t • ξ‖ ^ 2 / 2).trans
      (normalized_integrand_quadratic_bounds hF hzero hder_zero _).1
  have hcost : a ^ 2 / (2 * B) ≤ F z := by linarith only [hnonneg, hvalue]
  have hsq : a ^ 2 ≤ (L * ‖z‖ * ‖ξ‖) ^ 2 := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * B)).mp
      (hcost.trans (normalized_integrand_quadratic_bounds hF hzero hder_zero z).2)
    calc
      _ ≤ (L * ‖z‖ ^ 2 / 2) * (2 * B) := h
      _ = _ := by dsimp only [B]; ring
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- The derivative of the normalized integrand preserves `Lᵖ` membership. -/
theorem normalized_integrand_fderiv_memLp {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {Z : X → GradientMatrix N n} (hZ : MemLp Z p μ) :
    MemLp (fun x => fderiv ℝ F (Z x)) p μ := by
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  exact hZ.of_le_mul
    ((hC2.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Eventually.of_forall fun x => normalized_integrand_derivative_norm_le hF hzero hder_zero (Z x))

theorem integrable_integrand_of_memLp {n N : ℕ}
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0)
    {μ : Measure (Euclidean n)} {Z : Euclidean n → GradientMatrix N n}
    (hZ : MemLp Z 2 μ) : Integrable (fun x => F (Z x)) μ := by
  have hZ₂ : Integrable (fun x => ‖Z x‖ ^ 2) μ :=
    MemLp.integrable_norm_pow (p := 2) hZ (by decide)
  have hνpos : 0 < ν := hF.1
  apply (hZ₂.const_mul (L / 2)).mono_nonneg
  · exact hF.2.2.1.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable
  · exact Eventually.of_forall fun x => (by positivity : 0 ≤ ν * ‖Z x‖ ^ 2 / 2).trans
      (normalized_integrand_quadratic_bounds hF hzero hder_zero (Z x)).1
  · exact Eventually.of_forall fun x => by
      have h := (normalized_integrand_quadratic_bounds hF hzero hder_zero (Z x)).2
      linarith only [h]

/-- Integrating (growthF) along an `L²` gradient variation for which the
first variation vanishes gives the quadratic energy gap. -/
theorem energy_gap_of_stationary_variation {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0) {Ω : Set (Euclidean n)}
    {G H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : MemLp G 2 (volume.restrict Ω)) (hH : MemLp H 2 (volume.restrict Ω))
    (hstat : (∫ x in Ω, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (H x))) = 0) :
    (ν / 2) * (∫ x in Ω, ‖gradientMatrix (H x)‖ ^ 2) ≤
      energy F Ω (G + H) - energy F Ω G := by
  have hνpos : 0 < ν := hF.1
  let μ := volume.restrict Ω
  let Z (x : Euclidean n) := gradientMatrix (G x)
  let W (x : Euclidean n) := gradientMatrix (H x)
  let pairing (x : Euclidean n) := fderiv ℝ F (Z x) (W x)
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hZ : MemLp Z 2 μ := hG.continuousLinearMap_comp (gradientMatrixCLM n N)
  have hW : MemLp W 2 μ := hH.continuousLinearMap_comp (gradientMatrixCLM n N)
  have hZ_int := integrable_integrand_of_memLp hF hzero hder_zero hZ
  have hplus_int := integrable_integrand_of_memLp hF hzero hder_zero (hZ.add hW)
  have hminus_int := integrable_integrand_of_memLp hF hzero hder_zero (hZ.sub hW)
  have hW₂ : Integrable (fun x => ‖W x‖ ^ 2) μ :=
    MemLp.integrable_norm_pow (p := 2) hW (by decide)
  have hF_nonneg z : 0 ≤ F z :=
    (by positivity : 0 ≤ ν * ‖z‖ ^ 2 / 2).trans
      (normalized_integrand_quadratic_bounds hF hzero hder_zero z).1
  have hpoint x : F (Z x) + pairing x + (ν / 2) * ‖W x‖ ^ 2 ≤ F (Z x + W x) := by
    have h := quadratic_tangent_le_of_hessian_lower_bound hC2
      (fun z ξ => (hF.2.2.2 z ξ).1) (Z x) (Z x + W x)
    rw [add_sub_cancel_left] at h
    change F (Z x) + fderiv ℝ F (Z x) (W x) + (ν / 2) * ‖W x‖ ^ 2 ≤ _
    linarith only [h]
  have hpair : Integrable pairing μ := by
    refine (hplus_int.add hminus_int).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
        ((hC2.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
        hW.aestronglyMeasurable
    · have hminus := quadratic_tangent_le_of_hessian_lower_bound hC2
        (fun z ξ => (hF.2.2.2 z ξ).1) (Z x) (Z x - W x)
      rw [sub_sub_cancel_left, map_neg, norm_neg] at hminus
      rw [Real.norm_eq_abs]
      refine abs_le.2 ⟨?_, ?_⟩
      · change -(F (Z x + W x) + F (Z x - W x)) ≤ fderiv ℝ F (Z x) (W x)
        linarith only [hminus, hF_nonneg (Z x), hF_nonneg (Z x + W x),
          (by positivity : 0 ≤ ν * ‖W x‖ ^ 2 / 2)]
      · change fderiv ℝ F (Z x) (W x) ≤ F (Z x + W x) + F (Z x - W x)
        have h := hpoint x
        dsimp only [pairing] at h
        linarith only [h, hF_nonneg (Z x), hF_nonneg (Z x - W x),
          (by positivity : 0 ≤ (ν / 2) * ‖W x‖ ^ 2)]
  have hle := integral_mono ((hZ_int.add hpair).add (hW₂.const_mul (ν / 2))) hplus_int hpoint
  change (∫ x, (F (Z x) + pairing x) + (ν / 2) * ‖W x‖ ^ 2 ∂μ) ≤
    (∫ x, F (Z x + W x) ∂μ) at hle
  have hsum_int : (∫ x, F (Z x) + pairing x + (ν / 2) * ‖W x‖ ^ 2 ∂μ) =
      (∫ x, F (Z x) ∂μ) + (∫ x, pairing x ∂μ) +
        (ν / 2) * (∫ x, ‖W x‖ ^ 2 ∂μ) := by
    calc
      _ = (∫ x, F (Z x) + pairing x ∂μ) + (∫ x, (ν / 2) * ‖W x‖ ^ 2 ∂μ) :=
        integral_add (hZ_int.add hpair) (hW₂.const_mul (ν / 2))
      _ = _ := by rw [integral_add hZ_int hpair, integral_const_mul]
  rw [hsum_int] at hle
  change (∫ x, pairing x ∂μ) = 0 at hstat
  rw [hstat, add_zero] at hle
  have hsum (x : Euclidean n) : gradientMatrix ((G + H) x) = Z x + W x := by
    change gradientMatrixCLM n N (G x + H x) = _
    rw [map_add]
    rfl
  change _ ≤ (∫ x, F (gradientMatrix ((G + H) x)) ∂μ) - (∫ x, F (Z x) ∂μ)
  simp_rw [hsum]
  linarith only [hle]

end FatSingularSets
