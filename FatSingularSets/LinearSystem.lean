module

public import FatSingularSets.DifferenceQuotient

@[expose] public section

/-!
# Constant-coefficient elliptic systems

The coefficients act as a bounded bilinear form on the matrix of first
derivatives. The weak equation is tested with compactly supported smooth
vector fields.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

/-- Weak form of a homogeneous constant-coefficient linear system. -/
def SolvesLinearSystem {n N : ℕ}
    (A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ)
    (U : Set (Euclidean n)) (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Prop :=
  ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn U φ →
    (∫ x in U, A (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) = 0

section WeakEquation

variable {n N : ℕ} {U V : Set (Euclidean n)}
  {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
  {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}

theorem SolvesLinearSystem.integral_eq_zero (h : SolvesLinearSystem A U G)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn U φ) :
    (∫ x, A (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
  · exact h φ hφ
  · intro x hx
    have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hφ.2.2 (tsupport_fderiv_subset ℝ (f := φ) hx')))
    change A (gradientMatrix (G x)) (gradientMatrixCLM n N (fderiv ℝ φ x)) = 0
    rw [hz, map_zero, map_zero]

theorem SolvesLinearSystem.mono (h : SolvesLinearSystem A U G) (hVU : V ⊆ U) :
    SolvesLinearSystem A V G := by
  intro φ hφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact h.integral_eq_zero ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  · intro x hx
    have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hφ.2.2 (tsupport_fderiv_subset ℝ (f := φ) hx')))
    change A (gradientMatrix (G x)) (gradientMatrixCLM n N (fderiv ℝ φ x)) = 0
    rw [hz, map_zero, map_zero]

theorem SolvesLinearSystem.test_zeroTrace (h : SolvesLinearSystem A U G)
    (hG : MemLp G 2 (volume.restrict U))
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pZeroGradient 2 U φ H) :
    (∫ x in U, A (gradientMatrix (G x)) (gradientMatrix (H x))) = 0 :=
  stationary_on_W12Zero_of_smooth ((hG.continuousLinearMap_comp
    (gradientMatrixCLM n N)).continuousLinearMap_comp A) h hφ

private theorem linear_system_young {ν L : ℝ} (hν : 0 < ν)
    (hL : ‖A‖ ≤ L)
    (hco : ∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z)
    (Z W : GradientMatrix N n) (η : ℝ) :
    (ν / 2) * ‖η • Z‖ ^ 2 ≤
      A Z (η ^ 2 • Z + (2 * η) • W) + (2 * L ^ 2 / ν) * ‖W‖ ^ 2 := by
  have hc := mul_le_mul_of_nonneg_left (hco Z) (sq_nonneg η)
  have hB : ‖A Z W‖ ≤ L * ‖Z‖ * ‖W‖ :=
    ((A Z).le_opNorm W).trans
      (mul_le_mul_of_nonneg_right ((A.le_opNorm Z).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg Z))) (norm_nonneg W))
  let a := ‖η • Z‖
  let b := ‖W‖
  have ha : a = |η| * ‖Z‖ := by dsimp only [a]; rw [norm_smul, Real.norm_eq_abs]
  have hconv : ν * a ^ 2 ≤ η ^ 2 * A Z Z := by
    rw [ha, mul_pow, sq_abs]
    nlinarith only [hc]
  have hcross : -((2 * η) * A Z W) ≤ 2 * L * a * b := calc
    _ ≤ |(2 * η) * A Z W| := neg_le_abs _
    _ = 2 * |η| * ‖A Z W‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
    _ ≤ 2 * |η| * (L * ‖Z‖ * ‖W‖) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by rw [ha]; dsimp only [b]; ring
  have hY : 2 * L * a * b ≤ (ν / 2) * a ^ 2 + (2 * L ^ 2 / ν) * b ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * ν by positivity)).mp
    field_simp [hν.ne']
    nlinarith only [sq_nonneg (ν * a - 2 * L * b)]
  change (ν / 2) * a ^ 2 ≤ _
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [hconv, hcross, hY]

/-- Energy estimate for the actual weak system with a smooth compact cutoff. -/
theorem SolvesLinearSystem.caccioppoli {ν L : ℝ} (hν : 0 < ν) (hL : ‖A‖ ≤ L)
    (hco : ∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z)
    (h : SolvesLinearSystem A U G) (hu : HasW1pGradient 2 U u G) (hU : IsOpen U)
    {η : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ η x‖ ≤ B) :
    (ν / 2) * (∫ x in U, ‖η x • gradientMatrix (G x)‖ ^ 2) ≤
      (2 * L ^ 2 / ν) * (‖gradientMatrixCLM n N‖ * B) ^ 2 *
        (∫ x in U, ‖u x‖ ^ 2) := by
  let μ : Measure (Euclidean n) := volume.restrict U
  let M := gradientMatrixCLM n N
  let Z (x : Euclidean n) := M (G x)
  let W (x : Euclidean n) := M ((fderiv ℝ η x).smulRight (u x))
  let H := cutoffDifferenceGradient η u G
  let d := 2 * L ^ 2 / ν
  let E := Euclidean n
  let Y := Euclidean N
  let S : (E →L[ℝ] ℝ) →L[ℝ] Y →L[ℝ] (E →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ E Y
  have hZ : MemLp Z 2 μ := hu.2.1.continuousLinearMap_comp M
  obtain ⟨C, hC⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  have hηZ : MemLp (fun x => η x • Z x) 2 μ := hZ.of_le_mul
    (hη.1.continuous.aestronglyMeasurable.smul hZ.aestronglyMeasurable)
    (.of_forall fun x => by rw [norm_smul]; gcongr; exact hC x)
  have hDη := hη.1.continuous_fderiv (by simp)
  have hWbound (x : Euclidean n) : ‖W x‖ ≤ (‖M‖ * B) * ‖u x‖ := by
    calc
      _ ≤ ‖M‖ * ‖(fderiv ℝ η x).smulRight (u x)‖ := M.le_opNorm _
      _ = ‖M‖ * (‖fderiv ℝ η x‖ * ‖u x‖) := by rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact hB x
  have hW : MemLp W 2 μ := hu.1.of_le_mul
    (M.continuous.comp_aestronglyMeasurable
      (S.aestronglyMeasurable_comp₂ hDη.aestronglyMeasurable hu.1.aestronglyMeasurable))
    (.of_forall hWbound)
  have hM (x : Euclidean n) : M (H x) = η x ^ 2 • Z x + (2 * η x) • W x := by
    change M (η x ^ 2 • G x + (2 * η x) • (fderiv ℝ η x).smulRight (u x)) = _
    rw [map_add, map_smul, map_smul]
  have htest := hu.cutoffDifference_zero hU hη
  have hstat := h.test_zeroTrace hu.2.1 htest
  have hQ : MemLp (fun x => A (Z x)) 2 μ := hZ.continuousLinearMap_comp A
  have hH : MemLp (fun x => M (H x)) 2 μ := htest.1.2.1.continuousLinearMap_comp M
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
      (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
  let P : (GradientMatrix N n →L[ℝ] ℝ) →L[ℝ] GradientMatrix N n →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ).flip
  have hI : Integrable (fun x => A (Z x) (M (H x))) μ :=
    memLp_one_iff_integrable.mp (P.memLp_of_bilin 1 hQ hH)
  have hη₂ := MemLp.integrable_norm_pow (p := 2) hηZ (by decide)
  have hW₂ := MemLp.integrable_norm_pow (p := 2) hW (by decide)
  have h1 := integral_mono (hη₂.const_mul (ν / 2)) (hI.add (hW₂.const_mul d))
    (fun x => by simpa only [Pi.add_apply, hM, d] using linear_system_young hν hL hco (Z x) (W x) (η x))
  change (∫ x, (ν / 2) * ‖η x • Z x‖ ^ 2 ∂μ) ≤
      ∫ x, A (Z x) (M (H x)) + d * ‖W x‖ ^ 2 ∂μ at h1
  rw [integral_const_mul, integral_add hI (hW₂.const_mul d), integral_const_mul] at h1
  have hstat' : (∫ x, A (Z x) (M (H x)) ∂μ) = 0 := hstat
  rw [hstat', zero_add] at h1
  refine h1.trans ?_
  have h2 : (∫ x, ‖W x‖ ^ 2 ∂μ) ≤ (‖M‖ * B) ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hW₂ ((MemLp.integrable_norm_pow (p := 2) hu.1 (by decide)).const_mul _)
      (fun x => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hWbound x) _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by dsimp only [d]; positivity)

end WeakEquation

end FatSingularSets
