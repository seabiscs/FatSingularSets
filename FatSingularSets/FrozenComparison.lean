module

public import FatSingularSets.HessianRemainder
public import FatSingularSets.LinearComparisonError
public import FatSingularSets.NullStationarity

@[expose] public section

/-!
# Comparing a minimizer with the frozen elliptic system
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff

namespace FatSingularSets

private theorem affine_hasW12Gradient_ball {n N : ℕ} (T : Euclidean n →L[ℝ] Euclidean N)
    (x : Euclidean n) (r : ℝ) :
    HasW1pGradient 2 (ball x r) T (fun _ => T) := by
  let μ := volume.restrict (ball x r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hLp : MemLp T 2 μ := by
    refine MemLp.of_le_mul (c := ‖T‖ * (‖x‖ + r)) (memLp_const (μ := μ) (1 : ℝ))
      T.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) isOpen_ball.measurableSet] with z hz
    have hz' : ‖z‖ ≤ ‖x‖ + r := by
      have hd : ‖z - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
      have haalt := norm_add_le (z - x) x
      rw [sub_add_cancel] at haalt
      linarith
    calc
      ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      _ ≤ ‖T‖ * (‖x‖ + r) := mul_le_mul_of_nonneg_left hz' (norm_nonneg T)
      _ = (‖T‖ * (‖x‖ + r)) * ‖(1 : ℝ)‖ := by simp
  exact ⟨hLp, memLp_const _, by
    have hid : fderiv ℝ (⇑T) = fun _ => T := funext fun _ => T.fderiv
    rw [← hid]
    exact HasWeakFDerivOn.of_contDiffOn isOpen_ball T.contDiff.contDiffOn⟩

private theorem integral_constantFlux_smoothTest_eq_zero {n N : ℕ}
    {U : Set (Euclidean n)} {φ : Euclidean n → Euclidean N}
    (hφ : SmoothCompactlySupportedIn U φ) (Q : GradientMatrix N n →L[ℝ] ℝ) :
    (∫ x in U, Q (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  let B := Q.comp (gradientMatrixCLM n N)
  have hint : IntegrableOn (fderiv ℝ φ) U :=
    ((hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv (𝕜 := ℝ))).integrableOn
  change (∫ x in U, B (fderiv ℝ φ x)) = 0
  rw [B.integral_comp_comm hint, integral_fderiv_smoothTest_eq_zero hφ, map_zero]

set_option maxHeartbeats 1500000 in
/-- In a ball, freeze the Hessian at the chosen constant gradient and compare
the affine-subtracted minimizer to a homogeneous linear solution. -/
theorem IsLocalMinimizer.exists_frozenComparison {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G)
    {x : Euclidean n} {r : ℝ} (hball : closedBall x r ⊆ Ω)
    (T : Euclidean n →L[ℝ] Euclidean N) :
    let U := ball x r
    let m := gradientMatrix T
    let A := fderiv ℝ (fderiv ℝ F) m
    let D (y : Euclidean n) := G y - T
    let Q (y : Euclidean n) :=
      fderiv ℝ F (gradientMatrix (G y)) - fderiv ℝ F m - A (gradientMatrix (D y))
    ∃ (w : Euclidean n → Euclidean N) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      HasW1pZeroGradient 2 U w H ∧
      HasW1pGradient 2 U ((u - ⇑T) + w) (D + H) ∧ SolvesLinearSystem A U (D + H) ∧
      (∫ y in U, ‖gradientMatrix (H y)‖ ^ 2) ≤ ν⁻¹ ^ 2 * ∫ y in U, ‖Q y‖ ^ 2 := by
  dsimp only
  let U := ball x r
  let m := gradientMatrix T
  let A := fderiv ℝ (fderiv ℝ F) m
  let D (y : Euclidean n) := G y - T
  let Z (y : Euclidean n) := gradientMatrixCLM n N (G y)
  let W (y : Euclidean n) := gradientMatrixCLM n N (D y)
  let Q (y : Euclidean n) := fderiv ℝ F (Z y) - fderiv ℝ F m - A (W y)
  let μ := volume.restrict U
  have hUΩ : U ⊆ Ω := ball_subset_closedBall.trans hball
  obtain ⟨hu₀, hG₀⟩ := hmin.1.2 (closedBall x r) (isCompact_closedBall _ _) hball
  have hv : HasW1pGradient 2 U u G :=
    ⟨hu₀.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),
      hG₀.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl), hmin.1.1.mono hUΩ⟩
  have hshift : HasW1pGradient 2 U (u - ⇑T) D := by
    convert hv.add (affine_hasW12Gradient_ball (-T) x r) using 1
    · ext y
      simp only [Pi.sub_apply, Pi.add_apply, neg_apply, sub_eq_add_neg]
    · ext y v i
      rfl
  have hZ : MemLp Z 2 μ := hv.2.1.continuousLinearMap_comp (gradientMatrixCLM n N)
  have hW : MemLp W 2 μ := hshift.2.1.continuousLinearMap_comp (gradientMatrixCLM n N)
  have hzm (y : Euclidean n) : Z y - m = W y := (map_sub (gradientMatrixCLM n N) _ _).symm
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hQm : AEStronglyMeasurable Q μ :=
    (((hC2.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hZ.aestronglyMeasurable).sub
      aestronglyMeasurable_const).sub (A.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable)
  have hQ : MemLp Q 2 μ := MemLp.of_le_mul hW hQm (.of_forall fun y => by
    simpa only [Q, A, ← hzm] using hF.frozenHessian_remainder_le m (Z y))
  have hstat (φ : Euclidean n → Euclidean N) (hφ : SmoothCompactlySupportedIn U φ) :
      (∫ y in U, (A (gradientMatrix (D y)) + Q y) (gradientMatrix (fderiv ℝ φ y))) = 0 := by
    let V := fun y => gradientMatrixCLM n N (fderiv ℝ φ y)
    have hDφ : Integrable (fderiv ℝ φ) μ :=
      ((hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
        (hφ.2.1.fderiv (𝕜 := ℝ))).integrableOn
    have hV : Integrable V μ := (gradientMatrixCLM n N).integrable_comp hDφ
    have hφΩ : SmoothCompactlySupportedIn Ω φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUΩ⟩
    obtain ⟨hi, hzero⟩ := hmin.stationary_integrable hF hΩ hφΩ
    change (∫ y, (A (W y) + Q y) (V y) ∂μ) = 0
    have he (y : Euclidean n) : (A (W y) + Q y) (V y) =
        fderiv ℝ F (Z y) (V y) - fderiv ℝ F m (V y) := by
      have hQeq : A (W y) + Q y = fderiv ℝ F (Z y) - fderiv ℝ F m := by dsimp [Q]; abel
      rw [hQeq, sub_apply]
    simp_rw [he]
    have hint : Integrable (fun y => fderiv ℝ F (Z y) (V y)) μ := hi.integrableOn
    rw [integral_sub hint ((fderiv ℝ F m).integrable_comp hV)]
    have hstaton : (∫ y in U, fderiv ℝ F (Z y) (V y)) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · exact hzero
      · intro y hy
        have hvan : fderiv ℝ φ y = 0 :=
          fderiv_of_notMem_tsupport ℝ fun h => hy (hφ.2.2 h)
        simp only [V, hvan, map_zero]
    rw [hstaton]
    change 0 - (∫ y in U, fderiv ℝ F m (gradientMatrix (fderiv ℝ φ y))) = 0
    rw [integral_constantFlux_smoothTest_eq_zero hφ, sub_zero]
  exact exists_linearComparison_of_flux_error hn isOpen_ball isBounded_ball hF.1
    (hF.frozenHessian_coercive m) hshift hQ hstat

end FatSingularSets
