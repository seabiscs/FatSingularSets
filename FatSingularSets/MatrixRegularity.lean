module

public import FatSingularSets.CampanatoRepresentative
public import FatSingularSets.SingularDimension
public import FatSingularSets.DirichletMinimality

@[expose] public section

/-!
# Passing between the weak gradient and its Euclidean matrix
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

theorem ballExcess_sq_eq_average {X Y : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure X) (f : X → Y) (x : X) (r : ℝ) :
    ballExcess μ f x r ^ 2 =
      (μ.real (ball x r))⁻¹ * ∫ z in ball x r, ‖f z - ballAverage μ f x r‖ ^ 2 ∂μ := by
  rw [ballExcess, setAverage_eq, smul_eq_mul, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg (fun _ => sq_nonneg _))

theorem ballAverage_clm_comp {n : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (B : Y →L[ℝ] Z) {f : Euclidean n → Y} {x : Euclidean n} {r : ℝ}
    (hf : IntegrableOn f (ball x r)) :
    ballAverage volume (fun z => B (f z)) x r = B (ballAverage volume f x r) := by
  rw [ballAverage, setAverage_eq, ballAverage, setAverage_eq, map_smul,
    ← B.integral_comp_comm hf]

private theorem ballExcess_le_of_clm_comp {n : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (B : Y →L[ℝ] Z) {f : Euclidean n → Y} {x : Euclidean n} {r : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball x r))) :
    ballExcess volume (fun z => B (f z)) x r ≤ ‖B‖ * ballExcess volume f x r := by
  let μ := volume.restrict (ball x r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let m := ballAverage volume f x r
  have hm := ballAverage_clm_comp B (hf.integrable (by norm_num))
  have hD : MemLp (fun z => f z - m) 2 μ := hf.sub (memLp_const m)
  have hBD : MemLp (fun z => B (f z - m)) 2 μ := hD.continuousLinearMap_comp B
  have hI : (∫ z, ‖B (f z - m)‖ ^ 2 ∂μ) ≤ ‖B‖ ^ 2 * ∫ z, ‖f z - m‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hBD.integrable_norm_pow (by decide))
      ((hD.integrable_norm_pow (by decide)).const_mul _) (fun z => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (norm_nonneg _) (ballExcess_nonneg _ _ _ _))
  rw [mul_pow, ballExcess_sq_eq_average, ballExcess_sq_eq_average, hm]
  simp_rw [← map_sub]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr measureReal_nonneg)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A matrix-valued single-scale estimate gives regularity at any point
where the derivative's dyadic means converge and its dyadic excess vanishes. -/
theorem mem_regularSet_of_matrix_singleScale {n N : ℕ}
    {Ω U : Set (Euclidean n)} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : MemLp G 2 (volume.restrict U))
    (himprove : ∀ M > 0, ∃ R ε θ κ : ℝ, 0 < R ∧ 0 < ε ∧ 0 < θ ∧ θ < 1 ∧
      0 ≤ κ ∧ κ < 1 ∧ HasBallExcessImprovement volume
        (fun z => gradientMatrix (G z)) U R M ε θ κ)
    {x : Euclidean n} (hx : x ∈ U)
    (hmean : ∃ a, Tendsto (dyadicBallAverage volume G x) atTop (𝓝 a))
    (hsmall : Tendsto (dyadicBallExcess volume G x) atTop (𝓝 0)) :
    x ∈ regularSet Ω G := by
  let M := gradientMatrixCLM n N
  let f := fun z => M (G z)
  have hf : MemLp f 2 (volume.restrict U) := hG.continuousLinearMap_comp M
  have hevent : ∀ᶠ k in atTop, ball x (dyadicRadius k) ⊆ U ∧
      MemLp G 2 (volume.restrict (ball x (dyadicRadius k))) := by
    filter_upwards [eventually_dyadicBall_subset hU hx] with k hk
    exact ⟨hk, hG.mono_measure (Measure.restrict_mono hk le_rfl)⟩
  have hf_event : ∀ᶠ k in atTop, ball x (dyadicRadius k) ⊆ U ∧
      MemLp f 2 (volume.restrict (ball x (dyadicRadius k))) := by
    filter_upwards [hevent] with k hk
    exact ⟨hk.1, hk.2.continuousLinearMap_comp M⟩
  obtain ⟨a, ha⟩ := hmean
  have hfa : Tendsto (dyadicBallAverage volume f x) atTop (𝓝 (M a)) := by
    refine (M.continuous.tendsto a |>.comp ha).congr' ?_
    filter_upwards [hevent] with k hk
    change M (ballAverage volume G x (dyadicRadius k)) = ballAverage volume f x (dyadicRadius k)
    let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x (dyadicRadius k))) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact (ballAverage_clm_comp M (hk.2.integrable (by norm_num))).symm
  have hfe : Tendsto (dyadicBallExcess volume f x) atTop (𝓝 0) := by
    have hu := (hsmall.const_mul ‖M‖)
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact .of_forall fun _ => ballExcess_nonneg _ _ _ _
    · filter_upwards [hevent] with k hk
      exact ballExcess_le_of_clm_comp M hk.2
  obtain ⟨r, hr, hrU, g, hg, hag⟩ :=
    exists_continuousOn_ae_eq_of_dyadicBallExcess volume hf_event hfa hfe himprove
  obtain ⟨B, hB⟩ := M.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr gradientMatrix_injective)
  let A := B.toContinuousLinearMap
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hrU.trans hUΩ, A ∘ g,
    A.continuous.comp_continuousOn hg, ?_⟩
  filter_upwards [hag] with z hz
  change A (g z) = G z
  rw [hz]
  exact LinearMap.congr_fun hB (G z)

end FatSingularSets
