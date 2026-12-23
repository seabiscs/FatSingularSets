module

public import FatSingularSets.LinearSystemEnergy
public import FatSingularSets.MatrixRegularity

@[expose] public section

/-!
# Higher-power bounds in Euclidean matrix coordinates
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A higher-power bound relative to the operator-valued mean transfers
to the Frobenius norm of the matrix gradient and its mean. -/
theorem exists_matrixPowerGain_of_operatorPowerGain {n N : ℕ} {s C : ℝ}
    (hs : 0 ≤ s) (hC : 0 ≤ C) :
    ∃ C' ≥ (0 : ℝ), ∀ {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
      {x : Euclidean n} {r η : ℝ}, 0 < r → η ≤ 1 →
      MemLp G 2 (volume.restrict (ball x r)) →
      (let T := ballAverage volume G x r
       let V := (volume : Measure (Euclidean n)).real (ball x r)
       IntegrableOn (fun y => ‖G y - T‖ ^ s) (ball x (η * r)) ∧
       (∫ y in ball x (η * r), ‖G y - T‖ ^ s) ≤
         C * V * ((V⁻¹ * ∫ z in ball x r, ‖G z - T‖ ^ 2) ^ (1 / 2 : ℝ)) ^ s) →
      (let f := fun y => gradientMatrix (G y)
       let m := ballAverage volume f x r
       let V := (volume : Measure (Euclidean n)).real (ball x r)
       IntegrableOn (fun y => ‖f y - m‖ ^ s) (ball x (η * r)) ∧
       (∫ y in ball x (η * r), ‖f y - m‖ ^ s) ≤ C' * V * ballExcess volume f x r ^ s) := by
  let M := gradientMatrixCLM n N
  obtain ⟨K, hK, hKm⟩ := exists_norm_le_norm_gradientMatrix n N
  refine ⟨‖M‖ ^ s * C * K ^ s, by positivity, ?_⟩
  intro G x r η hr hη hG h
  let U := ball x r
  let W := ball x (η * r)
  let f (z : Euclidean n) := M (G z)
  let T := ballAverage volume G x r
  let m := ballAverage volume f x r
  let V := (volume : Measure (Euclidean n)).real U
  let E := ballExcess volume f x r
  have hV : 0 ≤ V := measureReal_nonneg
  have hE : 0 ≤ E := ballExcess_nonneg _ _ _ _
  have hWU : W ⊆ U := ball_subset_ball (mul_le_of_le_one_left hr.le hη)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm : m = M T := ballAverage_clm_comp M (hG.integrable (by norm_num))
  have hD (z : Euclidean n) : f z - m = M (G z - T) := by
    rw [hm, map_sub]
  have hGd : MemLp (fun z => G z - T) 2 (volume.restrict U) := hG.sub (memLp_const T)
  have hfd : MemLp (fun z => f z - m) 2 (volume.restrict U) :=
    (hG.continuousLinearMap_comp M).sub (memLp_const m)
  have hKsq : (∫ z in U, ‖G z - T‖ ^ 2) ≤ K ^ 2 * ∫ z in U, ‖f z - m‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (hGd.integrable_norm_pow (p := 2) (by decide))
      ((hfd.integrable_norm_pow (p := 2) (by decide)).const_mul _) (fun z => by
        rw [← mul_pow, hD]
        exact pow_le_pow_left₀ (norm_nonneg _) (hKm _) _)
  have hroot :
      (V⁻¹ * ∫ z in U, ‖G z - T‖ ^ 2) ^ (1 / 2 : ℝ) ≤ K * E := by
    rw [← Real.sqrt_eq_rpow]
    have hvol := mul_le_mul_of_nonneg_left hKsq (inv_nonneg.mpr hV)
    have hsq : V⁻¹ * (K ^ 2 * ∫ z in U, ‖f z - m‖ ^ 2) = (K * E) ^ 2 := by
      rw [mul_pow, mul_left_comm]
      congr 1
      exact (ballExcess_sq_eq_average volume f x r).symm
    rw [hsq] at hvol
    exact (Real.sqrt_le_sqrt hvol).trans_eq (Real.sqrt_sq (mul_nonneg hK.le hE))
  have hnorm (z : Euclidean n) : ‖f z - m‖ ^ s ≤ ‖M‖ ^ s * ‖G z - T‖ ^ s := by
    rw [hD, ← Real.mul_rpow (norm_nonneg M) (norm_nonneg (G z - T))]
    exact Real.rpow_le_rpow (norm_nonneg _) (M.le_opNorm _) hs
  obtain ⟨hi, hI⟩ := h
  change IntegrableOn (fun y => ‖f y - m‖ ^ s) W ∧
    (∫ y in W, ‖f y - m‖ ^ s) ≤ (‖M‖ ^ s * C * K ^ s) * V * E ^ s
  have hmeas : AEStronglyMeasurable (fun z => ‖f z - m‖ ^ s) (volume.restrict W) :=
    (Real.continuous_rpow_const hs).comp_aestronglyMeasurable
      (hfd.mono_measure (Measure.restrict_mono hWU le_rfl)).aestronglyMeasurable.norm
  have hdom := hi.const_mul (‖M‖ ^ s)
  have hfi : IntegrableOn (fun z => ‖f z - m‖ ^ s) W :=
    hdom.mono' hmeas (.of_forall fun z => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hnorm z)
  refine ⟨hfi, ?_⟩
  change (∫ y in W, ‖G y - T‖ ^ s) ≤
    C * V * ((V⁻¹ * ∫ z in U, ‖G z - T‖ ^ 2) ^ (1 / 2 : ℝ)) ^ s at hI
  calc
    _ ≤ ∫ y in W, ‖M‖ ^ s * ‖G y - T‖ ^ s := integral_mono hfi hdom hnorm
    _ = ‖M‖ ^ s * ∫ y in W, ‖G y - T‖ ^ s := integral_const_mul _ _
    _ ≤ ‖M‖ ^ s * (C * V * ((V⁻¹ * ∫ z in U, ‖G z - T‖ ^ 2) ^ (1 / 2 : ℝ)) ^ s) :=
      mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg (norm_nonneg M) s)
    _ ≤ ‖M‖ ^ s * (C * V * (K * E) ^ s) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hroot hs) (mul_nonneg hC hV)) (by positivity)
    _ = _ := by rw [Real.mul_rpow hK.le hE]; ring

end FatSingularSets
