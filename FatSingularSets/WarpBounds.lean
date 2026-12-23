module

public import FatSingularSets.PrescribedRadius
import all FatSingularSets.WarpDerivativeBounds
import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-! The two derivative estimates in (4.15)₃ in operator and Euclidean norms. -/

open scoped InnerProductSpace

namespace FatSingularSets.PrescribedRadius

open CellCutoff (center chi)
open ModelMap (Vec3)
open CellMap (phi)

/-- Tabulate the two input slots of a second derivative in the orthonormal basis. -/
noncomputable def secondColumns (A : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3) :
    PiLp 2 (fun _ : Fin 3 => PiLp 2 (fun _ : Fin 3 => Vec3)) :=
  WithLp.toLp 2 fun j : Fin 3 => columns (A (EuclideanSpace.single j 1))

private theorem scalar_columns (L : Vec3 →L[ℝ] ℝ) : ‖columns L‖ = ‖L‖ := by
  let v : Vec3 := (InnerProductSpace.toDual ℝ Vec3).symm L
  have he : columns L = v := by
    apply PiLp.ext
    intro i
    change L (EuclideanSpace.single i 1) = v i
    have h : ⟪v, EuclideanSpace.single i 1⟫_ℝ = L (EuclideanSpace.single i 1) :=
      InnerProductSpace.toDual_symm_apply
    simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using h.symm
  rw [he]
  exact (InnerProductSpace.toDual ℝ Vec3).symm.norm_map L

private theorem rank_one_columns (L : Vec3 →L[ℝ] ℝ) (a : Vec3) :
    ‖columns (-(L.smulRight a))‖ = ‖-(L.smulRight a)‖ := by
  rw [norm_neg, ContinuousLinearMap.norm_smulRight_apply, ← scalar_columns]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ‖-(L (EuclideanSpace.single i 1) • a)‖ ^ 2 =
    ‖L (EuclideanSpace.single i 1)‖ ^ 2 * ‖a‖ ^ 2
  rw [norm_neg, norm_smul, mul_pow]

/-- The operator and Euclidean norms of the perturbation coincide, including
the regions where the cutoff is constant. -/
theorem norm_columns_phi_sub_id {m : ℕ} (i : Fin m) {R : ℝ} (hR : 0 < R) (x : Vec3) :
    let D := fderiv ℝ (phi R i) x - ContinuousLinearMap.id ℝ Vec3
    ‖columns D‖ = ‖D‖ := by
  change ‖columns (fderiv ℝ (warpedTranslation chi R (center m i)) x -
    ContinuousLinearMap.id ℝ Vec3)‖ = ‖fderiv ℝ (warpedTranslation chi R (center m i)) x -
    ContinuousLinearMap.id ℝ Vec3‖
  rw [WarpDerivativeBounds.fderiv_warpedTranslation_sub_id hR]
  exact rank_one_columns _ _

private theorem secondColumns_le (A : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3) :
    ‖secondColumns A‖ ≤ 3 * ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ‖A‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ => ?_
      let e (k : Fin 3) : Vec3 := EuclideanSpace.single k 1
      have he (k : Fin 3) : ‖e k‖ = 1 := by simp [e, PiLp.norm_single]
      have h := (A (e i)).le_opNorm (e j)
      have h' := A.le_opNorm (e i)
      rw [he, mul_one] at h h'
      exact pow_le_pow_left₀ (norm_nonneg _) (h.trans h') 2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Equation (4.15)₃. The first estimate uses exactly the prescribed radius.
One absolute constant for the second works for all centers, scales and points. -/
theorem phi_derivative_estimates :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {m : ℕ} (i : Fin m) {R : ℝ}, radius ≤ R → ∀ x : Vec3,
      let D := fderiv ℝ (phi R i) x - ContinuousLinearMap.id ℝ Vec3
      let A := fderiv ℝ (fderiv ℝ (phi R i)) x
      ‖columns D‖ ≤ radius / (2 * R) ∧ ‖D‖ ≤ radius / (2 * R) ∧
        radius / (2 * R) ≤ 1 / 2 ∧ ‖secondColumns A‖ ≤ c / R ^ 2 ∧ ‖A‖ ≤ c / R ^ 2 := by
  obtain ⟨B, hB, hA⟩ := norm_second_phi_bound
  refine ⟨3 * B, by linarith only [hB], ?_⟩
  intro m i R hR x
  have hR₀ := zero_lt_one.trans_le (one_le_of_radius hR)
  have hD := norm_phi_sub_id_bound hR i x
  rw [show (radius / 2) / R = radius / (2 * R) by ring] at hD
  have h₂ := hA i hR₀ x
  refine ⟨(norm_columns_phi_sub_id i hR₀ x).le.trans hD.1, hD.1, hD.2, ?_, ?_⟩
  · rw [mul_div_assoc]
    exact (secondColumns_le _).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  · exact h₂.trans (div_le_div_of_nonneg_right (by linarith only [hB]) (sq_nonneg _))

end FatSingularSets.PrescribedRadius
