module

public import FatSingularSets.CellMap

@[expose] public section

/-!
# Uniform derivatives of the warped translations

The bounds on the displacement derivative and its differential in (propPhi).
-/

open Set Filter Metric
open scoped NNReal Topology

namespace FatSingularSets.WarpDerivativeBounds

open CellCutoff (chi center)
open ModelMap (Vec3)

private noncomputable def radialCutoff (x : Vec3) : ℝ := chi ‖x‖

private theorem contDiff_radialCutoff : ContDiff ℝ (↑(⊤ : ℕ∞)) radialCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Vec3) zero_lt_one] with y hy
    exact CellCutoff.chi_eq_one (by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hy).le)
  · exact CellCutoff.contDiff_chi.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

private theorem radialCutoff_derivative_bounds : ∃ C : ℝ≥0, 1 ≤ (C : ℝ) ∧
    ∀ x : Vec3, ‖fderiv ℝ radialCutoff x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ radialCutoff) x‖ ≤ C := by
  have hD : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ radialCutoff) := contDiff_radialCutoff.fderiv_right (by simp)
  have hDD : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ (fderiv ℝ radialCutoff)) :=
    hD.fderiv_right (by simp)
  let f := fun x : Vec3 => ‖fderiv ℝ radialCutoff x‖ + ‖fderiv ℝ (fderiv ℝ radialCutoff) x‖
  have hDDnorm : Continuous fun x => ‖fderiv ℝ (fderiv ℝ radialCutoff) x‖ :=
    Continuous.norm (E := Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ))
      (f := fderiv ℝ (fderiv ℝ radialCutoff)) hDD.continuous
  have hf : Continuous f := hD.continuous.norm.add hDDnorm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Vec3) 2).bddAbove_image (f := f) hf.continuousOn
  let C : ℝ≥0 := ⟨max 1 B, zero_le_one.trans (le_max_left _ _)⟩
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ 2
  · have h : ‖fderiv ℝ radialCutoff x‖ + ‖fderiv ℝ (fderiv ℝ radialCutoff) x‖ ≤ C :=
      (hB (mem_image_of_mem f (mem_closedBall.mpr (by simpa only [dist_zero_right] using hx)))).trans
      (le_max_right _ _)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ radialCutoff) x))).trans h,
      (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ radialCutoff x))).trans h⟩
  · have hn : radialCutoff =ᶠ[𝓝 x] fun _ => 0 := by
      have he := (continuous_norm.continuousAt (x := x)) (Ioi_mem_nhds (lt_of_not_ge hx))
      filter_upwards [he] with z hz
      exact CellCutoff.chi_eq_zero (mem_Ioi.mp hz).le
    rw [hn.fderiv_eq, hn.fderiv.fderiv_eq]
    simp
    rw [ContinuousLinearMap.opNorm_zero]
    exact C.property

private theorem fderiv_warpedTranslation_sub_id {R : ℝ} (hR : 0 < R) (a x : Vec3) :
    fderiv ℝ (warpedTranslation chi R a) x - ContinuousLinearMap.id ℝ Vec3 =
      -((R⁻¹ • fderiv ℝ radialCutoff (R⁻¹ • x)).smulRight a) := by
  let S : Vec3 →L[ℝ] Vec3 := R⁻¹ • ContinuousLinearMap.id ℝ Vec3
  have h := (contDiff_radialCutoff.differentiable (by simp) (S x)).hasFDerivAt.comp x (S.hasFDerivAt (x := x))
  have h' := (hasFDerivAt_id (𝕜 := ℝ) x).sub (h.smul_const a)
  have he : warpedTranslation chi R a =ᶠ[𝓝 x] (id - (radialCutoff ∘ S) • fun _ => a) := by
    refine .of_forall fun z => ?_
    have hz : ‖S z‖ = ‖z‖ / R := by
      simp only [S, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), div_eq_mul_inv, mul_comm]
    change z - chi (‖z‖ / R) • a = z - chi ‖S z‖ • a
    rw [hz]
  rw [(h'.congr_of_eventuallyEq he).fderiv, sub_sub_cancel_left]
  congr 2
  ext z
  simp only [S, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

/-- The uniform warp estimates. The second inequality controls differences of
the warping derivative by a constant of order `R⁻²`. -/
theorem warpedTranslation_derivative_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {R : ℝ}, 0 < R → ∀ a x y : Vec3,
      ‖fderiv ℝ (warpedTranslation chi R a) x - ContinuousLinearMap.id ℝ Vec3‖ ≤ C * ‖a‖ / R ∧
      ‖fderiv ℝ (warpedTranslation chi R a) x - fderiv ℝ (warpedTranslation chi R a) y‖ ≤
        (C * ‖a‖ / R ^ 2) * ‖x - y‖ := by
  obtain ⟨C, hC, h⟩ := radialCutoff_derivative_bounds
  have hDs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ radialCutoff) :=
    contDiff_radialCutoff.fderiv_right (by simp)
  have hD := hDs.differentiable (by simp)
  have hL : LipschitzWith C (fderiv ℝ radialCutoff) := lipschitzWith_of_nnnorm_fderiv_le hD
    (fun z => (NNReal.coe_le_coe.mp (h z).2))
  refine ⟨C, hC, ?_⟩
  intro R hR a x y
  constructor
  · rw [fderiv_warpedTranslation_sub_id hR, norm_neg, ContinuousLinearMap.norm_smulRight_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h (R⁻¹ • x)).1 (inv_nonneg.mpr hR.le)) (norm_nonneg a)
    exact hb.trans_eq (by ring)
  · let A : (Vec3 →L[ℝ] ℝ) →L[ℝ] (Vec3 →L[ℝ] Vec3) := (ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).flip a
    have he (z : Vec3) : fderiv ℝ (warpedTranslation chi R a) z - ContinuousLinearMap.id ℝ Vec3 =
        -(A (R⁻¹ • fderiv ℝ radialCutoff (R⁻¹ • z))) := fderiv_warpedTranslation_sub_id hR a z
    rw [← sub_sub_sub_cancel_right _ _ (ContinuousLinearMap.id ℝ Vec3), he x, he y, neg_sub_neg,
      ← map_sub, ← smul_sub (R⁻¹) (fderiv ℝ radialCutoff (R⁻¹ • y)) (fderiv ℝ radialCutoff (R⁻¹ • x))]
    change ‖(R⁻¹ • (fderiv ℝ radialCutoff (R⁻¹ • y) - fderiv ℝ radialCutoff (R⁻¹ • x))).smulRight a‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hsec := hL.dist_le_mul (R⁻¹ • y) (R⁻¹ • x)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), norm_sub_rev y x] at hsec
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsec (inv_nonneg.mpr hR.le)) (norm_nonneg a)
    exact hb.trans_eq (by ring)

/-- In particular, the warp derivative estimates apply to the profile's center cuts. -/
theorem phi_derivative_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {m : ℕ} (i : Fin m) {R : ℝ}, 0 < R → ∀ x y : Vec3,
      ‖fderiv ℝ (CellMap.phi R i) x - ContinuousLinearMap.id ℝ Vec3‖ ≤ C / R ∧
      ‖fderiv ℝ (CellMap.phi R i) x - fderiv ℝ (CellMap.phi R i) y‖ ≤ (C / R ^ 2) * ‖x - y‖ := by
  obtain ⟨C, hC, h⟩ := warpedTranslation_derivative_bounds
  refine ⟨C, hC, ?_⟩
  intro m i R hR x y
  obtain ⟨h₁, h₂⟩ := h hR (center m i) x y
  have hcent : ‖center m i‖ ≤ 1 := (CellCutoff.norm_center_le i).trans (by norm_num)
  have hc := mul_le_mul_of_nonneg_left hcent (zero_le_one.trans hC)
  rw [mul_one] at hc
  exact ⟨h₁.trans (div_le_div_of_nonneg_right hc hR.le),
    h₂.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg _)) (norm_nonneg _))⟩

end FatSingularSets.WarpDerivativeBounds
