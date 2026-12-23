module

public import FatSingularSets.ModelMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Warped translations and the radial gauge

The scalar gauge factor is the reciprocal of the denominator in (gauge).
The inverse and derivative statements are on the punctured space.
-/

open Filter Function Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace FatSingularSets

open ModelMap (Vec3)

/-- The warped translation in (R0). -/
noncomputable def warpedTranslation (χ : ℝ → ℝ) (R : ℝ) (a x : Vec3) : Vec3 :=
  x - χ (‖x‖ / R) • a

theorem warpedTranslation_of_norm_le {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ∈ Icc 0 1, χ t = 1) (a : Vec3) {x : Vec3} (hx : ‖x‖ ≤ R) :
    warpedTranslation χ R a x = x - a := by
  rw [warpedTranslation, hχ _ ⟨by positivity, (div_le_iff₀ hR).2 (by simpa using hx)⟩,
    one_smul]

theorem warpedTranslation_of_le_norm {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ≥ 2, χ t = 0) (a : Vec3) {x : Vec3} (hx : 2 * R ≤ ‖x‖) :
    warpedTranslation χ R a x = x := by
  rw [warpedTranslation, hχ _ ((le_div_iff₀ hR).2 hx), zero_smul, sub_zero]

theorem norm_warpedTranslation_sub_le {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ≥ 0, χ t ∈ Icc 0 1) (a x : Vec3) :
    ‖warpedTranslation χ R a x - x‖ ≤ ‖a‖ := by
  have hc := hχ (‖x‖ / R) (by positivity)
  rw [warpedTranslation, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hc.2

theorem norm_warpedTranslation_bounds {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ≥ 0, χ t ∈ Icc 0 1) (a x : Vec3) :
    ‖x‖ - ‖a‖ ≤ ‖warpedTranslation χ R a x‖ ∧
      ‖warpedTranslation χ R a x‖ ≤ ‖x‖ + ‖a‖ := by
  have hd := norm_warpedTranslation_sub_le hR hχ a x
  have h := abs_norm_sub_norm_le (warpedTranslation χ R a x) x
  obtain ⟨hl, hu⟩ := abs_le.mp (h.trans hd)
  constructor <;> linarith only [hl, hu]

/-- The cutoff makes the warped translation smooth even where the norm
in its formula is evaluated at zero. -/
theorem contDiff_warpedTranslation {n : WithTop ℕ∞} {χ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hχ : ContDiff ℝ n χ) (hχ₁ : ∀ t ∈ Icc 0 1, χ t = 1) (a : Vec3) :
    ContDiff ℝ n (warpedTranslation χ R a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have h : ContDiffAt ℝ n (fun y : Vec3 => y - a) 0 :=
      contDiffAt_id.sub contDiffAt_const
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hR] with y hy
    exact warpedTranslation_of_norm_le hR hχ₁ a (by
      simpa only [Metric.mem_ball, dist_zero_right] using (show dist y 0 < R from hy).le)
  · have hn : ContDiffAt ℝ n (fun y : Vec3 => ‖y‖ / R) x :=
      (contDiffAt_id.norm ℝ hx).div_const R
    exact contDiffAt_id.sub ((hχ.contDiffAt.comp x hn).smul contDiffAt_const)

/-- Quantitative Lipschitz bound for the part of the warped translation
subtracted from the identity. -/
theorem lipschitz_warped_offset {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    {C L : ℝ≥0} (hχ : LipschitzWith C χ) (a : Vec3)
    (hL : (C : ℝ) * ‖a‖ / R ≤ L) :
    LipschitzWith L (fun x : Vec3 => χ (‖x‖ / R) • a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hn := abs_norm_sub_norm_le x y
  have hc := hχ.dist_le_mul (‖x‖ / R) (‖y‖ / R)
  simp only [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR] at hc
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (C : ℝ) * (|‖x‖ - ‖y‖| / R) * ‖a‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ (C : ℝ) * (‖x - y‖ / R) * ‖a‖ := by gcongr
    _ = ((C : ℝ) * ‖a‖ / R) * dist x y := by rw [dist_eq_norm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hL dist_nonneg

/-- Subtracting a contraction from the identity gives a bijection. -/
theorem bijective_sub_contraction {f : Vec3 → Vec3} {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f) : Function.Bijective (fun x => x - f x) := by
  have hc (y : Vec3) : ContractingWith L (fun x => y + f x) :=
    ⟨hL, LipschitzWith.of_dist_le_mul fun x z => by
      simpa only [dist_add_left] using hf.dist_le_mul x z⟩
  have hfixed {x y : Vec3} (he : x - f x = y) : IsFixedPt (fun z => y + f z) x := by
    change y + f x = x
    rw [← he, sub_add_cancel]
  refine ⟨fun x z he => (hc _).fixedPoint_unique' (hfixed rfl) (hfixed he.symm), ?_⟩
  intro y
  let x := (hc y).fixedPoint (fun z => y + f z)
  refine ⟨x, ?_⟩
  have h : y + f x = x := (hc y).fixedPoint_isFixedPt.eq
  exact sub_eq_of_eq_add h.symm

/-- The inverse of identity minus a smooth contraction is smooth and has
Lipschitz constant bounded by the reciprocal of the gap to one. -/
theorem exists_smooth_inverse_sub_contraction {f : Vec3 → Vec3} {L : ℝ≥0}
    (hL : L < 1) (hf : LipschitzWith L f)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    ∃ e : Vec3 ≃ Vec3, (∀ x, e x = x - f x) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) e.symm ∧
      ∀ y, ‖fderiv ℝ e.symm y‖ ≤ (1 - (L : ℝ))⁻¹ := by
  let F := fun x => x - f x
  let e := Equiv.ofBijective F (bijective_sub_contraction hL hf)
  have he (x : Vec3) : e x = F x := rfl
  have hgap : 0 < 1 - (L : ℝ) := sub_pos.mpr (by exact_mod_cast hL)
  have hdist (x y : Vec3) : (1 - (L : ℝ)) * ‖x - y‖ ≤ ‖F x - F y‖ := by
    have hl := hf.dist_le_mul x y
    simp only [dist_eq_norm] at hl
    have heq : F x - F y + (f x - f y) = x - y := by dsimp only [F]; abel
    have h := norm_add_le (F x - F y) (f x - f y)
    rw [heq] at h
    linarith only [h, hl]
  let C : ℝ≥0 := ⟨(1 - (L : ℝ))⁻¹, inv_nonneg.mpr hgap.le⟩
  have hlip : LipschitzWith C (e.symm : Vec3 → Vec3) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hdist (e.symm x) (e.symm y)
    change (1 - (L : ℝ)) * ‖e.symm x - e.symm y‖ ≤ ‖e (e.symm x) - e (e.symm y)‖ at h
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    simp only [dist_eq_norm]
    change ‖e.symm x - e.symm y‖ ≤ (1 - (L : ℝ))⁻¹ * ‖x - y‖
    exact (le_inv_mul_iff₀ hgap).mpr h
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := contDiff_id.sub hs
  refine ⟨e, he, contDiff_iff_contDiffAt.mpr ?_, fun _ => norm_fderiv_le_of_lipschitz ℝ hlip⟩
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hnf := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf
  have hn : ‖fderiv ℝ f x‖ < 1 := hnf.trans_lt (by exact_mod_cast hL)
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hn
  let D := ContinuousLinearEquiv.ofUnit u
  have hD : HasFDerivAt F (D : Vec3 →L[ℝ] Vec3) x := by
    change HasFDerivAt F (u : Vec3 →L[ℝ] Vec3) x
    rw [hu]
    exact (hasFDerivAt_id x).sub (hs.differentiable (by simp) x).hasFDerivAt
  have hc := hF.contDiffAt (x := x)
  have hn₀ : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hstrict := hc.hasStrictFDerivAt' hD hn₀
  refine (hc.to_localInverse hD hn₀).congr_of_eventuallyEq ?_
  exact hstrict.localInverse_unique (.of_forall fun z => e.symm_apply_apply z)

/-- The radial gauge, extended at zero by its algebraic formula. -/
noncomputable def radialGauge (c γ : ℝ) (x : Vec3) : Vec3 :=
  (c * ‖x‖ ^ (-1 - γ)) • x

private theorem radialGauge_eq_direction (c γ : ℝ) {x : Vec3} (hx : x ≠ 0) :
    radialGauge c γ x = (c * ‖x‖ ^ (-γ)) • (‖x‖⁻¹ • x) := by
  have h := norm_pos_iff.mpr hx
  rw [radialGauge, smul_smul, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add h]
  ring_nf

theorem norm_radialGauge {c : ℝ} (hc : 0 < c) (γ : ℝ) {x : Vec3} (hx : x ≠ 0) :
    ‖radialGauge c γ x‖ = c * ‖x‖ ^ (-γ) := by
  have hn := norm_pos_iff.mpr hx
  rw [radialGauge_eq_direction c γ hx, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ c * ‖x‖ ^ (-γ)),
    abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne', mul_one]

theorem radialGauge_ne_zero {c : ℝ} (hc : 0 < c) (γ : ℝ) {x : Vec3} (hx : x ≠ 0) :
    radialGauge c γ x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_radialGauge hc γ hx]
  positivity

private theorem direction_radialGauge {c : ℝ} (hc : 0 < c) (γ : ℝ) {x : Vec3} (hx : x ≠ 0) :
    ‖radialGauge c γ x‖⁻¹ • radialGauge c γ x = ‖x‖⁻¹ • x := by
  rw [norm_radialGauge hc γ hx, radialGauge_eq_direction c γ hx, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- The explicit left inverse of the gauge on the punctured space. -/
theorem radialGauge_inverse_left {c : ℝ} (hc : 0 < c) {γ : ℝ} (hγ : 0 < γ)
    {x : Vec3} (hx : x ≠ 0) :
    radialGauge (c ^ γ⁻¹) γ⁻¹ (radialGauge c γ x) = x := by
  have hn := norm_pos_iff.mpr hx
  rw [radialGauge_eq_direction _ _ (radialGauge_ne_zero hc γ hx), direction_radialGauge hc γ hx,
    norm_radialGauge hc γ hx, Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul hn.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one,
    Real.rpow_neg hc.le, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

theorem radialGauge_inverse_right {c : ℝ} (hc : 0 < c) {γ : ℝ} (hγ : 0 < γ)
    {x : Vec3} (hx : x ≠ 0) :
    radialGauge c γ (radialGauge (c ^ γ⁻¹) γ⁻¹ x) = x := by
  have h := radialGauge_inverse_left (Real.rpow_pos_of_pos hc γ⁻¹) (inv_pos.mpr hγ) hx
  simpa only [inv_inv, ← Real.rpow_mul hc.le, inv_mul_cancel₀ hγ.ne', Real.rpow_one] using h

/-- The gauge is smooth away from the pole, including for the inverse parameters. -/
theorem contDiffOn_radialGauge (c γ : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (radialGauge c γ) ({0}ᶜ : Set Vec3) := by
  have hr : ContDiffOn ℝ n (fun x : Vec3 => ‖x‖ ^ (-1 - γ)) ({0}ᶜ : Set Vec3) :=
    (contDiffOn_id.norm ℝ fun _ hx => hx).rpow_const_of_ne fun _ hx => norm_ne_zero_iff.mpr hx
  exact (contDiffOn_const.mul hr).smul contDiffOn_id

/-- The unnormalized model gradient identity in (gradG). -/
theorem scaled_gradient_eq_H_radialGauge (l : ℕ) {c γ : ℝ}
    (hc : 0 < c) (hγ : γ < 1 / 2) {y : Vec3} (hy : y ≠ 0) :
    c • ModelMap.gradient l (1 - γ) y = ModelMap.H l (1 - γ) (radialGauge c γ y) := by
  rw [ModelMap.gradient_eq_H_gauge l hγ hy, radialGauge, ← smul_smul,
    ModelMap.H_smul l (1 - γ) hc.le]


/-- The derivative of the radial gauge off its pole. -/
theorem hasFDerivAt_radialGauge (c γ : ℝ) {y : Vec3} (hy : y ≠ 0) :
    HasFDerivAt (radialGauge c γ)
      ((c * ‖y‖ ^ (-1 - γ)) • ContinuousLinearMap.id ℝ Vec3 +
        (((c * ((-1 - γ) * ‖y‖ ^ (-1 - γ - 2))) • innerSL ℝ y).smulRight y)) y := by
  have h := (ModelMap.norm_rpow_hasFDerivAt (-1 - γ) hy).const_mul c
  have hd := h.smul (hasFDerivAt_id y)
  suffices hh : HasFDerivAt (radialGauge c γ) _ y from hh
  exact (hd.congr_of_eventuallyEq (.of_forall (fun _ => rfl))).congr_fderiv (by
    simp only [id_eq, smul_smul])

/-- The derivative formula in Lemma 4.2 written as identity minus a radial projection. -/
theorem fderiv_radialGauge_apply {c γ : ℝ} (hc : 0 < c) {y : Vec3} (hy : y ≠ 0)
    (v : Vec3) :
    fderiv ℝ (radialGauge c γ) y v = (‖radialGauge c γ y‖ / ‖y‖) •
      (v - ((1 + γ) * ⟪y, v⟫ / ‖y‖ ^ 2) • y) := by
  have hn := norm_pos_iff.mpr hy
  rw [(hasFDerivAt_radialGauge c γ hy).fderiv, add_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    norm_radialGauge hc γ hy, smul_sub, smul_smul]
  have hscale : ‖y‖ ^ (-γ) / ‖y‖ = ‖y‖ ^ (-1 - γ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn]
    congr 1
    ring
  have hpow : ‖y‖ ^ (-1 - γ - 2) = ‖y‖ ^ (-1 - γ) / ‖y‖ ^ 2 := by
    rw [Real.rpow_sub hn, Real.rpow_two]
  rw [mul_div_assoc, hscale, hpow]
  have hcoeff : c * ((-1 - γ) * (‖y‖ ^ (-1 - γ) / ‖y‖ ^ 2)) * ⟪y, v⟫ =
      -(c * ‖y‖ ^ (-1 - γ) * ((1 + γ) * ⟪y, v⟫ / ‖y‖ ^ 2)) := by ring
  rw [hcoeff, neg_smul, ← sub_eq_add_neg]

/-- Chain rule for the scaled model map in the warped gauge. -/
theorem hasFDerivAt_warped_model (l : ℕ) {γ : ℝ} (c : ℝ)
    {φ : Vec3 → Vec3} {φ' : Vec3 →L[ℝ] Vec3} {x : Vec3}
    (hφ : HasFDerivAt φ φ' x) (hx : φ x ≠ 0) :
    HasFDerivAt (fun z => c • ModelMap.g l (1 - γ) (φ z))
      ((c • fderiv ℝ (ModelMap.g l (1 - γ)) (φ x)).comp φ') x := by
  have hg := ModelMap.g_hasFDerivAt l (1 - γ) hx
  have h := (hg.const_smul c).comp x hφ
  rw [hg.fderiv]
  exact h.congr_of_eventuallyEq (.of_forall fun _ => rfl)

end FatSingularSets
