module

public import FatSingularSets.ModelMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

/-! Radial integrability and homogeneous derivative bounds for the model map. -/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets.ModelMap

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- The polar-coordinate criterion for a power of distance on a three-dimensional ball. -/
theorem integrableOn_vec3_norm_rpow_iff {p R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : Vec3 => ‖x‖ ^ p) (ball 0 R) ↔ -3 < p := by
  have hdim : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [integrableOn_fun_norm_addHaar (volume : Measure Vec3) (f := fun t : ℝ => t ^ p), hdim]
  have heq : EqOn (fun y : ℝ => y ^ (3 - 1 : ℕ) • y ^ p) (fun y : ℝ => y ^ (p + 2))
      (Ioo 0 R) := by
    intro y hy
    change (y ^ (3 - 1 : ℕ)) • (y ^ p) = y ^ (p + 2)
    rw [smul_eq_mul, show (3 - 1 : ℕ) = 2 by decide, ← Real.rpow_natCast,
      mul_comm, ← Real.rpow_add hy.1]
    norm_num
  rw [integrableOn_congr_fun heq measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith only [h]

/-- The classical first derivative of the model, as a map on the punctured space. -/
theorem contDiffOn_fderiv_g (l : ℕ) (β : ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fderiv ℝ (g l β)) ({0}ᶜ : Set Vec3) :=
  (contDiffOn_g l β (n := k + 1)).fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl

/-- Simultaneous scaling of a positive radius and the first derivative. -/
theorem fderiv_g_smul (l : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {x : Vec3} (hx : x ≠ 0) :
    fderiv ℝ (g l β) (r • x) = r ^ (β - 1) • fderiv ℝ (g l β) x := by
  apply ContinuousLinearMap.ext
  intro v
  exact fderiv_g_smul_apply l hβ hr hx v

/-- Differentiating a positively homogeneous function lowers the degree by one. -/
private theorem fderiv_smul_of_homogeneous {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : Vec3 → Y} {p r : ℝ} (hr : 0 < r) {x : Vec3} (hx : x ≠ 0)
    (hu : ∀ y ≠ 0, DifferentiableAt ℝ u y)
    (hs : ∀ y ≠ 0, u (r • y) = r ^ p • u y) :
    fderiv ℝ u (r • x) = r ^ (p - 1) • fderiv ℝ u x := by
  let L : Vec3 →L[ℝ] Vec3 := r • ContinuousLinearMap.id ℝ Vec3
  have hh : HasFDerivAt (fun y : Vec3 => u (r • y)) (r ^ p • fderiv ℝ u x) x := by
    refine ((hu x hx).hasFDerivAt.const_smul (r ^ p)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact hs y hy
  have hd : HasFDerivAt (fun y : Vec3 => u (r • y)) ((fderiv ℝ u (r • x)).comp L) x :=
    (hu _ (smul_ne_zero hr.ne' hx)).hasFDerivAt.comp x L.hasFDerivAt
  ext v
  have he := congrArg (fun D : Vec3 →L[ℝ] Y => D v) (hd.fderiv.symm.trans hh.fderiv)
  change fderiv ℝ u (r • x) (r • v) = r ^ p • fderiv ℝ u x v at he
  rw [map_smul] at he
  have he' := congrArg (fun u : Y => r⁻¹ • u) he
  simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at he'
  rwa [← Real.rpow_neg_one r, ← Real.rpow_add hr, show (-1 : ℝ) + p = p - 1 by ring] at he'

/-- The iterated classical derivative is homogeneous of degree `β - 2`. -/
theorem fderiv_fderiv_g_smul (l : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {x : Vec3} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (g l β)) (r • x) = r ^ (β - 2) • fderiv ℝ (fderiv ℝ (g l β)) x := by
  rw [show β - 2 = (β - 1) - 1 by ring]
  refine fderiv_smul_of_homogeneous (u := fderiv ℝ (g l β)) (p := β - 1) hr hx
    (fun y hy => ?_) (fun y hy => fderiv_g_smul l hβ hr hy)
  have hU : IsOpen ({0}ᶜ : Set Vec3) := isClosed_singleton.isOpen_compl
  exact ((contDiffOn_fderiv_g l β (k := 1)).differentiableOn_one y hy).differentiableAt (hU.mem_nhds hy)

/-- A homogeneous map continuous on the unit sphere is bounded by the radial power. -/
private theorem norm_le_mul_rpow_of_homogeneous {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : Vec3 → Y} {p : ℝ} (hc : ContinuousOn u (sphere 0 1))
    (hh : ∀ (r : ℝ), 0 < r → ∀ x ≠ 0, u (r • x) = r ^ p • u x) :
    ∃ C ≥ 0, ∀ x ≠ 0, ‖u x‖ ≤ C * ‖x‖ ^ p := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Vec3) 1).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hp := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hyn : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have hy : y ∈ sphere (0 : Vec3) 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hyn
  have hynz : y ≠ 0 := by intro h; rw [h, norm_zero] at hyn; norm_num at hyn
  have hyx : ‖x‖ • y = x := by simp [y, smul_smul, hp.ne']
  rw [← hyx, hh _ hp y hynz, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _), hyx, mul_comm (‖x‖ ^ p)]
  exact mul_le_mul_of_nonneg_right ((hC y hy).trans (le_max_left _ _)) (Real.rpow_nonneg hp.le _)

/-- The upper estimates for the first two derivatives following (defg). -/
theorem model_derivative_power_bounds (l : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ B₁ ≥ 0, ∃ B₂ ≥ 0, ∀ x ≠ 0,
      ‖fderiv ℝ (g l β) x‖ ≤ B₁ * ‖x‖ ^ (β - 1) ∧
      ‖fderiv ℝ (fderiv ℝ (g l β)) x‖ ≤ B₂ * ‖x‖ ^ (β - 2) := by
  have hU : IsOpen ({0}ᶜ : Set Vec3) := isClosed_singleton.isOpen_compl
  have hsub : sphere (0 : Vec3) 1 ⊆ ({0}ᶜ : Set Vec3) := by
    intro x hx
    change x ≠ 0
    rintro rfl
    simp at hx
  obtain ⟨B₁, hB₁, hb₁⟩ := norm_le_mul_rpow_of_homogeneous
    ((contDiffOn_fderiv_g l β (k := 0)).continuousOn.mono hsub)
      (fun r hr x hx => fderiv_g_smul l hβ hr hx)
  obtain ⟨B₂, hB₂, hb₂⟩ := norm_le_mul_rpow_of_homogeneous
    (((contDiffOn_fderiv_g l β (k := 1)).continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
      (fun r hr x hx => fderiv_fderiv_g_smul l hβ hr hx)
  exact ⟨B₁, hB₁, B₂, hB₂, fun x hx => ⟨hb₁ x hx, hb₂ x hx⟩⟩

end FatSingularSets.ModelMap
