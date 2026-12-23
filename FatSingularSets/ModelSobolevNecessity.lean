module

public import FatSingularSets.ModelSobolevBounds
public import FatSingularSets.WeakDerivative
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

/-!
# Necessity of the model map's quadratic Sobolev threshold
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets.ModelMap

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private theorem hasDerivAt_rpow_smul_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (v : E) : HasDerivAt (fun t : ℝ => t ^ p • v) (p • v) 1 := by
  have h := (Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)).smul_const v
  simpa only [Real.one_rpow, mul_one] using h

private theorem fderiv_g_apply_self (l : ℕ) {β : ℝ} (hβ : 0 < β) {x : Vec3} (hx : x ≠ 0) :
    fderiv ℝ (g l β) x x = β • g l β x := by
  have hray : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hd := (g_hasFDerivAt l β hx).differentiableAt.hasFDerivAt
  have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hd hray (one_smul ℝ x).symm
  have h₂ : HasDerivAt (g l β ∘ fun t : ℝ => t • x) (β • g l β x) 1 := by
    refine (hasDerivAt_rpow_smul_one β (g l β x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact g_smul l hβ ht.le x
  exact h₁.deriv.symm.trans h₂.deriv

set_option synthInstance.maxHeartbeats 100000 in
private theorem fderiv_fderiv_g_radial (l : ℕ) {β : ℝ} (hβ : 0 < β) {x : Vec3} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (g l β)) x x x = ((β - 1) * β) • g l β x := by
  let U := ({0}ᶜ : Set Vec3)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hxU : x ∈ U := hx
  have hd : ContDiffOn ℝ 1 (fderiv ℝ (g l β)) U :=
    (contDiffOn_g l β (n := ⊤)).fderiv_of_isOpen hU le_top
  have hdf := (hd.differentiableOn (by norm_num) x hxU).differentiableAt
    (hU.mem_nhds hxU)
  have hray : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hdf.hasFDerivAt hray (one_smul ℝ x).symm
  let ev : (Vec3 →L[ℝ] Sym3 l) →L[ℝ] Sym3 l := ContinuousLinearMap.apply ℝ (Sym3 l) x
  have hEval : HasFDerivAt ev ev (fderiv ℝ (g l β) x) := ev.hasFDerivAt
  have h₂ : HasDerivAt (fun t : ℝ => fderiv ℝ (g l β) (t • x) x)
      ((fderiv ℝ (fderiv ℝ (g l β)) x x) x) 1 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hEval h₁ (by simp)
  have h₃ : HasDerivAt (fun t : ℝ => fderiv ℝ (g l β) (t • x) x)
      ((β - 1) • fderiv ℝ (g l β) x x) 1 := by
    refine (hasDerivAt_rpow_smul_one (β - 1) (fderiv ℝ (g l β) x x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact fderiv_g_smul_apply l hβ ht hx x
  rw [h₂.deriv.symm.trans h₃.deriv, fderiv_g_apply_self l hβ hx, smul_smul]

set_option synthInstance.maxHeartbeats 100000 in
/-- The double radial derivative supplies a nonzero lower bound of the
homogeneous order of the Hessian. -/
theorem fderiv_fderiv_g_lower (l : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {x : Vec3} (hx : x ≠ 0) :
    (1 - β) * β * ‖x‖ ^ (β - 2) ≤ ‖fderiv ℝ (fderiv ℝ (g l β)) x‖ := by
  let D := fderiv ℝ (fderiv ℝ (g l β)) x
  have hn := norm_pos_iff.mpr hx
  have hR : ‖D x x‖ = (1 - β) * β * ‖x‖ ^ β := by
    change ‖(fderiv ℝ (fderiv ℝ (g l β)) x x x : Sym3 l)‖ = _
    rw [fderiv_fderiv_g_radial l hβ hx, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_neg (sub_neg.mpr hβ₁), abs_of_pos hβ, norm_g l hβ]
    ring
  have hD : ‖D x x‖ ≤ ‖D‖ * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖D x‖ * ‖x‖ := (D x).le_opNorm x
      _ ≤ (‖D‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (D.le_opNorm x) (norm_nonneg x)
      _ = _ := by ring
  rw [hR] at hD
  have hh := (div_le_iff₀ (sq_pos_of_pos hn)).mpr hD
  rw [Real.rpow_sub hn, Real.rpow_two, ← mul_div_assoc]
  exact hh

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
private theorem ae_eq_classical_model_hessian (l : ℕ) (β R : ℝ)
    {G : Vec3 → Vec3 →L[ℝ] Sym3 l}
    {H : Vec3 → Vec3 →L[ℝ] (Vec3 →L[ℝ] Sym3 l)}
    (hG : HasWeakFDerivOn (ball (0 : Vec3) R) (g l β) G)
    (hH : HasWeakFDerivOn (ball (0 : Vec3) R) G H) :
    H =ᵐ[volume.restrict (ball (0 : Vec3) R)] fderiv ℝ (fderiv ℝ (g l β)) := by
  let B := ball (0 : Vec3) R
  let U := B ∩ ({0}ᶜ : Set Vec3)
  have hU : IsOpen U := isOpen_ball.inter isClosed_singleton.isOpen_compl
  have hU0 : U ⊆ ({0}ᶜ : Set Vec3) := inter_subset_right
  have hGc : G =ᵐ[volume.restrict U] fderiv ℝ (g l β) :=
    hG.ae_eq_fderiv_on hU inter_subset_left ((contDiffOn_g l β).mono hU0)
  have hdiff : ContDiffOn ℝ 1 (fderiv ℝ (g l β)) U :=
    ((contDiffOn_g l β (n := ⊤)).fderiv_of_isOpen isClosed_singleton.isOpen_compl le_top).mono hU0
  have hHv := hH.mono (show U ⊆ B from inter_subset_left)
  have hchanged : HasWeakFDerivOn U (fderiv ℝ (g l β)) H := by
    refine ⟨LocallyIntegrableOn.congr hGc hHv.1, hHv.2.1, ?_⟩
    intro φ hφ d
    rw [hHv.2.2 φ hφ d]
    congr 1
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hGc] with y hy
    by_cases hyU : y ∈ U
    · rw [hy hyU]
    · have hφU := (tsupport_fderiv_subset ℝ (f := φ)).trans hφ.2.2
      have hφy : fderiv ℝ φ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hyU (hφU h))
      simp only [hφy, zero_apply, zero_smul]
  have hHc : H =ᵐ[volume.restrict U] fderiv ℝ (fderiv ℝ (g l β)) :=
    hchanged.ae_eq_fderiv_on hU Subset.rfl hdiff
  have h0 : ∀ᵐ x ∂(volume : Measure Vec3), x ∉ ({0} : Set Vec3) :=
    ae_iff.mpr (by simp)
  have heq : volume.restrict U = (volume : Measure Vec3).restrict B := by
    apply Measure.restrict_congr_set
    filter_upwards [h0] with y hy
    change (y ∈ B ∩ ({0}ᶜ : Set Vec3)) = (y ∈ B)
    simp [hy]
  rwa [heq] at hHc

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
private theorem integrableOn_radial_power_of_model_memW22 (l : ℕ)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) {R : ℝ}
    (hg : MemW2p 2 (ball (0 : Vec3) R) (g l β)) :
    IntegrableOn (fun x : Vec3 => ‖x‖ ^ (2 * (β - 2))) (ball (0 : Vec3) R) := by
  obtain ⟨G, H, hG, hH⟩ := hg
  let μ : Measure Vec3 := volume.restrict (ball (0 : Vec3) R)
  let a := (1 - β) * β
  have ha : 0 < a := mul_pos (sub_pos.mpr hβ₁) hβ
  have hc : 0 < a ^ 2 := sq_pos_of_pos ha
  have hHe := ae_eq_classical_model_hessian l β R hG.2.2 hH.2.2
  have h0 : ∀ᵐ x ∂(volume : Measure Vec3), x ≠ 0 :=
    ae_iff.mpr (by simp)
  have h0' := h0.filter_mono (ae_mono (Measure.restrict_le_self (s := ball (0 : Vec3) R)))
  have hHsq : Integrable (fun x => ‖H x‖ ^ 2) μ :=
    hH.2.1.integrable_norm_pow (p := 2) (by decide)
  refine (hHsq.const_mul (a ^ 2)⁻¹).mono'
    (measurable_norm.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hHe, h0'] with x hxe hx
  have h := pow_le_pow_left₀
    (mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg x) _))
    (fderiv_fderiv_g_lower l hβ hβ₁ hx) 2
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg x), ← hxe] at h
  simp only [Nat.cast_ofNat, mul_comm (β - 2) (2 : ℝ)] at h
  change a ^ 2 * ‖x‖ ^ (2 * (β - 2)) ≤ ‖H x‖ ^ 2 at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), ← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using h)

/-- If the model belongs to the quadratic second-order Sobolev space on any
ball about its singularity, then its blow-up exponent is strictly below one-half. -/
theorem gamma_lt_half_of_memW22_model (l : ℕ) {γ R : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hR : 0 < R) (hg : MemW2p 2 (ball (0 : Vec3) R) (g l (1 - γ))) :
    γ < 1 / 2 := by
  have hpow := integrableOn_radial_power_of_model_memW22 l (sub_pos.mpr hγ₁)
    (sub_lt_self 1 hγ) hg
  have ht := (integrableOn_vec3_norm_rpow_iff hR).mp hpow
  linarith only [ht]

end FatSingularSets.ModelMap
