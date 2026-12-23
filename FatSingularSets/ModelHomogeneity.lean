module

public import FatSingularSets.ModelMap
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

@[expose] public section

/-!
# Positive homogeneity of every iterated derivative of the model map
-/

open Function Set
open scoped ContDiff

namespace FatSingularSets.ModelMap

set_option maxHeartbeats 800000 in
/-- On the punctured space, the derivative of order `j` is positively
homogeneous of degree `β - j`. This also includes order zero. -/
theorem iteratedFDeriv_g_smul (l j : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {x : Vec3} (hx : x ≠ 0) :
    iteratedFDeriv ℝ j (g l β) (r • x) =
      r ^ (β - (j : ℝ)) • iteratedFDeriv ℝ j (g l β) x := by
  let e : Vec3 ≃L[ℝ] Vec3 := ContinuousLinearEquiv.smulLeft
    (R₁ := ℝ) (M₁ := Vec3) (Units.mk0 r hr.ne')
  have he (z : Vec3) : e z = r • z := rfl
  have hh : g l β ∘ e = fun z => r ^ β • g l β z := by
    funext z
    rw [comp_apply, he, g_smul l hβ hr.le]
  have hcomp := e.iteratedFDerivWithin_comp_right (g l β) (s := univ)
    uniqueDiffOn_univ (x := x) (mem_univ _) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hcomp
  have hU : IsOpen ({0}ᶜ : Set Vec3) := isClosed_singleton.isOpen_compl
  have hd : ContDiffAt ℝ j (g l β) x :=
    ((contDiffOn_g l β).contDiffAt (hU.mem_nhds hx))
  rw [hh, iteratedFDeriv_const_smul_apply' hd, he x] at hcomp
  apply ContinuousMultilinearMap.ext
  intro v
  have hv := congrArg (fun D : Vec3 [×j]→L[ℝ] Sym3 l => D v) hcomp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, he, smul_apply] at hv
  have hv' : (r ^ j) • iteratedFDeriv ℝ j (g l β) (r • x) v =
      r ^ β • iteratedFDeriv ℝ j (g l β) x v := by
    rw [hv, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h := congrArg (fun w : Sym3 l => (r ^ j)⁻¹ • w) hv'
  simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul] at h
  rw [← Real.rpow_natCast r j, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, add_comm,
    ← sub_eq_add_neg] at h
  simpa only [smul_apply] using h

end FatSingularSets.ModelMap
