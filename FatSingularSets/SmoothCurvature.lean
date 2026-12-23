module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Curvature of a convex function at a smooth point

The Hessian bounds are expressed by evaluating the derivative of the
Fréchet derivative twice in the same direction.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The diagonal of the Hessian is nonnegative wherever a convex function is twice smooth. -/
theorem hessian_nonneg_of_convex {f : V → ℝ} (hf : ConvexOn ℝ univ f) (x v : V)
    (hs : ContDiffAt ℝ 2 f x) : 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let l := fun t : ℝ => x + t • v
  let g := f ∘ l
  let a := fun t : ℝ => fderiv ℝ f (l t) v
  have hl (t : ℝ) : HasDerivAt l v t := by
    have h := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    simpa only [l, id_eq, one_smul, zero_add, Pi.add_def] using h
  have hline : (AffineMap.lineMap x (x + v) : ℝ → V) = l := by
    funext t
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]
    exact add_comm _ _
  have hconv : ConvexOn ℝ univ g := by
    have h := hf.comp_affineMap (AffineMap.lineMap x (x + v))
    simpa only [Set.preimage_univ, hline] using h
  have hl₀ : l 0 = x := by simp [l]
  have hs₁ : ContDiffAt ℝ 1 f x := hs.of_le (by norm_num)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (a t) t := by
    have hh := hs₁.eventually (by simp)
    have hlt : Tendsto l (𝓝 0) (𝓝 x) := hl₀ ▸ (hl 0).continuousAt.tendsto
    filter_upwards [hlt.eventually hh] with t ht
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have ha : HasDerivAt a (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hf' : DifferentiableAt ℝ (fderiv ℝ f) (l 0) := by
      rw [hl₀]
      exact (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (l 0) hf'.hasFDerivAt)
      |>.comp_hasDerivAt 0 (hl 0)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      hl₀, a] using h
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht hzero =>
    (show 0 < t from ht).ne' (mem_singleton_iff.mp hzero)
  have hlim := tendsto_nhdsWithin_mono_left hsub ha.tendsto_slope
  apply ge_of_tendsto hlim
  have hd0 := he.self_of_nhds
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht tt
  have ht0 : 0 < t := tt
  have h₁ := hconv.deriv_le_slope (mem_univ (0 : ℝ)) (mem_univ t) ht0 hd0.differentiableAt
  have h₂ := hconv.slope_le_deriv (mem_univ (0 : ℝ)) (mem_univ t) ht0 ht.differentiableAt
  have hdiff : 0 ≤ a t - a 0 := by
    rw [← hd0.deriv, ← ht.deriv]
    exact sub_nonneg.mpr (h₁.trans h₂)
  rw [slope_fun_def_field]
  simpa only [sub_zero] using div_nonneg hdiff ht0.le

/-- The diagonal of the Hessian of the squared norm. -/
theorem hessian_norm_sq_apply (x v : V) :
    fderiv ℝ (fderiv ℝ (fun y : V => ‖y‖ ^ 2)) x v v = 2 * ‖v‖ ^ 2 := by
  have he : fderiv ℝ (fun y : V => ‖y‖ ^ 2) =
      ⇑((2 : ℕ) • innerSL ℝ (E := V)) := fderiv_norm_sq
  rw [he, ContinuousLinearMap.fderiv, two_nsmul, add_apply, add_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, two_mul]

/-- A convex quadratic offset gives the corresponding lower Hessian bound. -/
theorem hessian_lower_of_convex_sub_norm_sq {f : V → ℝ} {a : ℝ}
    (hf : ConvexOn ℝ univ (fun y => f y - a * ‖y‖ ^ 2)) (x v : V)
    (hs : ContDiffAt ℝ 2 f x) : 2 * a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let q := fun y : V => a * ‖y‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hq' := hq.fderiv_right (m := 1) (by norm_num)
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x := hs.fderiv_right (by norm_num)
  have hs₁ : ContDiffAt ℝ 1 f x := hs.of_le (by norm_num)
  have he : fderiv ℝ (fun y => f y - q y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y - fderiv ℝ q y := by
    filter_upwards [hs₁.eventually (by simp)] with y hy
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.sub (hq.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have h := hessian_nonneg_of_convex hf x v (hs.sub hq.contDiffAt)
  change 0 ≤ fderiv ℝ (fderiv ℝ (fun y => f y - q y)) x v v at h
  have hder := ((hf'.differentiableAt (by simp)).hasFDerivAt.sub
    (hq'.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [he.fderiv_eq]
    at h
  change 0 ≤ fderiv ℝ (fderiv ℝ f - fderiv ℝ q) x v v at h
  rw [hder, sub_apply, sub_apply] at h
  have hqf : fderiv ℝ q = a • (fderiv ℝ (fun y : V => ‖y‖ ^ 2)) := by
    funext y
    change fderiv ℝ q y = a • fderiv ℝ (fun z : V => ‖z‖ ^ 2) y
    rw [fderiv_norm_sq_apply]
    exact ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul a).fderiv
  have hqn : fderiv ℝ (fderiv ℝ q) x v v = a * (2 * ‖v‖ ^ 2) := by
    let D := fderiv ℝ (fun y : V => ‖y‖ ^ 2)
    have hD : DifferentiableAt ℝ D x :=
      ((contDiff_norm_sq ℝ (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
    have hh : fderiv ℝ (a • D) x = a • fderiv ℝ D x := (hD.hasFDerivAt.const_smul a).fderiv
    rw [hqf, hh, smul_apply, smul_apply, smul_eq_mul]
    exact congrArg (fun z : ℝ => a * z) (hessian_norm_sq_apply x v)
  linarith only [h, hqn]

/-- A bound for the Lipschitz constant of the derivative bounds its Hessian diagonal. -/
theorem abs_hessian_le_of_lipschitz_fderiv {f : V → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) (x v : V) :
    |fderiv ℝ (fderiv ℝ f) x v v| ≤ L * ‖v‖ ^ 2 := by
  let A := fderiv ℝ (fderiv ℝ f) x
  have hA : ‖A‖ ≤ L :=
    norm_fderiv_le_of_lip' ℝ hL (Eventually.of_forall fun y => hf y x)
  rw [← Real.norm_eq_abs]
  calc
    ‖A v v‖ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
    _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring
    _ ≤ L * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)

end FatSingularSets
