module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Quadratic tangent inequality

The first-order lower bound in (growthF) follows from the uniform Hessian
lower bound in (ell), by subtracting a quadratic along each line segment.
-/

open Set

namespace FatSingularSets

/-- A uniform lower Hessian bound gives the corresponding quadratic
lower bound for the error in the first-order Taylor approximation. -/
theorem quadratic_tangent_le_of_hessian_lower_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {ν : ℝ}
    (hF : ContDiff ℝ 2 F)
    (hν : ∀ z ξ, ν * ‖ξ‖ ^ 2 ≤ iteratedFDeriv ℝ 2 F z (fun _ => ξ))
    (x y : E) :
    F x + fderiv ℝ F x (y - x) + ν * ‖y - x‖ ^ 2 / 2 ≤ F y := by
  let v := y - x
  let a := ν * ‖v‖ ^ 2 / 2
  let line (t : ℝ) := x + t • v
  let parabola (t : ℝ) := a * t ^ 2
  let ψ := (F ∘ line) - parabola
  have hline t : HasDerivAt line v t := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hline_diff : ContDiff ℝ 2 line := by dsimp [line]; fun_prop
  have hline_deriv : deriv line = fun _ => v := funext fun t => (hline t).deriv
  have hline_second t : iteratedDeriv 2 line t = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hline_deriv, deriv_const]
  have hpar_diff : ContDiff ℝ 2 parabola := by dsimp [parabola]; fun_prop
  have hpar_second t : iteratedDeriv 2 parabola t = ν * ‖v‖ ^ 2 := by
    dsimp only [parabola]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num [Nat.descFactorial, a]
  have hψ_diff : ContDiff ℝ 2 ψ := (hF.comp hline_diff).sub hpar_diff
  have hψ_convex : ConvexOn ℝ univ ψ := by
    apply convexOn_univ_of_deriv2_nonneg (hψ_diff.differentiable (by norm_num))
      hψ_diff.differentiable_deriv_two
    intro t
    rw [← iteratedDeriv_eq_iterate, show ψ = (F ∘ line) - parabola from rfl,
      iteratedDeriv_sub (hF.comp hline_diff).contDiffAt hpar_diff.contDiffAt,
      iteratedDeriv_vcomp_two hF.contDiffAt hline_diff.contDiffAt,
      hline_second, hline_deriv, map_zero, add_zero, hpar_second, sub_nonneg]
    exact hν (line t) v
  have hF_der (t : ℝ) : HasDerivAt (F ∘ line) (fderiv ℝ F (line t) v) t :=
    ((hF.differentiable (by norm_num) (line t)).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hpar_zero : HasDerivAt parabola 0 0 := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero] using
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul a)
  have hψ_zero : HasDerivAt ψ (fderiv ℝ F x v) 0 := by
    simpa only [ψ, line, zero_smul, add_zero, sub_zero] using
      (hF_der 0).sub hpar_zero
  have htan := hψ_convex.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1)
    zero_lt_one hψ_zero
  have hstep : x + v = y := by simp [v, add_sub_cancel]
  rw [slope_def_field] at htan
  simp only [ψ, Pi.sub_apply, Function.comp_apply, line, zero_smul, add_zero, one_smul,
    hstep, parabola, zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, mul_zero, mul_one, sub_zero,
    div_one] at htan
  change F x + fderiv ℝ F x v + a ≤ F y
  linarith only [htan]

end FatSingularSets
