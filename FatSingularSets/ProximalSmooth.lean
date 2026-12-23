module

public import FatSingularSets.MoreauEnvelope
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Local smoothness of the proximal envelope

The inverse function argument in Step 3 of Proposition 7.1.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The proximal optimality equation at a differentiable minimizer. -/
theorem proximal_fderiv_eq {f : V → ℝ} {τ : ℝ} (hτ : 0 < τ) {x y : V}
    (hy : IsMinOn (proximalCost f τ x) univ y) (hd : DifferentiableAt ℝ f y) :
    fderiv ℝ f y = (1 / τ) • innerSL ℝ (x - y) := by
  have hn := ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)).norm_sq
  have hh := hn.const_mul ((2 * τ)⁻¹)
  have hc := hd.hasFDerivAt.add hh
  have hm : IsLocalMin (proximalCost f τ x) y := hy.isLocalMin univ_mem
  have he := hm.fderiv_eq_zero
  have heq : proximalCost f τ x = fun z => f z + (2 * τ)⁻¹ * ‖(fun _ => x) z - id z‖ ^ 2 := by
    funext z
    simp only [proximalCost, id_eq, div_eq_mul_inv, mul_comm]
  have hc' := hc.congr_of_eventuallyEq (.of_forall (congrFun heq))
  rw [hc'.fderiv] at he
  ext v
  have h := congrArg (fun A : V →L[ℝ] ℝ => A v) he
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, zero_apply,
    zero_sub, innerSL_apply_apply] at h ⊢
  change fderiv ℝ f y v + (2 * τ)⁻¹ * (2 • ⟪x - y, -v⟫) = 0 at h
  rw [inner_neg_right, two_nsmul] at h
  field_simp [hτ.ne'] at h ⊢
  linarith only [h]

/-- If the original function is smooth near a proximal point and its Hessian
there is nonnegative, the proximal map and its value are smooth near the
corresponding input. -/
theorem proximal_contDiffAt_of_nonnegative_hessian [FiniteDimensional ℝ V]
    {f : V → ℝ} (hf : ConvexOn ℝ univ f) {τ : ℝ} (hτ : 0 < τ) {p : V → V}
    (hp : ∀ x, IsMinOn (proximalCost f τ x) univ (p x)) (x : V)
    (hs : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f (p x))
    (hess : ∀ v, 0 ≤ ⟪fderiv ℝ
      (fun z => (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f z)) (p x) v, v⟫) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) p x ∧
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun z => proximalCost f τ z (p z)) x := by
  let R := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv
  let g := fun z => R (fderiv ℝ f z)
  let J := fun y => y + τ • g y
  have hf' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ f) (p x) :=
    hs.fderiv_right (by simp)
  have hg : ContDiffAt ℝ (↑(⊤ : ℕ∞)) g (p x) := R.contDiff.contDiffAt.comp (p x) hf'
  have hJ : ContDiffAt ℝ (↑(⊤ : ℕ∞)) J (p x) :=
    contDiffAt_id.add ((contDiffAt_const (c := τ)).smul hg)
  let D := ContinuousLinearMap.id ℝ V + τ • fderiv ℝ g (p x)
  have hD : HasFDerivAt J D (p x) :=
    (hasFDerivAt_id (p x)).add ((hg.differentiableAt (by simp)).hasFDerivAt.const_smul τ)
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr ?_
    intro v hv
    have hh := congrArg (fun z : V => ⟪z, v⟫) hv
    change ⟪v + τ • fderiv ℝ g (p x) v, v⟫ = ⟪(0 : V), v⟫ at hh
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at hh
    have hpos : 0 ≤ τ * ⟪fderiv ℝ g (p x) v, v⟫ := mul_nonneg hτ.le (hess v)
    have hz : ‖v‖ = 0 := by nlinarith only [hpos, hh]
    exact norm_eq_zero.mp hz
  let E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩).toContinuousLinearEquiv
  have hDE : HasFDerivAt J (E : V →L[ℝ] V) (p x) := hD
  have hpL : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (proximal_point_and_residual_nonexpansive hf hτ (hp z) (hp w)).1
  have heq {z : V} (hd : DifferentiableAt ℝ f (p z)) : J (p z) = z := by
    have he := proximal_fderiv_eq hτ (hp z) hd
    have hg' : g (p z) = (1 / τ) • (z - p z) := by
      change R (fderiv ℝ f (p z)) = _
      rw [he, map_smul]
      change (1 / τ) • (InnerProductSpace.toDual ℝ V).symm
        (InnerProductSpace.toDual ℝ V (z - p z)) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
    change p z + τ • g (p z) = z
    rw [hg', smul_smul, one_div, mul_inv_cancel₀ hτ.ne', one_smul]
    abel
  have hJx := heq (hs.differentiableAt (by simp))
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hl := (hJ.hasStrictFDerivAt' hDE hn).eventually_left_inverse
  have hpCont : Tendsto p (𝓝 x) (𝓝 (p x)) := hpL.continuous.continuousAt
  have hs₁ : ContDiffAt ℝ 1 f (p x) := hs.of_le (by simp)
  have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f (p z) :=
    hpCont.eventually (hs₁.eventually (by simp) |>.mono fun _ hz => hz.differentiableAt (by simp))
  have hevent : p =ᶠ[𝓝 x] hJ.localInverse hDE hn := by
    filter_upwards [hpCont.eventually hl, hd] with z h₁ h₂
    exact (show hJ.localInverse hDE hn (J (p z)) = p z from h₁).symm.trans
      (congrArg (hJ.localInverse hDE hn) (heq h₂))
  have hloc := hJ.to_localInverse hDE hn
  rw [hJx] at hloc
  have hps := hloc.congr_of_eventuallyEq hevent
  refine ⟨hps, ?_⟩
  have hnorm : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun z => ‖z - p z‖ ^ 2) x :=
    (contDiffAt_id.sub hps).norm_sq ℝ
  exact (hs.comp x hps).add (hnorm.div_const (2 * τ))

end FatSingularSets
