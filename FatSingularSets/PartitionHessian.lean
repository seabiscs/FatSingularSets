module

public import FatSingularSets.SmoothCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-!
# Hessian error for a partition of unity

Only the functions on the compactly supported pieces are differentiated
twice. The comparison function enters the error terms through its first jet.
-/

open Filter Set
open scoped BigOperators Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Diagonal Hessian for scalar multiplication of two functions. -/
theorem hessian_mul_apply {f g : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : V) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x v v =
      f x * fderiv ℝ (fderiv ℝ g) x v v + g x * fderiv ℝ (fderiv ℝ f) x v v +
        2 * fderiv ℝ f x v * fderiv ℝ g x v := by
  have hf₁ : ContDiffAt ℝ 1 f x := hf.of_le (by norm_num)
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by norm_num)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hD : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hf₁.eventually (by simp), hg₁.eventually (by simp)] with z hz hz'
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.mul
      (hz'.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h₁ := (hf₁.differentiableAt (by simp)).hasFDerivAt.smul hg'.hasFDerivAt
  have h₂ := (hg₁.differentiableAt (by simp)).hasFDerivAt.smul hf'.hasFDerivAt
  rw [hD.fderiv_eq]
  have h := h₁.add h₂
  change fderiv ℝ (f • fderiv ℝ g + g • fderiv ℝ f) x v v = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Finite sums commute with the diagonal Hessian. -/
theorem hessian_finset_sum_apply {ι : Type*} (s : Finset ι) {f : ι → V → ℝ}
    {x : V} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) (v : V) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, f i y)) x v v =
      ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) x v v := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (f i) y := by
    rw [eventually_all_finset]
    intro i hi
    have h : ContDiffAt ℝ 1 (f i) x := (hf i hi).of_le (by norm_num)
    exact (h.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)
  have hsum : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ s, fderiv ℝ (f i) y := by
    filter_upwards [he] with y hy
    exact (HasFDerivAt.fun_sum (fun i hi => (hy i hi).hasFDerivAt)).fderiv
  have hd (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (fderiv ℝ (f i)) x :=
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [hsum.fderiv_eq, (HasFDerivAt.fun_sum (fun i hi => (hd i hi).hasFDerivAt)).fderiv]
  simp only [sum_apply]

/-- The diagonal Hessian after gluing is the convex combination of the
piecewise Hessians plus the two errors from the partition derivatives. -/
theorem hessian_partition_apply {ι : Type*} (s : Finset ι) {ψ g : ι → V → ℝ}
    {x : V} (hψ : ∀ i ∈ s, ContDiffAt ℝ 2 (ψ i) x)
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x)
    (hunit : (fun y => ∑ i ∈ s, ψ i y) =ᶠ[𝓝 x] fun _ => 1)
    (f : V → ℝ) (v : V) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, ψ i y * g i y)) x v v =
      ∑ i ∈ s, (ψ i x * fderiv ℝ (fderiv ℝ (g i)) x v v +
        2 * fderiv ℝ (ψ i) x v * (fderiv ℝ (g i) x - fderiv ℝ f x) v +
        (g i x - f x) * fderiv ℝ (fderiv ℝ (ψ i)) x v v) := by
  have h₁ : ∑ i ∈ s, fderiv ℝ (ψ i) x v = 0 := by
    have hh := HasFDerivAt.fun_sum (fun i hi =>
      ((hψ i hi).differentiableAt (by norm_num)).hasFDerivAt)
    have hze := congrArg (fun A : V →L[ℝ] ℝ => A v) (hh.fderiv.symm.trans hunit.fderiv_eq)
    simpa only [sum_apply, fderiv_const_apply, zero_apply] using hze
  have h₂ : ∑ i ∈ s, fderiv ℝ (fderiv ℝ (ψ i)) x v v = 0 := by
    have he := hunit.fderiv (𝕜 := ℝ)
    rw [← hessian_finset_sum_apply s hψ v, he.fderiv_eq]
    have heq : fderiv ℝ (fun _ : V => (1 : ℝ)) = 0 := funext fun _ => fderiv_const_apply _
    rw [heq, fderiv_zero]
    rfl
  rw [hessian_finset_sum_apply s (fun i hi => (hψ i hi).mul (hg i hi)) v]
  have he (i : ι) (hi : i ∈ s) := hessian_mul_apply (hψ i hi) (hg i hi) v
  calc
    _ = ∑ i ∈ s, ((ψ i x * fderiv ℝ (fderiv ℝ (g i)) x v v +
        2 * fderiv ℝ (ψ i) x v * (fderiv ℝ (g i) x - fderiv ℝ f x) v +
        (g i x - f x) * fderiv ℝ (fderiv ℝ (ψ i)) x v v) +
        (2 * fderiv ℝ f x v * fderiv ℝ (ψ i) x v +
          f x * fderiv ℝ (fderiv ℝ (ψ i)) x v v)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he i hi, sub_apply]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun i =>
        2 * fderiv ℝ f x v * fderiv ℝ (ψ i) x v),
        ← Finset.mul_sum, ← Finset.mul_sum, h₁, h₂, mul_zero, mul_zero, add_zero, add_zero]

end FatSingularSets
