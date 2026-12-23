module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Local Hölder derivatives

The exponent and the neighborhood may shrink from one derivative to the next.
Only finitely many directional derivatives are needed at any fixed order.
-/

open Filter Metric Set
open scoped ContDiff Topology

namespace FatSingularSets

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f g : E → Y} {x : E} {k : ℕ}

def LocalHolder (f : E → Y) (x : E) : Prop :=
  ContinuousAt f x ∧ ∃ U ∈ 𝓝 x, ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
    ∀ y ∈ U, ∀ z ∈ U, dist (f y) (f z) ≤ C * dist y z ^ β

def HolderDerivatives : ℕ → (E → Y) → E → Prop
  | 0, f, x => LocalHolder f x
  | k + 1, f, x => ContDiffAt ℝ 1 f x ∧
      ∀ d : E, HolderDerivatives k (fun y => fderiv ℝ f y d) x

theorem LocalHolder.of_one (hf : ContDiffAt ℝ 1 f x) : LocalHolder f x := by
  obtain ⟨K, U, hu, h⟩ := hf.exists_lipschitzOnWith
  exact ⟨hf.continuousAt, U, hu, 1, K, one_pos, K.coe_nonneg, fun y hy z hz => by
    rw [Real.rpow_one]; exact h.dist_le_mul y hy z hz⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
theorem LocalHolder.pair {h : E → Z} (hf : LocalHolder f x) (hh : LocalHolder h x) :
    LocalHolder (fun y => (f y, h y)) x := by
  obtain ⟨hfc, U, hU, β, C, hβ, hC, h₁⟩ := hf
  obtain ⟨hhc, V, hV, γ, D, hγ, hD, h₂⟩ := hh
  refine ⟨hfc.prodMk_nhds hhc, U ∩ V ∩ ball x (1/2), inter_mem (inter_mem hU hV)
    (ball_mem_nhds _ (by norm_num)), min β γ, max C D, lt_min hβ hγ,
    hC.trans (le_max_left _ _), ?_⟩
  rintro y ⟨⟨hy, hy'⟩, hyb⟩ z ⟨⟨hz, hz'⟩, hzb⟩
  have hd : dist y z ≤ 1 := (dist_triangle_right y z x).trans
    (by linarith [mem_ball.mp hyb, mem_ball.mp hzb])
  rw [Prod.dist_eq]
  exact max_le ((h₁ y hy z hz).trans (mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (lt_min hβ hγ).le (min_le_left _ _)) (by positivity) (hC.trans (le_max_left _ _))))
    ((h₂ y hy' z hz').trans (mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd (lt_min hβ hγ).le (min_le_right _ _)) (by positivity) (hD.trans (le_max_right _ _))))

omit [NormedSpace ℝ E] in
theorem LocalHolder.post {P : Y → Z} (hf : LocalHolder f x) (hP : ContDiffAt ℝ 1 P (f x)) :
    LocalHolder (P ∘ f) x := by
  obtain ⟨hfc, U, hU, β, C, hβ, hC, h₁⟩ := hf
  obtain ⟨K, V, hV, h⟩ := hP.exists_lipschitzOnWith
  refine ⟨hP.continuousAt.comp hfc, U ∩ f ⁻¹' V, inter_mem hU (hfc hV), β, K * C,
    hβ, by positivity, ?_⟩
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩
  rw [mul_assoc]
  exact (h.dist_le_mul _ hy' _ hz').trans (mul_le_mul_of_nonneg_left (h₁ y hy z hz) K.coe_nonneg)

namespace HolderDerivatives

theorem zero_iff : HolderDerivatives 0 f x ↔ LocalHolder f x := Iff.rfl

theorem succ_iff : HolderDerivatives (k + 1) f x ↔ ContDiffAt ℝ 1 f x ∧
    ∀ d : E, HolderDerivatives k (fun y => fderiv ℝ f y d) x := Iff.rfl

theorem congr (hf : HolderDerivatives k f x) (h : g =ᶠ[𝓝 x] f) :
    HolderDerivatives k g x := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨hc, U, hU, β, C, hβ, hC, hmod⟩ := zero_iff.mp hf
    refine zero_iff.mpr ⟨hc.congr h.symm, U ∩ {y | g y = f y}, inter_mem hU h, β, C, hβ, hC, ?_⟩
    rintro y ⟨hy, ey⟩ z ⟨hz, ez⟩
    rw [show g y = f y from ey, show g z = f z from ez]
    exact hmod _ hy _ hz
  | succ k ih =>
    obtain ⟨hc, hd⟩ := succ_iff.mp hf
    refine succ_iff.mpr ⟨hc.congr_of_eventuallyEq h, fun d => ih (hd d) ?_⟩
    exact h.fderiv.mono fun y hy => congrArg (fun D : E →L[ℝ] Y => D d) hy

theorem lower (hf : HolderDerivatives (k + 1) f x) : HolderDerivatives k f x := by
  induction k generalizing f with
  | zero => exact zero_iff.mpr (LocalHolder.of_one (succ_iff.mp hf).1)
  | succ k ih =>
    obtain ⟨hc, hd⟩ := succ_iff.mp hf
    exact succ_iff.mpr ⟨hc, fun d => ih (hd d)⟩

theorem of_smooth (hf : ContDiff ℝ ∞ f) : HolderDerivatives k f x := by
  induction k generalizing f with
  | zero => exact zero_iff.mpr (LocalHolder.of_one (hf.of_le (by simp)).contDiffAt)
  | succ k ih =>
    exact succ_iff.mpr ⟨(hf.of_le (by simp)).contDiffAt, fun d => ih
      ((ContinuousLinearMap.apply ℝ Y d).contDiff.comp (hf.fderiv_right (by simp)))⟩

theorem add (hf : HolderDerivatives k f x) (hg : HolderDerivatives k g x) :
    HolderDerivatives k (fun y => f y + g y) x := by
  induction k generalizing f g with
  | zero =>
    exact zero_iff.mpr (((zero_iff.mp hf).pair (zero_iff.mp hg)).post
      (P := fun p : Y × Y => p.1 + p.2) (contDiffAt_fst.add contDiffAt_snd))
  | succ k ih =>
    obtain ⟨cf, df⟩ := succ_iff.mp hf
    obtain ⟨cg, dg⟩ := succ_iff.mp hg
    refine succ_iff.mpr ⟨cf.add cg, fun d => (ih (df d) (dg d)).congr ?_⟩
    filter_upwards [cf.eventually (by simp), cg.eventually (by simp)] with y hy hz
    exact congrArg (fun D : E →L[ℝ] Y => D d)
      ((hy.differentiableAt (by simp)).hasFDerivAt.add
        (hz.differentiableAt (by simp)).hasFDerivAt).fderiv

theorem apply {A : E → Y →L[ℝ] Z}
    (hA : HolderDerivatives k A x) (hf : HolderDerivatives k f x) :
    HolderDerivatives k (fun y => A y (f y)) x := by
  induction k generalizing A f with
  | zero =>
    exact zero_iff.mpr (((zero_iff.mp hA).pair (zero_iff.mp hf)).post
      (P := fun p : (Y →L[ℝ] Z) × Y => p.1 p.2) (contDiffAt_fst.clm_apply contDiffAt_snd))
  | succ k ih =>
    obtain ⟨ca, da⟩ := succ_iff.mp hA
    obtain ⟨cf, df⟩ := succ_iff.mp hf
    refine succ_iff.mpr ⟨ca.clm_apply cf, fun d =>
      ((ih hA.lower (df d)).add (ih (da d) hf.lower)).congr ?_⟩
    filter_upwards [ca.eventually (by simp), cf.eventually (by simp)] with y hy hz
    exact congrArg (fun D : E →L[ℝ] Z => D d)
      ((hy.differentiableAt (by simp)).hasFDerivAt.clm_apply
        (hz.differentiableAt (by simp)).hasFDerivAt).fderiv

theorem post {P : Y → Z} (hf : HolderDerivatives k f x) (hP : ContDiff ℝ ∞ P) :
    HolderDerivatives k (P ∘ f) x := by
  induction k generalizing Z P with
  | zero => exact zero_iff.mpr ((zero_iff.mp hf).post (hP.of_le (by simp)).contDiffAt)
  | succ k ih =>
    obtain ⟨cf, df⟩ := succ_iff.mp hf
    refine succ_iff.mpr ⟨(hP.of_le (by simp)).contDiffAt.comp x cf, fun d =>
      ((ih hf.lower (hP.fderiv_right (m := ∞) (by simp))).apply (df d)).congr ?_⟩
    filter_upwards [cf.eventually (by simp)] with y hy
    rw [fderiv_comp _ (hP.differentiable (by simp) _) (hy.differentiableAt (by simp))]
    rfl

theorem sub (hf : HolderDerivatives k f x) (hg : HolderDerivatives k g x) :
    HolderDerivatives k (fun y => f y - g y) x := by
  simpa only [Function.comp_def, sub_eq_add_neg] using hf.add
    (hg.post (P := fun z => -z) contDiff_id.neg)

theorem finset_sum {ι : Type} {s : Finset ι} {v : ι → E → Y}
    (hv : ∀ i ∈ s, HolderDerivatives k (v i) x) :
    HolderDerivatives k (fun y => ∑ i ∈ s, v i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (of_smooth (k := k) (x := x) (f := fun _ => (0 : Y)) contDiff_const)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)))

theorem of_eval [FiniteDimensional ℝ E] {G : E → E →L[ℝ] Y}
    (h : ∀ d, HolderDerivatives k (fun y => G y d) x) :
    HolderDerivatives k G x := by
  let b := Module.finBasis ℝ E
  let c (i) := LinearMap.toContinuousLinearMap (b.coord i)
  let L (i) := ContinuousLinearMap.smulRightL ℝ E Y (c i)
  have heq : G = fun y => ∑ i, L i (G y (b i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro z
    rw [sum_apply]
    calc
      _ = G y (∑ i, b.repr z i • b i) := congrArg (G y) (b.sum_repr z).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]; rfl
  refine (finset_sum (s := Finset.univ) (v := fun i y => L i (G y (b i)))
    (fun i _ => (h (b i)).post (L i).contDiff)).congr ?_
  exact Filter.EventuallyEq.of_eq heq

theorem derivative [FiniteDimensional ℝ E] (hf : HolderDerivatives (k + 1) f x) :
    HolderDerivatives k (fderiv ℝ f) x :=
  of_eval (succ_iff.mp hf).2

theorem contDiffOn [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, HolderDerivatives k f x) : ContDiffOn ℝ k f Ω := by
  induction k generalizing Y with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun y hy => (zero_iff.mp (h y hy)).1.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun y hy => ((succ_iff.mp (h y hy)).1.differentiableAt
      (by simp)).differentiableWithinAt, by simp, ih (fun y hy => (h y hy).derivative)⟩

end HolderDerivatives
end FatSingularSets
