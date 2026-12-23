module

public import FatSingularSets.ProductHausdorff
public import FatSingularSets.Variational
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

/-! Pointwise regularity under the exact domain projection in Theorem 1.1. -/

open Metric Set Filter
open scoped ContDiff NNReal Topology

namespace FatSingularSets

/-- Linear form of the projection to the first three coordinates. -/
noncomputable def firstThreeCLM {n : ℕ} (hn : 3 ≤ n) : Euclidean n →L[ℝ] Euclidean 3 :=
  (WithLp.fstL 2 ℝ (Euclidean 3) (Euclidean (n - 3))).comp
    (splitEuclideanAtThree hn).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem firstThreeCLM_apply {n : ℕ} (hn : 3 ≤ n) (x : Euclidean n) :
    firstThreeCLM hn x = firstThree hn x :=
  PiLp.ext (splitEuclideanAtThree_fst_apply hn x)

/-- Linear section of the first three coordinates. -/
noncomputable def firstThreeSection {n : ℕ} (hn : 3 ≤ n) : Euclidean 3 →L[ℝ] Euclidean n :=
  let I : Euclidean 3 →ₗ[ℝ] WithLp 2 (Euclidean 3 × Euclidean (n - 3)) := {
    toFun := fun z => WithLp.toLp 2 (z, 0)
    map_add' := by intro x y; apply WithLp.ofLp_injective 2; exact Prod.ext rfl (zero_add _).symm
    map_smul' := by intro a x; apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_zero _).symm }
  (splitEuclideanAtThree hn).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    I.toContinuousLinearMap

@[simp] theorem firstThreeCLM_section {n : ℕ} (hn : 3 ≤ n) (z : Euclidean 3) :
    firstThreeCLM hn (firstThreeSection hn z) = z := by
  change (splitEuclideanAtThree hn ((splitEuclideanAtThree hn).symm
    (WithLp.toLp 2 (z, 0)))).fst = z
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem norm_firstThree_le {n : ℕ} (hn : 3 ≤ n) (x : Euclidean n) :
    ‖firstThree hn x‖ ≤ ‖x‖ := by
  rw [← firstThreeCLM_apply]
  change ‖(splitEuclideanAtThree hn x).fst‖ ≤ ‖x‖
  exact (WithLp.norm_fst_le (Euclidean 3) (splitEuclideanAtThree hn x)).trans_eq
    ((splitEuclideanAtThree hn).norm_map x)

theorem lipschitzWith_firstThree {n : ℕ} (hn : 3 ≤ n) : LipschitzWith 1 (firstThree hn) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, ← firstThreeCLM_apply,
    ← map_sub] using norm_firstThree_le hn (x - y)

theorem firstThree_mapsTo_closedBall {n : ℕ} (hn : 3 ≤ n) (R : ℝ) :
    MapsTo (firstThree hn) (closedBall 0 R) (closedBall 0 R) :=
  fun x hx => mem_closedBall_zero_iff.mpr ((norm_firstThree_le hn x).trans
    (mem_closedBall_zero_iff.mp hx))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pullback by the coordinate projection has exactly the same differentiability
at a point as the original function at the projected point. -/
theorem differentiableAt_comp_firstThree_iff {n : ℕ} (hn : 3 ≤ n) {u : Euclidean 3 → Y}
    {x : Euclidean n} :
    DifferentiableAt ℝ (u ∘ firstThree hn) x ↔ DifferentiableAt ℝ u (firstThree hn x) := by
  let z := firstThree hn x
  let σ : Euclidean 3 → Euclidean n := fun y => x + firstThreeSection hn (y - z)
  have hσ : DifferentiableAt ℝ σ z := by
    exact (differentiableAt_const (𝕜 := ℝ) (c := x)).add
      ((firstThreeSection hn).differentiableAt.comp z (differentiableAt_id.sub_const z))
  have hσz : σ z = x := by simp [σ]
  have hleft : (u ∘ firstThree hn) ∘ σ = u := by
    funext y
    change u (firstThree hn (x + firstThreeSection hn (y - z))) = u y
    rw [← firstThreeCLM_apply, map_add, firstThreeCLM_section,
      firstThreeCLM_apply, show firstThree hn x = z from rfl, add_sub_cancel]
  constructor
  · intro hu
    rw [← hleft]
    exact (hσz.symm ▸ hu).comp z hσ
  · intro hu
    simpa only [firstThreeCLM_apply] using
      hu.comp x (firstThreeCLM hn).differentiableAt

/-- Smoothness off the cylinder and the same Hölder bound on the larger
closed ball transfer to the pullback. -/
theorem contDiffOn_comp_firstThree {n : ℕ} (hn : 3 ≤ n) {u : Euclidean 3 → Y}
    {C : Set (Euclidean 3)} (hu : ContDiffOn ℝ (↑(⊤ : ℕ∞)) u Cᶜ) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (u ∘ firstThree hn) ((firstThree hn) ⁻¹' C)ᶜ := by
  have hm : MapsTo (firstThreeCLM hn) ((firstThree hn) ⁻¹' C)ᶜ Cᶜ :=
    fun z hz => by rw [firstThreeCLM_apply]; exact hz
  simpa only [Function.comp_def, firstThreeCLM_apply] using
    hu.comp (firstThreeCLM hn).contDiff.contDiffOn hm

omit [NormedSpace ℝ Y] in
set_option maxHeartbeats 400000 in
theorem holderOnWith_comp_firstThree {n : ℕ} (hn : 3 ≤ n) {u : Euclidean 3 → Y}
    {C α : ℝ≥0} {R : ℝ} (hu : HolderOnWith C α u (closedBall 0 R)) :
    HolderOnWith C α (u ∘ firstThree hn) (closedBall 0 R) := by
  intro x hx y hy
  have h := hu (firstThree hn x) (firstThree_mapsTo_closedBall hn R hx)
    (firstThree hn y) (firstThree_mapsTo_closedBall hn R hy)
  have hdist := (lipschitzWith_firstThree hn).edist_le_mul x y
  rw [ENNReal.coe_one, one_mul] at hdist
  exact h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hdist α.coe_nonneg))


theorem norm_firstThreeSection {n : ℕ} (hn : 3 ≤ n) (z : Euclidean 3) :
    ‖firstThreeSection hn z‖ = ‖z‖ := by
  change ‖(splitEuclideanAtThree hn).symm (WithLp.toLp 2 (z, 0))‖ = ‖z‖
  rw [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_fst]

/-- Pulling a derivative back along the first three coordinates preserves
its operator norm since the section is isometric. -/
theorem norm_comp_firstThreeCLM {n : ℕ} (hn : 3 ≤ n) (A : Euclidean 3 →L[ℝ] Y) :
    ‖A.comp (firstThreeCLM hn)‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro x
    change ‖A (firstThreeCLM hn x)‖ ≤ ‖A‖ * ‖x‖
    rw [firstThreeCLM_apply]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_firstThree_le hn x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    have h := (A.comp (firstThreeCLM hn)).le_opNorm (firstThreeSection hn z)
    simpa only [ContinuousLinearMap.comp_apply, firstThreeCLM_section, norm_firstThreeSection] using h

/-- Operator norm growth transfers without losses to the pullback. -/
theorem norm_fderiv_comp_firstThree {n : ℕ} (hn : 3 ≤ n) {u : Euclidean 3 → Y}
    {x : Euclidean n} (hu : DifferentiableAt ℝ u (firstThree hn x)) :
    ‖fderiv ℝ (u ∘ firstThree hn) x‖ = ‖fderiv ℝ u (firstThree hn x)‖ := by
  have hud : DifferentiableAt ℝ u (firstThreeCLM hn x) := by simpa only [firstThreeCLM_apply]
  have h := hud.hasFDerivAt.comp x (firstThreeCLM hn).hasFDerivAt
  have heq : u ∘ firstThreeCLM hn = u ∘ firstThree hn := by
    funext y
    simp only [Function.comp_apply, firstThreeCLM_apply]
  rw [← heq, h.fderiv, norm_comp_firstThreeCLM, firstThreeCLM_apply]

theorem tendsto_norm_fderiv_comp_firstThree {n : ℕ} (hn : 3 ≤ n) {u : Euclidean 3 → Y}
    {C : Set (Euclidean 3)} {Ω : Set (Euclidean n)} {x : Euclidean n}
    (hu : ∀ y ∈ Cᶜ, DifferentiableAt ℝ u y)
    (hblow : Tendsto (fun y => ‖fderiv ℝ u y‖) (𝓝[Cᶜ] (firstThree hn x)) atTop) :
    Tendsto (fun y => ‖fderiv ℝ (u ∘ firstThree hn) y‖)
      (𝓝[Ω \ ((firstThree hn) ⁻¹' C)] x) atTop := by
  have hproj : Continuous (firstThree hn) := (lipschitzWith_firstThree hn).continuous
  have htend : Tendsto (firstThree hn) (𝓝[Ω \ ((firstThree hn) ⁻¹' C)] x)
      (𝓝[Cᶜ] (firstThree hn x)) :=
    hproj.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun z hz => hz.2)
  apply (hblow.comp htend).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ∈ Ω \ ((firstThree hn) ⁻¹' C) at hz
  exact (norm_fderiv_comp_firstThree hn (hu _ hz.2)).symm

end FatSingularSets

namespace FatSingularSets

open MeasureTheory

/-- A set with Hausdorff dimension below the ambient dimension is
Lebesgue null. -/
theorem volume_eq_zero_of_dimH_lt {n : ℕ} {S : Set (Euclidean n)}
    (hd : dimH S < n) : volume S = 0 := by
  have hH : (μH[(n : ℝ)] : Measure (Euclidean n)).IsAddHaarMeasure := by
    simpa only [finrank_euclideanSpace_fin] using
      (inferInstance : (μH[(Module.finrank ℝ (Euclidean n) : ℝ)] : Measure (Euclidean n)).IsAddHaarMeasure)
  obtain hf := Measure.isAddLeftInvariant_eq_smul (volume : Measure (Euclidean n)) μH[(n : ℝ)]
  have hn : μH[(n : ℝ)] S = 0 := by
    change μH[((n : ℝ≥0) : ℝ)] S = 0
    exact hausdorffMeasure_of_dimH_lt (by exact_mod_cast hd)
  rw [hf, Measure.smul_apply, hn, smul_zero]

end FatSingularSets
