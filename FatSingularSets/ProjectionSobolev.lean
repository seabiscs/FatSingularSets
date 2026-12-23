module

public import FatSingularSets.ProjectionLift
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Sobolev lifting by the first-three-coordinate projection

The product distributional identity follows from Fubini in the first factor
and integration by parts in the remaining directions.
-/

open Set Filter MeasureTheory Metric
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

section Product

variable {E D Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [MeasureSpace D] [BorelSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

variable [Measure.IsAddHaarMeasure (volume : Measure E)]
  [Measure.IsAddHaarMeasure (volume : Measure D)]

omit [BorelSpace E] [BorelSpace D] [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem lift_memLp {p : ℝ≥0∞} {U : Set E} {W : Set D} [IsFiniteMeasure (volume.restrict W)]
    {f : E → Y} (hf : MemLp f p (volume.restrict U)) :
    MemLp (fun z : E × D => f z.1) p (volume.restrict (U ×ˢ W)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.comp_fst (volume.restrict W)

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ D] [MeasureSpace D] [BorelSpace D] in
private theorem sliceLeft_test {U : Set E} {W : Set D} {φ : E × D → ℝ}
    (hφ : SmoothCompactlySupportedIn (U ×ˢ W) φ) (y : D) :
    SmoothCompactlySupportedIn U (fun x => φ (x,y)) := by
  let e := fun x : E => (x,y)
  have hec : ContDiff ℝ (↑(⊤ : ℕ∞)) e := contDiff_id.prodMk contDiff_const
  have hei : Isometry e := Isometry.of_dist_eq fun a b => by simp [e, Prod.dist_eq]
  refine ⟨hφ.1.comp hec, hφ.2.1.comp_isClosedEmbedding hei.isClosedEmbedding, ?_⟩
  intro x hx
  exact (hφ.2.2 (tsupport_comp_subset_preimage (f := e) φ hec.continuous hx)).1

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ D]
  [MeasureSpace D] [BorelSpace D] in
private theorem fderiv_sliceLeft {φ : E × D → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (x a : E) (y : D) :
    fderiv ℝ (fun z => φ (z,y)) x a = fderiv ℝ φ (x,y) (a,0) := by
  let e := fun z : E => (z,y)
  have he : HasFDerivAt e (ContinuousLinearMap.inl ℝ E D) x := by
    have h := (ContinuousLinearMap.inl ℝ E D).hasFDerivAt (x := x)
    exact (h.add_const (0,y)).congr_of_eventuallyEq (.of_forall fun z => by simp [e])
  have hd := ((hφ.differentiable (by simp)) (x,y)).hasFDerivAt.comp x he
  have hd' := hd.congr_of_eventuallyEq
    (show (fun z => φ (z,y)) =ᶠ[𝓝 x] _ by exact .of_forall fun _ => rfl)
  rw [hd'.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
private theorem integral_fderiv_sliceRight_eq_zero {φ : E × D → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) (x : E) (b : D) :
    (∫ y : D, fderiv ℝ φ (x,y) (0,b)) = 0 := by
  let e := fun y : D => (x,y)
  let ψ := φ ∘ e
  have hec : ContDiff ℝ (↑(⊤ : ℕ∞)) e := contDiff_const.prodMk contDiff_id
  have hei : Isometry e := Isometry.of_dist_eq fun a b => by simp [e, Prod.dist_eq]
  have hψ := hφ.comp hec
  have hψc := hc.comp_isClosedEmbedding hei.isClosedEmbedding
  have hψ₀ : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have hdψ (y : D) : fderiv ℝ ψ y b = fderiv ℝ φ (x,y) (0,b) := by
    have he : HasFDerivAt e (ContinuousLinearMap.inr ℝ E D) y := by
      have h := (ContinuousLinearMap.inr ℝ E D).hasFDerivAt (x := y)
      exact (h.const_add (x,0)).congr_of_eventuallyEq (.of_forall fun z => by simp [e])
    have hh := ((hφ.differentiable hψ₀) (x,y)).hasFDerivAt.comp y he
    change (fderiv ℝ (φ ∘ e) y) b = _
    rw [hh.fderiv]
    rfl
  simp_rw [← hdψ]
  have hInt : Integrable (fun y => fderiv ℝ ψ y b) :=
    ((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp
      (hψ.continuous_fderiv hψ₀)).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ b)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : D => (1 : ℝ)) (g := ψ) (v := b)
      (by simp) (by simpa only [one_mul] using hInt)
      (by simpa only [one_mul] using hψ.continuous.integrable_of_hasCompactSupport hψc)
      (fun _ _ => differentiableAt_const _) (fun y _ => hψ.differentiable hψ₀ y)
  simpa using h

/-- Weak differentiation of a map on the first factor commutes with pulling
it back to a product of finite-volume domains. -/
theorem HasW1pGradient.prod_fst {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Set E} {W : Set D}
    [IsFiniteMeasure (volume.restrict U)] [IsFiniteMeasure (volume.restrict W)]
    {u : E → Y} {G : E → E →L[ℝ] Y} (h : HasW1pGradient p U u G) :
    HasW1pGradient p (U ×ˢ W) (fun z : E × D => u z.1)
      (fun z => (G z.1).comp (ContinuousLinearMap.fst ℝ E D)) := by
  let u' : E × D → Y := fun z => u z.1
  let pro := ContinuousLinearMap.fst ℝ E D
  let G' : E × D → (E × D →L[ℝ] Y) := fun z => (G z.1).comp pro
  let C := (ContinuousLinearMap.compL ℝ (E × D) E Y).flip pro
  have hu : MemLp u' p (volume.restrict (U ×ˢ W)) := lift_memLp h.1
  have hG : MemLp G' p (volume.restrict (U ×ˢ W)) := C.comp_memLp' (lift_memLp h.2.1)
  have hmeasure : (volume : Measure (E × D)).restrict (U ×ˢ W) =
      (volume.restrict U).prod (volume.restrict W) := by rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let : IsFiniteMeasure ((volume : Measure (E × D)).restrict (U ×ˢ W)) := by
    rw [hmeasure]
    infer_instance
  have hui : IntegrableOn u' (U ×ˢ W) := hu.integrable hp
  have hGi : IntegrableOn G' (U ×ˢ W) := hG.integrable hp
  have hul : LocallyIntegrableOn u' (U ×ˢ W) := hui.locallyIntegrableOn
  have hgl : LocallyIntegrableOn G' (U ×ˢ W) := hGi.locallyIntegrableOn
  refine ⟨hu, hG, hul, hgl, ?_⟩
  intro φ hφ v
  have hφ₀ : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have test (s : E × D) : Integrable (fun z => fderiv ℝ φ z s • u' z) := by
    refine integrable_test_smul hul ((ContinuousLinearMap.apply ℝ ℝ s).continuous.comp
      (hφ.1.continuous_fderiv hφ₀)) (hφ.2.1.fderiv_apply ℝ s) ?_
    exact (tsupport_fderiv_apply_subset ℝ s).trans hφ.2.2
  have hg (s : E × D) : Integrable (fun z => φ z • G' z s) :=
    integrable_test_smul ((ContinuousLinearMap.apply ℝ Y s).locallyIntegrableOn_comp hgl)
      hφ.1.continuous hφ.2.1 hφ.2.2
  have hleft : (∫ z, φ z • G' z v) = -(∫ z, fderiv ℝ φ z (v.1,0) • u' z) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (hg v), integral_prod_symm _ (test (v.1,0)), ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      have hh := h.2.2.2.2 (fun z => φ (z,y)) (sliceLeft_test hφ y) v.1
      simp_rw [fderiv_sliceLeft hφ.1] at hh
      exact hh
  have hright : (∫ z, fderiv ℝ φ z (0,v.2) • u' z) = 0 := by
    calc
      _ = ∫ x : E, (0 : Y) := by
        rw [Measure.volume_eq_prod, integral_prod _ (test (0,v.2))]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change (∫ y : D, fderiv ℝ φ (x,y) (0,v.2) • u x) = 0
          rw [integral_smul_const, integral_fderiv_sliceRight_eq_zero hφ.1 hφ.2.1, zero_smul]
      _ = _ := integral_zero _ _
  have heq (z : E × D) : fderiv ℝ φ z v • u' z =
      fderiv ℝ φ z (v.1,0) • u' z + fderiv ℝ φ z (0,v.2) • u' z := by
    have hv : (v.1, (0 : D)) + ((0 : E), v.2) = v := by ext <;> simp
    rw [← add_smul, ← map_add, hv]
  calc
    (∫ z, φ z • G' z v) = -(∫ z, fderiv ℝ φ z (v.1,0) • u' z) := hleft
    _ = -(∫ z, fderiv ℝ φ z v • u' z) := by
      simp_rw [heq]
      rw [integral_add (test (v.1,0)) (test (0,v.2)), hright, add_zero]

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem HasW1pGradient.postcompose_linear {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {p : ℝ≥0∞} {U : Set E} {u : E → Y} {G : E → E →L[ℝ] Y}
    (h : HasW1pGradient p U u G) (A : Y →L[ℝ] Z) :
    HasW1pGradient p U (A ∘ u) (fun x => A.comp (G x)) := by
  refine ⟨A.comp_memLp' h.1, ?_, h.2.2.clm_comp A⟩
  exact (ContinuousLinearMap.compL ℝ E Y Z A).comp_memLp' h.2.1

/-- Pulling a function back to a product of finite-volume domains preserves
two successive Sobolev derivatives. -/
theorem MemW2p.prod_fst {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Set E} {W : Set D}
    [IsFiniteMeasure (volume.restrict U)] [IsFiniteMeasure (volume.restrict W)]
    {u : E → Y} (h : MemW2p p U u) : MemW2p p (U ×ˢ W) (fun z : E × D => u z.1) := by
  obtain ⟨G, H, hu, hg⟩ := h
  let pro := ContinuousLinearMap.fst ℝ E D
  let C := (ContinuousLinearMap.compL ℝ (E × D) E Y).flip pro
  exact ⟨_, _, hu.prod_fst hp, (hg.prod_fst (D := D) (W := W) hp).postcompose_linear C⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [CompleteSpace Y]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure D)] in
/-- A volume-preserving linear equivalence preserves the weak derivative
identity with both test functions and coefficients pulled back. -/
theorem HasW1pGradient.comp_linear_measurePreserving {p : ℝ≥0∞} (hp : 1 ≤ p)
    (e : D ≃L[ℝ] E) (he : MeasurePreserving e) {U : Set E}
    [IsFiniteMeasure (volume.restrict U)] {u : E → Y} {G : E → E →L[ℝ] Y}
    (h : HasW1pGradient p U u G) : HasW1pGradient p (e ⁻¹' U) (u ∘ e)
      (fun z => (G (e z)).comp e.toContinuousLinearMap) := by
  let C := (ContinuousLinearMap.compL ℝ D E Y).flip e.toContinuousLinearMap
  have hl : MeasurePreserving e (volume.restrict (e ⁻¹' U)) (volume.restrict U) := by
    refine ⟨he.measurable, ?_⟩
    have hmap := e.toHomeomorph.measurableEmbedding.restrict_map (volume : Measure D) U
    change (Measure.map e volume).restrict U = _ at hmap
    rw [he.map_eq] at hmap
    exact hmap.symm
  let : IsFiniteMeasure (volume.restrict (e ⁻¹' U)) := by
    constructor
    have hvol := congrArg (fun μ : Measure E => μ Set.univ) hl.map_eq
    rw [Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ] at hvol
    rw [hvol]
    exact measure_lt_top _ _
  have hu := h.1.comp_measurePreserving hl
  have hG := (C.comp_memLp' h.2.1).comp_measurePreserving hl
  have hui : IntegrableOn (u ∘ e) (e ⁻¹' U) := hu.integrable hp
  have hGi : IntegrableOn (fun z => (G (e z)).comp e.toContinuousLinearMap) (e ⁻¹' U) := hG.integrable hp
  refine ⟨hu, hG, hui.locallyIntegrableOn, hGi.locallyIntegrableOn, ?_⟩
  intro φ hφ v
  let ψ := φ ∘ e.symm
  have hψ : SmoothCompactlySupportedIn U ψ := by
    refine ⟨hφ.1.comp e.symm.contDiff, hφ.2.1.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding, ?_⟩
    intro x hx
    have hmem := tsupport_comp_subset_preimage (f := e.symm) φ e.symm.continuous hx
    simpa only [mem_preimage, e.apply_symm_apply] using hφ.2.2 hmem
  have hdf (z : D) : fderiv ℝ ψ (e z) (e v) = fderiv ℝ φ z v := by
    have hd := ((hφ.1.differentiable (by simp)) (e.symm (e z))).hasFDerivAt.comp (e z)
      e.symm.toContinuousLinearMap.hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply, e.symm_apply_apply]
  calc
    (∫ z, φ z • ((G (e z)).comp e.toContinuousLinearMap) v) = (∫ x, ψ x • G x (e v)) := by
      simpa only [ψ, Function.comp_apply, e.symm_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe] using
        he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ψ x • G x (e v))
    _ = -(∫ x, fderiv ℝ ψ x (e v) • u x) := h.2.2.2.2 ψ hψ (e v)
    _ = -(∫ z, fderiv ℝ φ z v • (u ∘ e) z) := by
      simpa only [Function.comp_apply, hdf] using congrArg Neg.neg
        (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => fderiv ℝ ψ x (e v) • u x)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure D)] in
/-- Volume-preserving linear changes of variables preserve two weak derivatives. -/
theorem MemW2p.comp_linear_measurePreserving {p : ℝ≥0∞} (hp : 1 ≤ p)
    (e : D ≃L[ℝ] E) (he : MeasurePreserving e) {U : Set E}
    [IsFiniteMeasure (volume.restrict U)] {u : E → Y} (h : MemW2p p U u) :
    MemW2p p (e ⁻¹' U) (u ∘ e) := by
  obtain ⟨G, H, hu, hg⟩ := h
  let C := (ContinuousLinearMap.compL ℝ D E Y).flip e.toContinuousLinearMap
  exact ⟨_, _, hu.comp_linear_measurePreserving hp e he,
    (hg.comp_linear_measurePreserving hp e he).postcompose_linear C⟩

end Product

private noncomputable def projectionProductEquiv {n : ℕ} (hn : 3 ≤ n) :
    Euclidean n ≃L[ℝ] (Euclidean 3 × Euclidean (n - 3)) :=
  (splitEuclideanAtThree hn).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euclidean 3) (Euclidean (n - 3)))

private theorem projectionProductEquiv_fst {n : ℕ} (hn : 3 ≤ n) (x : Euclidean n) :
    (projectionProductEquiv hn x).1 = firstThree hn x := by
  rw [← firstThreeCLM_apply]
  rfl

private theorem measurePreserving_projectionProductEquiv {n : ℕ} (hn : 3 ≤ n) :
    MeasurePreserving (projectionProductEquiv hn) :=
  (WithLp.volume_preserving_ofLp (Euclidean 3) (Euclidean (n - 3))).comp
    (splitEuclideanAtThree hn).measurePreserving

/-- Restriction to a smaller Sobolev domain preserves both supplied weak
derivatives. -/
theorem MemW2p.mono_domain {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {p : ℝ≥0∞} {U V : Set E} {u : E → Y}
    (h : MemW2p p U u) (hV : V ⊆ U) : MemW2p p V u := by
  obtain ⟨G, H, hu, hg⟩ := h
  have hμ : (volume : Measure E).restrict V ≤ volume.restrict U := Measure.restrict_mono hV le_rfl
  exact ⟨G, H, ⟨hu.1.mono_measure hμ, hu.2.1.mono_measure hμ, hu.2.2.mono hV⟩,
    ⟨hg.1.mono_measure hμ, hg.2.1.mono_measure hμ, hg.2.2.mono hV⟩⟩

/-- The first-three-coordinate projection preserves `W²ᵖ` on balls. -/
theorem memW2p_comp_firstThree_ball {n : ℕ} (hn : 3 ≤ n) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R : ℝ} {u : Euclidean 3 → Y} (hu : MemW2p p (ball 0 R) u) :
    MemW2p p (ball (0 : Euclidean n) R) (u ∘ firstThree hn) := by
  let U := ball (0 : Euclidean 3) R
  let W := ball (0 : Euclidean (n - 3)) R
  let e := projectionProductEquiv hn
  let : IsFiniteMeasure ((volume : Measure (Euclidean 3)).restrict U) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top
  let : IsFiniteMeasure ((volume : Measure (Euclidean (n - 3))).restrict W) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top
  let : IsFiniteMeasure ((volume : Measure (Euclidean 3 × Euclidean (n - 3))).restrict (U ×ˢ W)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  have hprod := hu.prod_fst (D := Euclidean (n - 3)) (W := W) hp
  have h := hprod.comp_linear_measurePreserving hp e (measurePreserving_projectionProductEquiv hn)
  have hsub : ball (0 : Euclidean n) R ⊆ e ⁻¹' (U ×ˢ W) := by
    intro x hx
    have hx' := mem_ball_zero_iff.mp hx
    have hE := (splitEuclideanAtThree hn).norm_map x
    exact ⟨mem_ball_zero_iff.mpr ((WithLp.norm_fst_le _ _).trans_lt (hE ▸ hx')),
      mem_ball_zero_iff.mpr ((WithLp.norm_snd_le _ _).trans_lt (hE ▸ hx'))⟩
  have hfun : (fun z : Euclidean 3 × Euclidean (n - 3) => u z.1) ∘ e = u ∘ firstThree hn := by
    funext x
    exact congrArg u (projectionProductEquiv_fst hn x)
  rw [← hfun]
  exact h.mono_domain hsub

end FatSingularSets
