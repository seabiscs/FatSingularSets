module

public import FatSingularSets.ReverseHolder

@[expose] public section

/-!
# Directional second-derivative estimates
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace FatSingularSets

set_option maxHeartbeats 1000000 in
private theorem hasW12Gradient_const {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : Set X} (hU : IsOpen U) [IsFiniteMeasure ((volume : Measure X).restrict U)] (a : Y) :
    HasW1pGradient 2 U (fun _ : X => a) (0 : X → X →L[ℝ] Y) := by
  let f : X → Y := fun _ => a
  let μ : Measure X := volume.restrict U
  have hf : MemLp f 2 μ := memLp_const a
  have hD : MemLp (0 : X → X →L[ℝ] Y) 2 μ := by
    change MemLp (fun _ : X => (0 : X →L[ℝ] Y)) 2 μ
    exact memLp_const (μ := μ) (p := 2) (0 : X →L[ℝ] Y)
  have hw : ContDiffOn ℝ 1 f U := contDiffOn_const
  have hg : HasWeakFDerivOn U f (fderiv ℝ f) :=
    HasWeakFDerivOn.of_contDiffOn (E := X) (F := Y) hU hw
  have he : fderiv ℝ f = 0 := fderiv_const (𝕜 := ℝ) (E := X) a
  rw [he] at hg
  unfold HasW1pGradient
  exact And.intro hf (And.intro hD hg)

set_option maxHeartbeats 1000000 in
/-- The Caccioppoli test may subtract an arbitrary constant from the
translated difference. This preserves its gradient and permits cancellation
of an affine differential in the limit. -/
theorem IsLocalMinimizer.caccioppoli_shifted_difference {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (h : Euclidean n) (hshift : (· + h) '' closure U ⊆ Ω)
    {η : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η)
    {B : ℝ} (hB' : ∀ x, ‖fderiv ℝ η x‖ ≤ B) (a : Euclidean N) :
    (ν / 2) * (∫ x in U, ‖η x • gradientMatrix (translationDifference h G x)‖ ^ 2) ≤
      (2 * L ^ 2 / ν) * (‖gradientMatrixCLM n N‖ * B) ^ 2 *
        (∫ x in U, ‖translationDifference h u x - a‖ ^ 2) := by
  let μ : Measure (Euclidean n) := volume.restrict U
  let M := gradientMatrixCLM n N
  let Z (x : Euclidean n) := M (G x)
  let Z' (x : Euclidean n) := M (G (x + h))
  let v (x : Euclidean n) := translationDifference h u x - a
  let W (x : Euclidean n) := M ((fderiv ℝ η x).smulRight (v x))
  let K := cutoffDifferenceGradient η v (translationDifference h G)
  have hG : MemLp G 2 μ := ((hmin.1.2 _ hUc hUΩ).2).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hZ : MemLp Z 2 μ := hG.continuousLinearMap_comp M
  have hZ' : MemLp Z' 2 μ := by
    have hG' := (hmin.1.2 _ (hUc.image (continuous_id.add continuous_const)) hshift).2
    exact (memLp_comp_add_right_of_image hU h
      (hG'.mono_measure (Measure.restrict_mono (image_mono subset_closure) le_rfl))).continuousLinearMap_comp M
  have hdZ (x : Euclidean n) : Z' x - Z x = M (translationDifference h G x) := by
    exact (M.map_sub _ _).symm
  let D (x : Euclidean n) := Z' x - Z x
  have hD : MemLp D 2 μ := hZ'.sub hZ
  have : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict U) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top hUc.measure_lt_top.ne (measure_mono subset_closure))
  have hδ := hmin.1.translationDifference hU hUc hUΩ h hshift
  have ha := hasW12Gradient_const hU (-a)
  have hvK : HasW1pGradient 2 U v (translationDifference h G) := by
    have he : translationDifference h u + (fun _ => -a) = v := funext fun _ => (sub_eq_add_neg _ _).symm
    rw [← he, ← add_zero (translationDifference h G)]
    exact hδ.add ha
  have hv := hvK.1
  have htest := hvK.cutoffDifference_zero hU hη
  obtain ⟨C, hC⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  have hηD : MemLp (fun x => η x • D x) 2 μ :=
    hD.of_le_mul (hη.1.continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul]; gcongr; exact hC x)
  have hDη : Continuous (fderiv ℝ η) := hη.1.continuous_fderiv (by simp)
  let E := Euclidean n
  let Y := Euclidean N
  let A : (E →L[ℝ] ℝ) →L[ℝ] Y →L[ℝ] (E →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ E Y
  have hmeas : AEStronglyMeasurable W μ := M.continuous.comp_aestronglyMeasurable
    (A.aestronglyMeasurable_comp₂ hDη.aestronglyMeasurable hv.aestronglyMeasurable)
  have hWbound (x : Euclidean n) : ‖W x‖ ≤ (‖M‖ * B) * ‖v x‖ := by
    calc
      _ ≤ ‖M‖ * ‖(fderiv ℝ η x).smulRight (v x)‖ := M.le_opNorm _
      _ = ‖M‖ * (‖fderiv ℝ η x‖ * ‖v x‖) := by rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact hB' x
  have hW : MemLp W 2 μ := hv.of_le_mul hmeas (.of_forall hWbound)
  have hdf := hF.2.2.1.continuous_fderiv (by simp)
  have hQ : MemLp (fun x => fderiv ℝ F (Z' x) - fderiv ℝ F (Z x)) 2 μ :=
    hD.of_le_mul ((hdf.comp_aestronglyMeasurable hZ'.aestronglyMeasurable).sub
      (hdf.comp_aestronglyMeasurable hZ.aestronglyMeasurable))
      (.of_forall fun x => hF.norm_fderiv_sub_le (Z x) (Z' x))
  have hK (x : Euclidean n) : M (K x) = η x ^ 2 • D x + (2 * η x) • W x := by
    change M (η x ^ 2 • translationDifference h G x + (2 * η x) • (fderiv ℝ η x).smulRight (v x)) = _
    rw [map_add, map_smul, map_smul, ← hdZ]
  have hH : MemLp (fun x => η x ^ 2 • D x + (2 * η x) • W x) 2 μ := by
    simpa only [← hK] using htest.1.2.1.continuousLinearMap_comp M
  have hstat := hmin.stationary_flux_difference_on_W12Zero hF hΩ hU hUc hUΩ h hshift htest
  change (∫ x, (fderiv ℝ F (Z' x) - fderiv ℝ F (Z x)) (M (K x)) ∂μ) = 0 at hstat
  simp_rw [hK] at hstat
  have hCacc := caccioppoli_of_flux_difference_test hF hηD hW hQ hH hstat
  change (ν / 2) * (∫ x, ‖η x • M (translationDifference h G x)‖ ^ 2 ∂μ) ≤ _
  simp_rw [← hdZ]
  refine hCacc.trans ?_
  have hbound : (∫ x, ‖W x‖ ^ 2 ∂μ) ≤ (‖M‖ * B) ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (MemLp.integrable_norm_pow (p := 2) hW (by decide))
      ((MemLp.integrable_norm_pow (p := 2) hv (by decide)).const_mul _) (fun x => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hWbound x) _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by have := hF.1; positivity)

section DifferenceLimits

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Difference quotient in a fixed direction, with scalar parameter tending
to zero. -/
noncomputable def directionalQuotient (f : X → Y) (v : X) (t : ℝ) (x : X) : Y :=
  t⁻¹ • translationDifference (t • v) f x

omit [MeasureSpace X] [BorelSpace X] in
private theorem directionalQuotient_tendsto_of_contDiff {w : X → Y}
    (hw : ContDiff ℝ 1 w) (v : X) (x : X) :
    Tendsto (fun t => directionalQuotient w v t x) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ w x v)) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have he : x + (0 : ℝ) • v = x := by simp
  have hm : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • v) := by
    rw [he]
    exact (hw.differentiable (by norm_num) x).hasFDerivAt
  have h := (hm.comp_hasDerivAt (0 : ℝ) hl).tendsto_slope_zero_right
  simpa only [directionalQuotient, translationDifference, slope_def_module,
    Function.comp_apply, zero_add, he, sub_zero] using h

/-- On a finite-measure domain, the directional quotients of a smooth map
with bounded derivative converge strongly in L². -/
theorem tendsto_eLpNorm_directionalQuotient_of_contDiff [SecondCountableTopologyEither X Y]
    {w : X → Y}
    (hw : ContDiff ℝ 1 w) {B : ℝ≥0} (hB : ∀ x, ‖fderiv ℝ w x‖₊ ≤ B)
    (μ : Measure X) [IsFiniteMeasure μ] (v : X) :
    Tendsto (fun t => eLpNorm (fun x => directionalQuotient w v t x - fderiv ℝ w x v) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Q (t : ℝ) (x : X) := directionalQuotient w v t x - fderiv ℝ w x v
  let W (t : ℝ) (x : X) := ‖Q t x‖ₑ ^ (2 : ℝ)
  let c : ℝ≥0∞ := (ENNReal.ofReal (2 * B * ‖v‖)) ^ (2 : ℝ)
  have hLip := lipschitzWith_of_nnnorm_fderiv_le (hw.differentiable (by norm_num)) hB
  have hbound (t : ℝ) (x : X) : ‖directionalQuotient w v t x‖ ≤ (B : ℝ) * ‖v‖ := by
    by_cases ht : t = 0
    · simp only [ht, directionalQuotient, inv_zero, zero_smul, norm_zero]
      positivity
    have hL := hLip.norm_sub_le (x + t • v) x
    rw [add_sub_cancel_left, norm_smul] at hL
    rw [directionalQuotient, norm_smul, norm_inv]
    calc
      _ ≤ ‖t‖⁻¹ * ((B : ℝ) * (‖t‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr (norm_nonneg _))
      _ = (‖t‖⁻¹ * ‖t‖) * ((B : ℝ) * ‖v‖) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]
  have hQbound (t : ℝ) (x : X) : W t x ≤ c := by
    have hder : ‖fderiv ℝ w x v‖ ≤ (B : ℝ) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
    have hQ : ‖Q t x‖ ≤ 2 * (B : ℝ) * ‖v‖ := by
      exact (norm_sub_le _ _).trans (by linarith [hbound t x, hder])
    exact ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hQ)
      (by norm_num)
  have hQc (t : ℝ) : Continuous (Q t) := by
    refine ((hw.continuous.comp (continuous_id.add continuous_const)).sub hw.continuous
      |>.const_smul _).sub ?_
    exact (ContinuousLinearMap.apply ℝ Y v).continuous.comp (hw.continuous_fderiv (by norm_num))
  have hWm (t : ℝ) : Measurable (W t) :=
    (ENNReal.continuous_rpow_const.comp (hQc t).enorm).measurable
  have hWlim (x : X) : Tendsto (fun t => W t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (directionalQuotient_tendsto_of_contDiff hw v x).sub
      (tendsto_const_nhds (x := fderiv ℝ w x v))
    rw [sub_self] at h
    have he : Tendsto (fun t => ‖Q t x‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Q, enorm_zero] using h.enorm
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), W]
      using ((ENNReal.continuous_rpow_const (y := 2)).tendsto 0).comp he
  have hfin : (∫⁻ _ : X, c ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (measure_ne_top μ univ)
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (F := W) (f := fun _ => 0) (fun _ => c) (.of_forall hWm)
    (.of_forall fun t => .of_forall (hQbound t)) hfin (.of_forall hWlim)
  rw [lintegral_zero] at h
  have hEq (t : ℝ) : (∫⁻ x, W t x ∂μ) = eLpNorm (Q t) 2 μ ^ (2 : ℝ) :=
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
      (hQc t).aestronglyMeasurable).symm
  simp_rw [hEq] at h
  have h' := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp h
  simpa only [Function.comp_def, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Q] using h'

variable [FiniteDimensional ℝ X] [CompleteSpace Y]
    [Measure.IsAddHaarMeasure (volume : Measure X)]

omit [FiniteDimensional ℝ X] [CompleteSpace Y] in
private theorem MemLp.directionalQuotient {u : X → Y} {p : ℝ≥0∞}
    (hu : MemLp u p (volume : Measure X)) (v : X) (t : ℝ) :
    MemLp (directionalQuotient u v t) p (volume : Measure X) := by
  let e := Homeomorph.addRight (t • v)
  have he : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
    map_add_right_eq_self volume _⟩
  exact ((hu.comp_measurePreserving he).sub hu).const_smul t⁻¹

omit [BorelSpace X] [FiniteDimensional ℝ X] [CompleteSpace Y]
  [Measure.IsAddHaarMeasure (volume : Measure X)] in
private theorem HasW1pGradient.neg_of_weak {p : ℝ≥0∞} {U : Set X}
    {u : X → Y} {G : X → X →L[ℝ] Y} (hu : HasW1pGradient p U u G) :
    HasW1pGradient p U (-u) (-G) := by
  have hw := hu.2.2
  refine ⟨hu.1.neg, hu.2.1.neg, hw.1.neg, hw.2.1.neg, ?_⟩
  intro ψ hψ v
  simp only [Pi.neg_apply, neg_apply, smul_neg, integral_neg]
  exact congrArg Neg.neg (hw.2.2 ψ hψ v)

private theorem HasW1pGradient.eLpNorm_directionalQuotient_le {u : X → Y}
    {G : X → X →L[ℝ] Y} (hu : HasW1pGradient 2 univ u G) {v : X} (hv : ‖v‖ ≤ 1)
    {t : ℝ} (ht : t ≠ 0) :
    eLpNorm (directionalQuotient u v t) 2 volume ≤ eLpNorm G 2 volume := by
  have hv' : ‖v‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hv
  change eLpNorm (t⁻¹ • translationDifference (t • v) u) 2 volume ≤ _
  rw [eLpNorm_const_smul]
  calc
    _ ≤ ‖t⁻¹‖ₑ * (‖t • v‖ₑ * eLpNorm G 2 volume) := by
      gcongr
      exact hu.eLpNorm_translationDifference_le _
    _ = ‖v‖ₑ * eLpNorm G 2 volume := by
      rw [enorm_inv ht, enorm_smul, show ‖t‖ₑ⁻¹ * (‖t‖ₑ * ‖v‖ₑ * eLpNorm G 2 volume) =
        (‖t‖ₑ⁻¹ * ‖t‖ₑ) * (‖v‖ₑ * eLpNorm G 2 volume) by ac_rfl,
        ENNReal.inv_mul_cancel (by simpa using ht) enorm_ne_top, one_mul]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul' hv' (le_refl (eLpNorm G 2 volume))

set_option maxHeartbeats 3000000 in
/-- Strong L² convergence of the difference quotient of a compactly supported
Sobolev map, measured on any finite-measure restriction. -/
theorem HasW1pGradient.tendsto_eLpNorm_directionalQuotient_of_hasCompactSupport
    {u : X → Y} {G : X → X →L[ℝ] Y} (hu : HasW1pGradient 2 univ u G)
    (huc : HasCompactSupport u) {v : X} (hv : ‖v‖ ≤ 1)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≤ volume) :
    Tendsto (fun t => eLpNorm (fun x => directionalQuotient u v t x - G x v) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨b, hb, hbε⟩ := exists_between hε
  have hbtop := ne_top_of_lt hbε
  let d := ENNReal.ofReal (b.toReal / 3)
  have hdpos : 0 < d := ENNReal.ofReal_pos.mpr
    (div_pos (ENNReal.toReal_pos hb.ne' hbtop) (by norm_num))
  have hdle : d + d + d ≤ ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [show (b.toReal / 3 + b.toReal / 3) + b.toReal / 3 = b.toReal by ring,
      ENNReal.ofReal_toReal hbtop]
    exact hbε.le
  obtain ⟨w, hw, _, hGw⟩ :=
    (hu.hasW12ZeroGradient_of_hasCompactSupport isOpen_univ huc (subset_univ _)).2 d hdpos
  have hwd : ContDiff ℝ 1 w := hw.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hGc : Continuous (fderiv ℝ w) := hw.1.continuous_fderiv (by simp)
  have hGLp : MemLp G 2 (volume : Measure X) := by
    simpa only [Measure.restrict_univ] using hu.2.1
  have hwLp : MemLp w 2 (volume : Measure X) := hw.1.continuous.memLp_of_hasCompactSupport hw.2.1
  have hwDLp : MemLp (fderiv ℝ w) 2 (volume : Measure X) :=
    hGc.memLp_of_hasCompactSupport (hw.2.1.fderiv ℝ)
  have hwW : HasW1pGradient 2 univ w (fderiv ℝ w) :=
    ⟨by simpa only [Measure.restrict_univ] using hwLp,
      by simpa only [Measure.restrict_univ] using hwDLp,
      HasWeakFDerivOn.of_contDiffOn isOpen_univ hwd.contDiffOn⟩
  have hdiff : HasW1pGradient 2 univ (u - w) (G - fderiv ℝ w) := by
    simpa only [sub_eq_add_neg] using hu.add hwW.neg_of_weak
  have hGD : eLpNorm (G - fderiv ℝ w) 2 (volume : Measure X) ≤ d := by
    rw [eLpNorm_sub_comm]
    simpa only [Measure.restrict_univ] using hGw.le
  have hEval : MemLp (fun x => (G x - fderiv ℝ w x) v) 2 (volume : Measure X) :=
    (hGLp.sub hwDLp).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ Y v)
  have hEvalBound : eLpNorm (fun x => (G x - fderiv ℝ w x) v) 2 (volume : Measure X) ≤ d :=
    (eLpNorm_mono_ae hEval.aestronglyMeasurable
      (.of_forall fun x => (ContinuousLinearMap.le_opNorm _ v).trans
      (by simpa only [mul_one, Pi.sub_apply] using mul_le_mul_of_nonneg_left hv (norm_nonneg
        (G x - fderiv ℝ w x))))).trans hGD
  obtain ⟨N, hN⟩ := (hw.2.1.fderiv ℝ).exists_bound_of_continuous hGc
  let B : ℝ≥0 := ⟨max N 0, le_max_right _ _⟩
  have hB (x : X) : ‖fderiv ℝ w x‖₊ ≤ B := NNReal.coe_le_coe.mp
    ((hN x).trans (le_max_left _ _))
  have htend := tendsto_eLpNorm_directionalQuotient_of_contDiff hwd hB μ v
  filter_upwards [ENNReal.tendsto_nhds_zero.1 htend d hdpos, self_mem_nhdsWithin] with t ht htpos
  have ht0 : t ≠ 0 := (show 0 < t from htpos).ne'
  let A := directionalQuotient (u - w) v t
  let M (x : X) := directionalQuotient w v t x - fderiv ℝ w x v
  let C (x : X) := (fderiv ℝ w x - G x) v
  have hpoint : (fun x => directionalQuotient u v t x - G x v) = A + M + C := by
    funext x
    simp only [A, M, C, directionalQuotient, translationDifference, Pi.sub_apply,
      Pi.add_apply, smul_sub, sub_apply]
    abel
  rw [hpoint]
  calc
    _ ≤ (eLpNorm A 2 μ + eLpNorm M 2 μ) + eLpNorm C 2 μ :=
      (eLpNorm_add_le (p := 2) (by norm_num)).trans
        (add_le_add (eLpNorm_add_le (p := 2) (by norm_num)) le_rfl)
    _ ≤ d + d + d := by
      refine add_le_add (add_le_add ?_ ht) ?_
      · exact (eLpNorm_mono_measure _ hμ).trans
          ((hdiff.eLpNorm_directionalQuotient_le hv ht0).trans hGD)
      · refine (eLpNorm_mono_measure _ hμ).trans ?_
        change eLpNorm ((fun x => fderiv ℝ w x v) - fun x => G x v) 2 volume ≤ d
        rw [eLpNorm_sub_comm]
        exact hEvalBound
    _ ≤ ε := hdle

end DifferenceLimits

private theorem HasW1pGradient.postcomp {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {p : ℝ≥0∞} {U : Set X} {u : X → Y} {G : X → X →L[ℝ] Y}
    (hu : HasW1pGradient p U u G) (M : Y →L[ℝ] Z) :
    HasW1pGradient p U (M ∘ u) (fun x => M.comp (G x)) :=
  ⟨hu.1.continuousLinearMap_comp M,
    hu.2.1.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ X Y Z M),
    hu.2.2.clm_comp M⟩

private theorem HasW1pGradient.cutoff_smul_global_finiteDimensional {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
    {V : Set (Euclidean n)} (hV : IsOpen V) {η : Euclidean n → ℝ}
    (hη : SmoothCompactlySupportedIn V η)
    {u : Euclidean n → Y} {G : Euclidean n → Euclidean n →L[ℝ] Y}
    (hu : HasW1pGradient 2 V u G) :
    HasW1pGradient 2 univ (fun x => η x • u x)
      (fun x => η x • G x + (fderiv ℝ η x).smulRight (u x)) := by
  let m := Module.finrank ℝ Y
  let T : Y ≃L[ℝ] Euclidean m :=
    ((Module.finBasis ℝ Y).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm).toContinuousLinearEquiv
  have hCut := (hu.postcomp T.toContinuousLinearMap).smooth_cutoff_smul_global hV hη
  have h := hCut.postcomp T.symm.toContinuousLinearMap
  have he (x : Euclidean n) : T.symm (η x • T (u x)) = η x • u x := by rw [map_smul, T.symm_apply_apply]
  have hG (x : Euclidean n) :
      T.symm.toContinuousLinearMap.comp (η x • T.toContinuousLinearMap.comp (G x) +
        (fderiv ℝ η x).smulRight (T (u x))) =
      η x • G x + (fderiv ℝ η x).smulRight (u x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      T.symm_apply_apply]
  convert h using 1
  · exact (funext he).symm
  · exact (funext hG).symm

set_option maxHeartbeats 3000000 in
/-- Local strong convergence of the difference quotient on a smaller region
where the Sobolev cutoff is constant. -/
theorem HasW1pGradient.tendsto_eLpNorm_directionalQuotient_of_cutoff {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
    {U V : Set (Euclidean n)} (hU : MeasurableSet U)
    [IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict U)]
    (hV : IsOpen V) {χ : Euclidean n → ℝ} (hχ : SmoothCompactlySupportedIn V χ)
    (hχone : ∀ x ∈ U, χ x = 1 ∧ fderiv ℝ χ x = 0)
    {u : Euclidean n → Y} {G : Euclidean n → Euclidean n →L[ℝ] Y}
    (hu : HasW1pGradient 2 V u G) {v : Euclidean n} (hv : ‖v‖ ≤ 1)
    (hshift : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ U, χ (x + t • v) = 1) :
    Tendsto (fun t => eLpNorm (fun x => directionalQuotient u v t x - G x v) 2 (volume.restrict U))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let w (x : Euclidean n) := χ x • u x
  let D (x : Euclidean n) := χ x • G x + (fderiv ℝ χ x).smulRight (u x)
  have hw : HasW1pGradient 2 univ w D := hu.cutoff_smul_global_finiteDimensional hV hχ
  have hcw : HasCompactSupport w := hχ.2.1.smul_right
  have h := hw.tendsto_eLpNorm_directionalQuotient_of_hasCompactSupport hcw hv
    (volume.restrict U) Measure.restrict_le_self
  apply h.congr'
  filter_upwards [hshift] with t ht
  apply eLpNorm_congr_ae
  apply (ae_restrict_iff' hU).mpr
  exact .of_forall fun x hx => by
    obtain ⟨hc, hd⟩ := hχone x hx
    simp [directionalQuotient, translationDifference, w, D, hc, hd, ht x hx]

private theorem norm_toLp_sq_eq_integral {X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X}
    {f : X → Y} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow]
  have h : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ :=
    eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num)
      hf.aestronglyMeasurable
  have hInt : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (MemLp.integrable_norm_pow (p := 2) hf (by decide)) (.of_forall fun x => sq_nonneg ‖f x‖)]
    exact lintegral_congr fun x => by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← ENNReal.rpow_two, h, hInt,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg ‖f x‖)]

private theorem tendsto_integral_norm_sq_of_eLpNorm_sub {I X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X}
    {l : Filter I} {f : I → X → Y} {g : X → Y} (hg : MemLp g 2 μ)
    (hf : ∀ᶠ i in l, MemLp (f i) 2 μ)
    (h : Tendsto (fun i => eLpNorm (f i - g) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖f i x‖ ^ 2 ∂μ) l (𝓝 (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
  classical
  let Q (i : I) := if hi : MemLp (f i) 2 μ then hi.toLp (f i) else hg.toLp g
  have hQ : Tendsto Q l (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine h.congr' ?_
    filter_upwards [hf] with i hi
    simp only [Q, dite_eq_left hi, Lp.edist_toLp_toLp]
  have hlim := hQ.norm.pow 2
  rw [norm_toLp_sq_eq_integral hg] at hlim
  refine hlim.congr' ?_
  filter_upwards [hf] with i hi
  simp only [Q, dite_eq_left hi, norm_toLp_sq_eq_integral]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Caccioppoli for a directional second derivative of an actual local
minimizer, obtained by passing the shifted difference estimate to the limit. -/
theorem IsLocalMinimizer.caccioppoli_weak_second_direction {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U V : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (hV : IsOpen V) (hUV : U ⊆ V) (hu : HasW1pGradient 2 V u G)
    {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)}
    (hH : HasW1pGradient 2 V G H)
    {η χ : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η)
    (hχ : SmoothCompactlySupportedIn V χ)
    (hχone : ∀ x ∈ U, χ x = 1 ∧ fderiv ℝ χ x = 0)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ η x‖ ≤ B)
    {v : Euclidean n} (hv : ‖v‖ ≤ 1) (a : Euclidean N)
    (hs : ∀ᶠ t : ℝ in 𝓝[>] 0, (· + (t • v)) '' closure U ⊆ Ω ∧
      ∀ x ∈ U, χ (x + t • v) = 1) :
    (ν / 2) * (∫ x in U, ‖η x • gradientMatrix (H x v)‖ ^ 2) ≤
      (2 * L ^ 2 / ν) * (‖gradientMatrixCLM n N‖ * B) ^ 2 *
        (∫ x in U, ‖G x v - a‖ ^ 2) := by
  let μ : Measure (Euclidean n) := volume.restrict U
  have : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict U) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top hUc.measure_lt_top.ne (measure_mono subset_closure))
  let M := gradientMatrixCLM n N
  let A (t : ℝ) (x : Euclidean n) := η x • M (directionalQuotient G v t x)
  let A₀ (x : Euclidean n) := η x • M (H x v)
  let D (t : ℝ) (x : Euclidean n) := directionalQuotient u v t x - a
  let D₀ (x : Euclidean n) := G x v - a
  let K := (2 * L ^ 2 / ν) * (‖M‖ * B) ^ 2
  obtain ⟨C, hC⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  have hC0 : 0 ≤ C := (norm_nonneg (η 0)).trans (hC 0)
  have lub (f : Euclidean n → Euclidean n →L[ℝ] Euclidean N)
      (hf : AEStronglyMeasurable (fun x => η x • M (f x)) μ) :
      eLpNorm (fun x => η x • M (f x)) 2 μ ≤ ENNReal.ofReal (C * ‖M‖) * eLpNorm f 2 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (.of_forall fun x => ?_) 2
    rw [norm_smul, mul_assoc]
    exact mul_le_mul (hC x) (M.le_opNorm _) (norm_nonneg _) hC0
  have cut_mem {f : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hf : MemLp f 2 μ) :
      MemLp (fun x => η x • M (f x)) 2 μ := by
    refine MemLp.of_le_mul (c := C * ‖M‖) hf (hη.1.continuous.aestronglyMeasurable.smul
      (hf.continuousLinearMap_comp M).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul, mul_assoc]
    exact mul_le_mul (hC x) (M.le_opNorm _) (norm_nonneg _) hC0
  have hGv : MemLp (fun x => G x v) 2 μ :=
    (hu.2.1.mono_measure (Measure.restrict_mono hUV le_rfl)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ _ v)
  have hAv : MemLp A₀ 2 μ := cut_mem
    ((hH.2.1.mono_measure (Measure.restrict_mono hUV le_rfl)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ _ v))
  have hDv : MemLp D₀ 2 μ := hGv.sub (memLp_const (μ := μ) a)
  have hAm : ∀ᶠ t : ℝ in 𝓝[>] 0, MemLp (A t) 2 μ := by
    filter_upwards [hs] with t ht
    have hg := (hmin.1.translationDifference_memLp hU hUc hUΩ (t • v) ht.1).2
    exact cut_mem (hg.const_smul t⁻¹)
  have hDm : ∀ᶠ t : ℝ in 𝓝[>] 0, MemLp (D t) 2 μ := by
    filter_upwards [hs] with t ht
    have hu' := (hmin.1.translationDifference_memLp hU hUc hUΩ (t • v) ht.1).1
    exact (hu'.const_smul t⁻¹).sub (memLp_const (μ := μ) a)
  have hAl := hH.tendsto_eLpNorm_directionalQuotient_of_cutoff hU.measurableSet
    hV hχ hχone hv (hs.mono fun _ h => h.2)
  have hAconv : Tendsto (fun t => eLpNorm (A t - A₀) 2 μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul hAl (a := ENNReal.ofReal (C * ‖M‖))
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim ε hε, hAm] with t ht htm
    have he : A t - A₀ = fun x => η x • M (directionalQuotient G v t x - H x v) := by
      funext x
      simp only [A, A₀, Pi.sub_apply, map_sub, smul_sub]
    have hm := (htm.sub hAv).aestronglyMeasurable
    rw [he] at hm ⊢
    exact (lub _ hm).trans ht
  have hDconv : Tendsto (fun t => eLpNorm (D t - D₀) 2 μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (hu.tendsto_eLpNorm_directionalQuotient_of_cutoff hU.measurableSet
      hV hχ hχone hv (hs.mono fun _ h => h.2)).congr ?_
    intro t
    apply congrArg (fun f => eLpNorm f 2 μ)
    funext x
    change directionalQuotient u v t x - G x v =
      (directionalQuotient u v t x - a) - (G x v - a)
    abel
  have hAint := tendsto_integral_norm_sq_of_eLpNorm_sub hAv hAm hAconv
  have hDint := tendsto_integral_norm_sq_of_eLpNorm_sub hDv hDm hDconv
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (ν / 2) * (∫ x, ‖A t x‖ ^ 2 ∂μ) ≤ K * (∫ x, ‖D t x‖ ^ 2 ∂μ) := by
    filter_upwards [hs, self_mem_nhdsWithin] with t ht htpos
    have htp : 0 < t := htpos
    have hq (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (f : Euclidean n → Z) (x : Euclidean n) :
        t • directionalQuotient f v t x = translationDifference (t • v) f x :=
      smul_inv_smul₀ htp.ne' _
    have hAeq (x : Euclidean n) : η x • gradientMatrix (translationDifference (t • v) G x) =
        t • A t x := by
      change η x • M (translationDifference (t • v) G x) = t • A t x
      rw [← hq _ G x, map_smul]
      exact smul_comm _ _ _
    have hDeq (x : Euclidean n) : translationDifference (t • v) u x - t • a = t • D t x := by
      rw [← hq _ u x, ← smul_sub]
    have hc := hmin.caccioppoli_shifted_difference hF hΩ hU hUc hUΩ (t • v) ht.1 hη hB (t • a)
    have hAsq (x : Euclidean n) : ‖η x • gradientMatrix (translationDifference (t • v) G x)‖ ^ 2 =
        t ^ 2 * ‖A t x‖ ^ 2 := by rw [hAeq, norm_smul, Real.norm_of_nonneg htp.le, mul_pow]
    have hDsq (x : Euclidean n) : ‖translationDifference (t • v) u x - t • a‖ ^ 2 =
        t ^ 2 * ‖D t x‖ ^ 2 := by rw [hDeq, norm_smul, Real.norm_of_nonneg htp.le, mul_pow]
    simp_rw [hAsq, hDsq, integral_const_mul] at hc
    change (ν / 2) * (t ^ 2 * ∫ x, ‖A t x‖ ^ 2 ∂μ) ≤ K * (t ^ 2 * ∫ x, ‖D t x‖ ^ 2 ∂μ) at hc
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos htp)
    simpa only [mul_left_comm] using hc
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hAint) (tendsto_const_nhds.mul hDint) hineq

private theorem gradientMatrixCLM_injective_aux (n N : ℕ) :
    Injective (gradientMatrixCLM n N) := by
  intro A B he
  apply ContinuousLinearMap.coe_injective
  apply (PiLp.basisFun 2 ℝ (Fin n)).ext
  intro j
  apply PiLp.ext
  intro i
  simp only [PiLp.basisFun_apply]
  exact congrArg (fun z : GradientMatrix N n => z (i, j)) he

/-- Operator norm of a second derivative controlled by its directional
matrix slices. -/
private theorem norm_second_le_sum_directional {n N : ℕ} :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ H : Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N),
        ‖H‖ ≤ c * ∑ i : Fin n, ‖gradientMatrix (H (PiLp.single 2 i 1))‖ := by
  let M := gradientMatrixCLM n N
  obtain ⟨A, hA⟩ := M.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (gradientMatrixCLM_injective_aux n N))
  let L := A.toContinuousLinearMap
  let b := PiLp.basisFun 2 ℝ (Fin n)
  refine ⟨‖L‖, norm_nonneg L, fun H => ?_⟩
  have he (K : Euclidean n →L[ℝ] Euclidean N) : L (M K) = K :=
    LinearMap.congr_fun hA K
  have hn (i : Fin n) : ‖H (b i)‖ ≤ ‖L‖ * ‖M (H (b i))‖ := by
    conv_lhs => rw [← he (H (b i))]
    exact L.le_opNorm _
  simp_rw [← gradientMatrixCLM_apply, ← PiLp.basisFun_apply]
  change ‖H‖ ≤ ‖L‖ * ∑ i : Fin n, ‖M (H (b i))‖
  refine H.opNorm_le_bound
    (mul_nonneg (norm_nonneg L) (Finset.sum_nonneg fun i _ => norm_nonneg (M (H (b i))))) ?_
  intro x
  have hx : H x = ∑ i, (x i) • H (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, b, PiLp.basisFun_repr]
  rw [hx]
  calc
    _ ≤ ∑ i, ‖(x i) • H (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * (‖L‖ * ‖M (H (b i))‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (hn i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring

private theorem eLpNorm_two_pow_eq_integral {X W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup W] {μ : Measure X} {w : X → W} (hw : MemLp w 2 μ) :
    eLpNorm w 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖w x‖ ^ 2 ∂μ) := by
  have h := congrArg ENNReal.ofReal (norm_toLp_sq_eq_integral hw)
  rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hw.eLpNorm_ne_top] at h
  rwa [ENNReal.rpow_two]

private theorem eLpNorm_two_le_of_integral_sq_le {X Y Z : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {μ ν : Measure X} {f : X → Y} {g : X → Z}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) {c : ℝ} (hc : 0 ≤ c)
    (h : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ c ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂ν) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c * eLpNorm g 2 ν := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    eLpNorm_two_pow_eq_integral hf, eLpNorm_two_pow_eq_integral hg,
    ENNReal.rpow_two, ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_mul (sq_nonneg c)]
  exact ENNReal.ofReal_le_ofReal h


set_option maxHeartbeats 2000000 in
/-- Fixed-direction energy comparisons control the operator norm of the
second derivative, with a dimensional constant. -/
theorem exists_operator_L2_comparison_of_directional_energy (n N : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {y : Euclidean n} {r : ℝ} {W : Set (Euclidean n)},
      W ⊆ ball y r →
      ∀ {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
        {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)},
        HasW1pGradient 2 (ball y r) G H →
      ∀ {B : ℝ}, 0 ≤ B → ∀ a : Euclidean n →L[ℝ] Euclidean N,
        (∀ i : Fin n,
          (∫ x in W, ‖gradientMatrix (H x (PiLp.single 2 i 1))‖ ^ 2) ≤
            B ^ 2 * (∫ x in ball y r, ‖G x - a‖ ^ 2)) →
        eLpNorm H 2 (volume.restrict W) ≤
          C * ENNReal.ofReal B * eLpNorm (fun x => G x - a) 2 (volume.restrict (ball y r)) := by
  obtain ⟨c, hc, hcomp⟩ := norm_second_le_sum_directional (n := n) (N := N)
  refine ⟨ENNReal.ofReal c * (n : ℝ≥0∞),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness), ?_⟩
  intro y r W hW G H hH B hB a hdir
  let μ : Measure (Euclidean n) := volume.restrict W
  let ν : Measure (Euclidean n) := volume.restrict (ball y r)
  have : IsFiniteMeasure (volume.restrict (ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let f (i : Fin n) (x : Euclidean n) := gradientMatrix (H x (PiLp.single 2 i 1))
  let g (x : Euclidean n) := G x - a
  let k (x : Euclidean n) : ℝ := ∑ i : Fin n, ‖f i x‖
  have hg : MemLp g 2 ν := hH.1.sub (memLp_const a)
  have hf (i : Fin n) : MemLp (f i) 2 μ :=
    ((hH.2.1.mono_measure (Measure.restrict_mono hW le_rfl)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ _ (PiLp.single 2 i 1))).continuousLinearMap_comp
      (gradientMatrixCLM n N)
  have hfi (i : Fin n) : eLpNorm (f i) 2 μ ≤ ENNReal.ofReal B * eLpNorm g 2 ν :=
    eLpNorm_two_le_of_integral_sq_le (hf i) hg hB (hdir i)
  have hsum : eLpNorm k 2 μ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal B * eLpNorm g 2 ν) := by
    have he : k = ∑ i : Fin n, fun x => ‖f i x‖ := by
      funext x
      simp only [k, Finset.sum_apply]
    rw [he]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    have hsum₁ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
      (eLpNorm_norm (f i) (hf i).aestronglyMeasurable).le.trans (hfi i)
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using hsum₁
  have hk (x : Euclidean n) : ‖H x‖ ≤ c * ‖k x‖ := by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (f i x))]
    exact hcomp (H x)
  have hbase := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hH.2.1.mono_measure (Measure.restrict_mono hW le_rfl)).aestronglyMeasurable
    (.of_forall hk) 2
  calc
    _ ≤ ENNReal.ofReal c * eLpNorm k 2 μ := hbase
    _ ≤ ENNReal.ofReal c * ((n : ℝ≥0∞) * (ENNReal.ofReal B * eLpNorm g 2 ν)) :=
      mul_le_mul' le_rfl hsum
    _ = _ := by
      change ENNReal.ofReal c * ((n : ℝ≥0∞) * (ENNReal.ofReal B * eLpNorm g 2 ν)) =
        ENNReal.ofReal c * (n : ℝ≥0∞) * ENNReal.ofReal B * eLpNorm g 2 ν
      ac_rfl

set_option maxHeartbeats 1500000 in
/-- The constant in shifted Hessian Caccioppoli depends only on dimension
and the two ellipticity bounds. -/
theorem exists_uniform_caccioppoli_hessian_eLpNorm (n N : ℕ) {ν L : ℝ}
    (hν : 0 < ν) (hνL : ν ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {F : GradientMatrix N n → ℝ}, IsUniformlyConvexIntegrand ν L F →
      ∀ {Ω : Set (Euclidean n)}, IsOpen Ω →
      ∀ {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
        IsLocalMinimizer F Ω u G →
      ∀ (y : Euclidean n) {r : ℝ}, 0 < r → ball y (2 * r) ⊆ Ω →
      ∀ {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)},
        HasW1pGradient 2 (ball y (2 * r)) u G →
        HasW1pGradient 2 (ball y (2 * r)) G H →
        ∀ a : Euclidean n →L[ℝ] Euclidean N, eLpNorm H 2 (volume.restrict (ball y r)) ≤
          C * ENNReal.ofReal r⁻¹ *
            eLpNorm (fun x => G x - a) 2 (volume.restrict (ball y (2 * r))) := by
  obtain ⟨B, hB0, hcut⟩ := exists_uniform_ball_cutoff_compact n
  obtain ⟨C, hC, hcrit⟩ := exists_operator_L2_comparison_of_directional_energy n N
  let M := gradientMatrixCLM n N
  let k := (2 * L / ν) * ‖M‖
  have hL : 0 ≤ L := hν.le.trans hνL
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨C * ENNReal.ofReal (k * B), ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, ?_⟩
  intro F hF Ω hΩ u G hmin y r hr hVΩ H hu hH a
  let U := ball y (7 * r / 4)
  let V := ball y (2 * r)
  let W := ball y r
  have hUV : U ⊆ V := ball_subset_ball (by linarith)
  have hWU : W ⊆ U := ball_subset_ball (by linarith)
  have hUcB : closure U ⊆ closedBall y (7 * r / 4) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hUc : IsCompact (closure U) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hUcB
  have hUcΩ := hUcB.trans ((closedBall_subset_ball (show 7 * r / 4 < 2 * r by linarith)).trans hVΩ)
  obtain ⟨η, hη, hηone, hηB⟩ := hcut y hr
  let χ : ContDiffBump y := ⟨15 * r / 8, 31 * r / 16, by positivity, by linarith⟩
  have hχ : SmoothCompactlySupportedIn V χ := ⟨χ.contDiff, χ.hasCompactSupport, by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [χ]; linarith)⟩
  have hχone (x : Euclidean n) (hx : x ∈ U) : χ x = 1 ∧ fderiv ℝ χ x = 0 := by
    have hx' : x ∈ ball y χ.rIn := ball_subset_ball (by dsimp [χ]; linarith) hx
    refine ⟨χ.one_of_mem_closedBall (ball_subset_closedBall hx'), ?_⟩
    rw [(χ.eventuallyEq_one_of_mem_ball hx').fderiv_eq]
    exact congrFun (fderiv_const (𝕜 := ℝ) (E := Euclidean n) (1 : ℝ)) x
  have hshift {v : Euclidean n} (hv : ‖v‖ ≤ 1) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, (· + (t • v)) '' closure U ⊆ Ω ∧
        ∀ x ∈ U, χ (x + t • v) = 1 := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r / 8 :=
      (gt_mem_nhds (show 0 < r / 8 by positivity)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hsmall, self_mem_nhdsWithin] with t htr htpos
    have htp : 0 < t := htpos
    have hdist (x : Euclidean n) (hx : x ∈ closure U) :
        dist (x + t • v) y < 15 * r / 8 := by
      have htri := dist_triangle (x + t • v) x y
      have hd : dist (x + t • v) x = t * ‖v‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le]
      rw [hd] at htri
      have hmul := mul_le_mul_of_nonneg_left hv htp.le
      linarith only [htri, hmul, mem_closedBall.mp (hUcB hx), htr]
    constructor
    · rintro x ⟨x, hx, rfl⟩
      exact hVΩ (mem_ball.mpr ((hdist x hx).trans (by linarith)))
    · intro x hx
      exact χ.one_of_mem_closedBall (mem_closedBall.mpr (hdist x (subset_closure hx)).le)
  have hH₀ : HasW1pGradient 2 U G H :=
    ⟨hH.1.mono_measure (Measure.restrict_mono hUV le_rfl),
      hH.2.1.mono_measure (Measure.restrict_mono hUV le_rfl), hH.2.2.mono hUV⟩
  have hdir (i : Fin n) :
      (∫ x in W, ‖gradientMatrix (H x (PiLp.single 2 i 1))‖ ^ 2) ≤
        (k * (B / r)) ^ 2 * (∫ x in V, ‖G x - a‖ ^ 2) := by
    let v : Euclidean n := PiLp.single 2 i 1
    have hv : ‖v‖ ≤ 1 := by simp [v, PiLp.norm_single]
    have hraw := hmin.caccioppoli_weak_second_direction hF hΩ isOpen_ball hUc hUcΩ isOpen_ball
      hUV hu hH hη hχ hχone hηB hv (a v) (hshift hv)
    let f (x : Euclidean n) := M (H x v)
    have hfLp : MemLp f 2 (volume.restrict U) :=
      (hH₀.2.1.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ _ v)).continuousLinearMap_comp M
    obtain ⟨S, hS⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
    have hηf : MemLp (fun x => η x • f x) 2 (volume.restrict U) :=
      MemLp.of_le_mul (c := S) hfLp
        (hη.1.continuous.aestronglyMeasurable.smul hfLp.aestronglyMeasurable)
        (.of_forall fun x => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hS x) (norm_nonneg _))
    have hI : (∫ x in W, ‖f x‖ ^ 2) ≤ ∫ x in U, ‖η x • f x‖ ^ 2 := by
      calc
        _ = ∫ x in W, ‖η x • f x‖ ^ 2 := by
          apply setIntegral_congr_fun measurableSet_ball
          intro x hx
          change ‖f x‖ ^ 2 = ‖η x • f x‖ ^ 2
          rw [hηone x hx, one_smul]
        _ ≤ _ := setIntegral_mono_set (hηf.integrable_norm_pow (p := 2) (by decide))
          (.of_forall fun _ => sq_nonneg _) (.of_forall hWU)
    have : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict V) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hGaV : MemLp (fun x => G x - a) 2 (volume.restrict V) := hH.1.sub (memLp_const a)
    have hGa : MemLp (fun x => G x - a) 2 (volume.restrict U) :=
      hGaV.mono_measure (Measure.restrict_mono hUV le_rfl)
    have hGav : MemLp (fun x => G x v - a v) 2 (volume.restrict U) :=
      hGa.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ _ v)
    have hJ : (∫ x in U, ‖G x v - a v‖ ^ 2) ≤ ∫ x in U, ‖G x - a‖ ^ 2 := by
      refine integral_mono (hGav.integrable_norm_pow (p := 2) (by decide))
        (hGa.integrable_norm_pow (p := 2) (by decide)) fun x => ?_
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have htmp := (G x - a).le_opNorm v
      rw [sub_apply] at htmp
      exact htmp.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (norm_nonneg (G x - a)))
    have hν₂ : 0 < ν / 2 := by positivity
    apply le_of_mul_le_mul_left _ hν₂
    calc
      (ν / 2) * (∫ x in W, ‖f x‖ ^ 2) ≤ (ν / 2) * ∫ x in U, ‖η x • f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hI hν₂.le
      _ ≤ (2 * L ^ 2 / ν) * (‖M‖ * (B / r)) ^ 2 * (∫ x in U, ‖G x v - a v‖ ^ 2) := hraw
      _ ≤ (2 * L ^ 2 / ν) * (‖M‖ * (B / r)) ^ 2 * (∫ x in U, ‖G x - a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      _ ≤ (2 * L ^ 2 / ν) * (‖M‖ * (B / r)) ^ 2 * (∫ x in V, ‖G x - a‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_mono_set (hGaV.integrable_norm_pow (p := 2) (by decide))
          (.of_forall fun _ => sq_nonneg _) (.of_forall hUV)
      _ = _ := by dsimp only [k]; field_simp
  have h := hcrit (y := y) (hWU.trans hUV) hH (mul_nonneg hk (div_nonneg hB0 hr.le)) a hdir
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hk hB0)]
  ac_rfl


/-- Shifted Hessian Caccioppoli in the operator norm, kept in L² norm form. -/
theorem IsLocalMinimizer.caccioppoli_hessian_eLpNorm {n N : ℕ}
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (y : Euclidean n) {r : ℝ}, 0 < r → ball y (2 * r) ⊆ Ω →
      ∀ {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)},
        HasW1pGradient 2 (ball y (2 * r)) u G →
        HasW1pGradient 2 (ball y (2 * r)) G H →
        ∀ a : Euclidean n →L[ℝ] Euclidean N, eLpNorm H 2 (volume.restrict (ball y r)) ≤
          C * ENNReal.ofReal r⁻¹ *
            eLpNorm (fun x => G x - a) 2 (volume.restrict (ball y (2 * r))) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_caccioppoli_hessian_eLpNorm n N hF.1 hF.2.1
  exact ⟨C, hC, h hF hΩ hmin⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- The Hessian reverse Hölder estimate has a constant uniform over the
integrand, domain, and minimizer at fixed dimensions and ellipticity. -/
theorem exists_uniform_reverseHolder_hessian (n N : ℕ) [NeZero n] (hn : 2 < n)
    {ν L : ℝ} (hν : 0 < ν) (hνL : ν ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {F : GradientMatrix N n → ℝ}, IsUniformlyConvexIntegrand ν L F →
      ∀ {Ω : Set (Euclidean n)}, IsOpen Ω →
      ∀ {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
        IsLocalMinimizer F Ω u G →
      ∀ (y : Euclidean n) {r : ℝ}, 0 < r → ball y (2 * r) ⊆ Ω →
      ∀ {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)},
        HasW1pGradient 2 (ball y (2 * r)) u G →
        HasW1pGradient 2 (ball y (2 * r)) G H →
        eLpNorm H 2 (volume.restrict (ball y r)) ≤
          C * ENNReal.ofReal r⁻¹ *
            eLpNorm H (ENNReal.ofReal (reverseHolderExponent n)) (volume.restrict (ball y (2 * r))) := by
  obtain ⟨C, hC, hc⟩ := exists_uniform_caccioppoli_hessian_eLpNorm n N hν hνL
  obtain ⟨P, hP, hp⟩ := critical_sobolev_poincare_ball hn (Euclidean n →L[ℝ] Euclidean N)
  refine ⟨C * P, ENNReal.mul_ne_top hC hP, ?_⟩
  intro F hF Ω hΩ u G hmin y r hr hΩ' H hu hH
  let q := ENNReal.ofReal (reverseHolderExponent n)
  have hqp : q ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    apply ENNReal.ofReal_le_ofReal
    unfold reverseHolderExponent
    rw [div_le_iff₀ (by positivity)]
    linarith
  have : IsFiniteMeasure (volume.restrict (ball y (2 * r))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hHq : HasW1pGradient q (ball y (2 * r)) G H :=
    ⟨hH.1.mono_exponent hqp, hH.2.1.mono_exponent hqp, hH.2.2⟩
  obtain ⟨a, ha⟩ := hp (show 0 < 2 * r by positivity) hHq
  exact (hc hF hΩ hmin y hr hΩ' hu hH a).trans <| (mul_le_mul' le_rfl ha).trans_eq (by ac_rfl)


/-- Ball reverse Hölder for the Hessian of a local minimizer. -/
theorem IsLocalMinimizer.reverseHolder_hessian {n N : ℕ} [NeZero n] (hn : 2 < n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (y : Euclidean n) {r : ℝ}, 0 < r → ball y (2 * r) ⊆ Ω →
      ∀ {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)},
        HasW1pGradient 2 (ball y (2 * r)) u G →
        HasW1pGradient 2 (ball y (2 * r)) G H →
        eLpNorm H 2 (volume.restrict (ball y r)) ≤
          C * ENNReal.ofReal r⁻¹ *
            eLpNorm H (ENNReal.ofReal (reverseHolderExponent n)) (volume.restrict (ball y (2 * r))) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_reverseHolder_hessian n N hn hF.1 hF.2.1
  exact ⟨C, hC, h hF hΩ hmin⟩

/-- An estimate for one additive constant also estimates any specified
constant, at the cost of the lower-exponent deviation from that constant. -/
theorem eLpNorm_sub_const_le_of_eLpNorm_sub_const {X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 2 ≤ p) {f : X → Y}
    (hf : AEStronglyMeasurable f μ) (a b : Y) (hm : μ univ ≠ 0) :
    eLpNorm (fun x => f x - a) p μ ≤
      2 * eLpNorm (fun x => f x - b) p μ +
        μ univ ^ (1 / p.toReal - 1 / 2) * eLpNorm (fun x => f x - a) 2 μ := by
  let k := μ univ ^ (1 / p.toReal - 1 / 2)
  let l := μ univ ^ (1 / 2 - 1 / p.toReal)
  have he : k * l = 1 := by
    change μ univ ^ (1 / p.toReal - 1 / 2) * μ univ ^ (1 / 2 - 1 / p.toReal) = 1
    rw [← ENNReal.rpow_add _ _ hm (measure_ne_top μ univ),
      show 1 / p.toReal - 1 / 2 + (1 / 2 - 1 / p.toReal) = 0 by ring, ENNReal.rpow_zero]
  have hμ : μ ≠ 0 := by
    intro hz
    exact hm (by rw [hz]; simp)
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp).ne'
  let A (x : X) := f x - a
  let B (x : X) := f x - b
  let d : X → Y := fun _ => b - a
  have hA : AEStronglyMeasurable A μ := hf.sub aestronglyMeasurable_const
  have hB : AEStronglyMeasurable B μ := hf.sub aestronglyMeasurable_const
  have hconst : eLpNorm d p μ = k * eLpNorm d 2 μ := by
    change eLpNorm (fun _ : X => b - a) p μ = k * eLpNorm (fun _ : X => b - a) 2 μ
    rw [eLpNorm_const _ hp0 hμ, eLpNorm_const _ (by norm_num) hμ, ENNReal.toReal_ofNat]
    change _ = (μ univ ^ (1 / p.toReal - 1 / 2)) * (‖b - a‖ₑ * μ univ ^ (1 / 2 : ℝ))
    rw [← mul_assoc, mul_comm (μ univ ^ (1 / p.toReal - 1 / 2)) ‖b - a‖ₑ,
      mul_assoc, ← ENNReal.rpow_add _ _ hm (measure_ne_top μ univ), sub_add_cancel]
  have hd : d = A - B := by funext x; simp only [A, B, d, Pi.sub_apply]; abel
  have hAB : A = B + d := by funext x; simp only [A, B, d, Pi.add_apply]; abel
  have hB₂ : eLpNorm B 2 μ ≤ eLpNorm B p μ * l := by
    simpa only [ENNReal.toReal_ofNat, l] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hB
  have hconst_le : eLpNorm d p μ ≤ k * eLpNorm A 2 μ + eLpNorm B p μ := by
    rw [hconst]
    calc
      _ ≤ k * (eLpNorm A 2 μ + eLpNorm B 2 μ) := by
        gcongr
        rw [hd]
        exact eLpNorm_sub_le (by norm_num)
      _ ≤ k * (eLpNorm A 2 μ + eLpNorm B p μ * l) := by gcongr
      _ = _ := by
        rw [mul_add, show k * (eLpNorm B p μ * l) = (k * l) * eLpNorm B p μ by ac_rfl,
          he, one_mul]
  change eLpNorm A p μ ≤ 2 * eLpNorm B p μ + k * eLpNorm A 2 μ
  calc
    _ ≤ eLpNorm B p μ + eLpNorm d p μ := by
      rw [hAB]
      exact eLpNorm_add_le (one_le_two.trans hp)
    _ ≤ eLpNorm B p μ + (k * eLpNorm A 2 μ + eLpNorm B p μ) :=
      add_le_add le_rfl hconst_le
    _ = _ := by rw [two_mul]; ac_rfl


private theorem sobolev_volume_scale {n : ℕ} (hn : 2 < n) (y : Euclidean n) {r : ℝ} (hr : 0 < r) :
    let s := ((n : ℝ) * 2) / (n - 2)
    (volume (ball y r)) ^ (1 / s - 1 / 2) =
      ENNReal.ofReal ((volume : Measure (Euclidean n)).real (ball 0 1) ^ (-(1 : ℝ) / n)) *
        ENNReal.ofReal r⁻¹ := by
  let V := (volume : Measure (Euclidean n)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_ne_top
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  dsimp only
  have hpow : 1 / ((n : ℝ) * 2 / ((n : ℝ) - 2)) - 1 / 2 = -(1 : ℝ) / n := by
    field_simp
    ring
  rw [hpow, Measure.addHaar_ball_of_pos volume y hr, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_toReal (measure_ball_ne_top (x := (0 : Euclidean n)) (r := 1)),
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  change ENNReal.ofReal (r ^ n * V) ^ (-(1 : ℝ) / n) =
    ENNReal.ofReal (V ^ (-(1 : ℝ) / n)) * ENNReal.ofReal r⁻¹
  rw [ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr _) hV),
    Real.mul_rpow (pow_nonneg hr.le _) hV.le, ← Real.rpow_natCast_mul hr.le,
    show (n : ℝ) * (-(1 : ℝ) / n) = -1 by field_simp,
    Real.rpow_neg_one, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), mul_comm]

set_option synthInstance.maxHeartbeats 100000 in
/-- Shifted Sobolev estimate for the actual gradient of a local minimizer,
in scale-correct unnormalized norms. -/
theorem IsLocalMinimizer.shifted_sobolev_gradient {n N : ℕ} [NeZero n] (hn : 2 < n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (y : Euclidean n) {r : ℝ}, 0 < r → ball y (2 * r) ⊆ Ω →
      ∀ {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)},
        HasW1pGradient 2 (ball y (2 * r)) u G →
        HasW1pGradient 2 (ball y (2 * r)) G H →
        ∀ a : Euclidean n →L[ℝ] Euclidean N,
          eLpNorm (fun x => G x - a) (ENNReal.ofReal ((n : ℝ) * 2 / (n - 2)))
            (volume.restrict (ball y r)) ≤
            C * ENNReal.ofReal r⁻¹ * eLpNorm (fun x => G x - a) 2 (volume.restrict (ball y (2 * r))) := by
  let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
  let p := ENNReal.ofReal s
  let V := ENNReal.ofReal ((volume : Measure (Euclidean n)).real (ball 0 1) ^ (-(1 : ℝ) / n))
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hs : 2 ≤ s := by
    apply (le_div_iff₀ (sub_pos.mpr hn')).mpr
    linarith
  have hp : (2 : ℝ≥0∞) ≤ p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hs
  obtain ⟨C, hC, hc⟩ := hmin.caccioppoli_hessian_eLpNorm hF hΩ
  obtain ⟨P, hP, hsp⟩ := sobolev_poincare_ball (by norm_num : 1 < (2 : ℝ)) hn'
    (Euclidean n →L[ℝ] Euclidean N)
  refine ⟨2 * (P * C) + V, ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hP hC), ENNReal.ofReal_ne_top⟩, ?_⟩
  intro y r hr hU H hu hH a
  let μ : Measure (Euclidean n) := volume.restrict (ball y r)
  let μ₂ : Measure (Euclidean n) := volume.restrict (ball y (2 * r))
  have hμ : μ ≤ μ₂ := Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hHm : HasW1pGradient (ENNReal.ofReal 2) (ball y r) G H := by
    simpa only [ENNReal.ofReal_ofNat] using
      (show HasW1pGradient 2 (ball y r) G H from ⟨hH.1.mono_measure hμ,
        hH.2.1.mono_measure hμ, hH.2.2.mono (ball_subset_ball (by linarith))⟩)
  obtain ⟨b, hb⟩ := hsp hr hHm
  let m := μ univ
  have hm : m ≠ 0 := by
    change volume.restrict (ball y r) univ ≠ 0
    rw [Measure.restrict_apply_univ]
    exact (measure_ball_pos _ _ hr).ne'
  have hscale : m ^ (1 / p.toReal - 1 / 2) = V * ENNReal.ofReal r⁻¹ := by
    change (volume.restrict (ball y r) univ) ^ (1 / (ENNReal.ofReal s).toReal - 1 / 2) = _
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (zero_le_two.trans hs)]
    exact sobolev_volume_scale hn y hr
  let X₂ := eLpNorm (fun x => G x - a) 2 μ₂
  have hb' : eLpNorm (fun x => G x - b) p μ ≤
      P * (C * ENNReal.ofReal r⁻¹ * X₂) := by
    have hb₂ : eLpNorm (fun x => G x - b) p μ ≤ P * eLpNorm H 2 μ := by
      simpa only [ENNReal.ofReal_ofNat] using hb
    exact hb₂.trans (mul_le_mul' le_rfl (hc y hr hU hu hH a))
  have ha := eLpNorm_sub_const_le_of_eLpNorm_sub_const hp hHm.1.aestronglyMeasurable a b hm
  rw [hscale] at ha
  calc
    _ ≤ 2 * eLpNorm (fun x => G x - b) p μ +
        (V * ENNReal.ofReal r⁻¹) * eLpNorm (fun x => G x - a) 2 μ := ha
    _ ≤ 2 * (P * (C * ENNReal.ofReal r⁻¹ * X₂)) + (V * ENNReal.ofReal r⁻¹) * X₂ := by
      exact add_le_add (mul_le_mul' le_rfl hb')
        (mul_le_mul' le_rfl (eLpNorm_mono_measure _ hμ))
    _ = _ := by
      change _ = (2 * (P * C) + V) * ENNReal.ofReal r⁻¹ * X₂
      rw [add_mul, add_mul]
      ac_rfl

end FatSingularSets
