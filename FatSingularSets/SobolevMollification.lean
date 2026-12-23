module

public import FatSingularSets.WeakDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Mollification of a weak gradient

A smooth compactly supported kernel can be differentiated on the classical
side of its convolution. Testing the weak derivative with the translated
kernel moves that derivative onto the Sobolev map.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal NNReal Pointwise

namespace FatSingularSets

section Convolution

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Convolution of a map with a real kernel, using scalar multiplication. -/
noncomputable def sobolevMollify (ρ : X → ℝ) (u : X → Y) : X → Y :=
  u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ

omit [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure (volume : Measure X)] [CompleteSpace Y] in
/-- Smooth compactly supported kernels give smooth convolutions of locally
integrable maps. -/
theorem contDiff_sobolevMollify {n : ℕ∞} {ρ : X → ℝ} (hρ : ContDiff ℝ n ρ)
    (hρc : HasCompactSupport ρ) {u : X → Y} (hu : LocallyIntegrable u) :
    ContDiff ℝ n (sobolevMollify ρ u) :=
  hρc.contDiff_convolution_right _ hu hρ

/-- The derivative of the convolution equals the convolution of the weak
gradient. The weak identity is tested against the reflected translated kernel. -/
theorem fderiv_sobolevMollify_of_hasWeakFDerivOn_univ
    {ρ : X → ℝ} (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ) (hρc : HasCompactSupport ρ)
    {u : X → Y} {G : X → X →L[ℝ] Y} (h : HasWeakFDerivOn univ u G) :
    fderiv ℝ (sobolevMollify ρ u) = sobolevMollify ρ G := by
  let Bs : Y →L[ℝ] ℝ →L[ℝ] Y := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let Bd : (X →L[ℝ] Y) →L[ℝ] ℝ →L[ℝ] (X →L[ℝ] Y) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let B' := Bs.precompR X
  have hu : LocallyIntegrable u := locallyIntegrableOn_univ.mp h.1
  have hG : LocallyIntegrable G := locallyIntegrableOn_univ.mp h.2.1
  have hρ₁ : ContDiff ℝ 1 ρ := hρ.of_le (WithTop.coe_le_coe.mpr (by simp))
  ext x v
  have hd := (hρc.hasFDerivAt_convolution_right Bs hu hρ₁ x).fderiv
  have hGint := hρc.convolutionExists_right Bd hG hρ.continuous x
  have huint := (hρc.fderiv ℝ).convolutionExists_right B' hu (hρ₁.continuous_fderiv (by norm_num)) x
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y v
  let ψ (y : X) := ρ (x - y)
  have hψ : SmoothCompactlySupportedIn univ ψ :=
    ⟨hρ.comp (contDiff_const.sub contDiff_id), hρc.comp_homeomorph (Homeomorph.subLeft x),
      subset_univ _⟩
  have hψD (y : X) : fderiv ℝ ψ y v = -fderiv ℝ ρ (x - y) v := by
    have h₁ := (hρ₁.differentiable (by norm_num) (x - y)).hasFDerivAt
    have h₂ := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have heq := (h₁.comp y h₂).fderiv
    change (fderiv ℝ (ρ ∘ (x - ·)) y) v = _
    rw [heq]
    simp
  have hw := h.2.2 ψ hψ v
  simp_rw [hψD, neg_smul, integral_neg, neg_neg] at hw
  change (∫ y, ρ (x - y) • G y v) = ∫ y, fderiv ℝ ρ (x - y) v • u y at hw
  change (fderiv ℝ (u ⋆[Bs, volume] ρ) x) v = ((G ⋆[Bd, volume] ρ) x) v
  rw [hd]
  change ev (∫ y, B' (u y) (fderiv ℝ ρ (x - y))) = ev (∫ y, Bd (G y) (ρ (x - y)))
  rw [← ev.integral_comp_comm huint, ← ev.integral_comp_comm hGint]
  exact hw.symm

omit [CompleteSpace Y] in
theorem sobolevMollify_eq_integral {ρ : X → ℝ} (u : X → Y) (x : X) :
    sobolevMollify ρ u x = ∫ y, ρ y • u (x - y) := by
  let B : ℝ →L[ℝ] Y →L[ℝ] Y := ContinuousLinearMap.lsmul ℝ ℝ
  change (u ⋆[B.flip, volume] ρ) x = _
  rw [convolution_flip, convolution_def]
  rfl

omit [CompleteSpace Y] in
/-- Averaging with a nonnegative kernel of mass one is a contraction in
L² by Jensen's inequality, Haar invariance, and Tonelli's theorem. -/
theorem eLpNorm_sobolevMollify_le {ρ : X → ℝ} (hρ : Measurable ρ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) (hρ₁ : ∫ x, ρ x = 1)
    {u : X → Y} (hu : AEStronglyMeasurable u volume) :
    eLpNorm (sobolevMollify ρ u) 2 volume ≤ eLpNorm u 2 volume := by
  let vol : Measure X := volume
  let weight (y : X) := ENNReal.ofReal (ρ y)
  let ν := vol.withDensity weight
  have hw : Measurable weight := hρ.ennreal_ofReal
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ y, ENNReal.ofReal (ρ y)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hρi (.of_forall hρ₀), hρ₁, ENNReal.ofReal_one]⟩
  have hpoint (x : X) : ‖sobolevMollify ρ u x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y, ‖u (x - y)‖ₑ ^ (2 : ℝ) ∂ν := by
    let f (y : X) := ‖u (x - y)‖ₑ
    have hf : AEMeasurable f vol := hu.enorm.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant vol x)
    have hfν : AEMeasurable f ν := hf.mono_ac (withDensity_absolutelyContinuous _ _)
    have hfirst : ‖sobolevMollify ρ u x‖ₑ ≤ ∫⁻ y, f y ∂ν := calc
      _ ≤ ∫⁻ y, ‖ρ y • u (x - y)‖ₑ := by
        rw [sobolevMollify_eq_integral]
        exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, weight y * f y := by
        apply lintegral_congr
        intro y
        rw [enorm_smul, Real.enorm_of_nonneg (hρ₀ y)]
      _ = _ := (lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hf).symm
    have hCS : (∫⁻ y, f y ∂ν) ≤ (∫⁻ y, f y ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
        smul_eq_mul, one_mul] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hfν
          (g := fun _ => 1) aemeasurable_const
    have hsq := ENNReal.rpow_le_rpow (hfirst.trans hCS) (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    exact hsq
  have hm : AEMeasurable (fun xy : X × X => ‖u (xy.1 - xy.2)‖ₑ ^ (2 : ℝ)) (vol.prod ν) :=
    (hu.enorm.pow_const _).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant vol ν)
  have hsym (y : X) : (∫⁻ x, ‖u (x - y)‖ₑ ^ (2 : ℝ) ∂vol) =
      ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂vol := by
    let e := Homeomorph.subRight y
    have hpres : MeasurePreserving e vol vol := ⟨e.continuous.measurable,
      by
        change Measure.map (· - y) vol = vol
        simpa only [sub_eq_add_neg] using map_add_right_eq_self vol (-y)⟩
    exact hpres.lintegral_comp_emb e.measurableEmbedding (fun x => ‖u x‖ₑ ^ (2 : ℝ))
  have hconv : AEStronglyMeasurable (sobolevMollify ρ u) vol :=
    hu.convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip hρ.aestronglyMeasurable
  have htwo (f : X → Y) (hf : AEStronglyMeasurable f vol) :
      eLpNorm f 2 vol ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂vol :=
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [htwo _ hconv, htwo _ hu]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖u (x - y)‖ₑ ^ (2 : ℝ) ∂ν ∂vol := lintegral_mono hpoint
    _ = ∫⁻ y, ∫⁻ x, ‖u (x - y)‖ₑ ^ (2 : ℝ) ∂vol ∂ν := lintegral_lintegral_swap hm
    _ = _ := by simp only [hsym, lintegral_const, measure_univ, mul_one]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [CompleteSpace Y] in
private theorem sobolevMollify_sub {ρ : X → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    {u w : X → Y} (hu : LocallyIntegrable u) (hw : LocallyIntegrable w) :
    sobolevMollify ρ (u - w) = sobolevMollify ρ u - sobolevMollify ρ w := by
  let B : Y →L[ℝ] ℝ →L[ℝ] Y := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  funext x
  have huI := hρc.convolutionExists_right B hu hρ x
  have hwI := hρc.convolutionExists_right B hw hρ x
  change (∫ y, ρ (x - y) • (u y - w y)) = (∫ y, ρ (x - y) • u y) - ∫ y, ρ (x - y) • w y
  simp_rw [smul_sub]
  exact integral_sub huI hwI

omit [NormedSpace ℝ X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [CompleteSpace Y] in
private theorem sobolevMollify_support_subset {ρ : X → ℝ} (u : X → Y) :
    support (sobolevMollify ρ u) ⊆ support u + support ρ :=
  support_convolution_subset _

/-- Approximate identity estimate on a compactly supported continuous map.
The uniform continuity error is carried by a fixed compact set. -/
theorem exists_radius_eLpNorm_sobolevMollify_sub_lt_of_continuous {g : X → Y}
    (hg : Continuous g) (hgc : HasCompactSupport g) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {ρ : X → ℝ}, support ρ ⊆ ball 0 r →
      (∀ y, 0 ≤ ρ y) → (∫ y, ρ y) = 1 → eLpNorm (sobolevMollify ρ g - g) 2 volume < ε := by
  classical
  let K := tsupport g + closedBall (0 : X) 1
  have hK : IsCompact K := hgc.isCompact.add (isCompact_closedBall _ _)
  let C := (volume K) ^ (2 : ℝ)⁻¹
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  obtain ⟨d, hd, hdB⟩ := ENNReal.exists_pos_mul_lt hC hε.ne'
  let t := (min d 1).toReal
  have ht : 0 < t := ENNReal.toReal_pos (lt_min hd zero_lt_one).ne'
    (ne_top_of_le_ne_top (by simp) (min_le_right _ _))
  have htB : C * ENNReal.ofReal t < ε := by
    change C * ENNReal.ofReal ((min d 1).toReal) < ε
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (min_le_right _ _)), mul_comm]
    have hmin : min d 1 * C ≤ d * C := by gcongr; exact min_le_left d 1
    exact hmin.trans_lt hdB
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) t ht
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro ρ hρ hρ₀ hρ₁
  have hρB : support ρ ⊆ closedBall (0 : X) 1 :=
    hρ.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _)))
  have hconvK : support (sobolevMollify ρ g) ⊆ K :=
    (sobolevMollify_support_subset g).trans (add_subset_add subset_closure hρB)
  have hgK : support g ⊆ K := fun x hx =>
    ⟨x, subset_closure hx, 0, mem_closedBall_self zero_le_one, add_zero _⟩
  have hsubK : support (sobolevMollify ρ g - g) ⊆ K := by
    intro x hx
    by_contra hn
    have h₁ : sobolevMollify ρ g x = 0 := notMem_support.mp (fun h => hn (hconvK h))
    have h₂ : g x = 0 := notMem_support.mp (fun h => hn (hgK h))
    exact hx (by simp [h₁, h₂])
  have hpoint (x : X) : ‖(sobolevMollify ρ g - g) x‖ ≤ t := by
    rw [Pi.sub_apply, ← dist_eq_norm]
    let B : ℝ →L[ℝ] Y →L[ℝ] Y := ContinuousLinearMap.lsmul ℝ ℝ
    change dist ((g ⋆[B.flip, volume] ρ) x) (g x) ≤ t
    rw [convolution_flip]
    exact dist_convolution_le ht.le hρ hρ₀ hρ₁ hg.aestronglyMeasurable
      (fun y hy => (hdist (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))).le)
  have hρi := integrable_of_integral_eq_one hρ₁
  have hconv : AEStronglyMeasurable (sobolevMollify ρ g) volume :=
    hg.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip
      hρi.aestronglyMeasurable
  have hmeas := hconv.sub hg.aestronglyMeasurable
  have hbound := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict K) hmeas.restrict
    (.of_forall hpoint)
  rw [eLpNorm_restrict_eq_of_support_subset hmeas hsubK, Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
    at hbound
  exact hbound.trans_lt htB

omit [CompleteSpace Y] in
private theorem memLp_sobolevMollify_two {ρ : X → ℝ} (hρ : Continuous ρ) (_hρc : HasCompactSupport ρ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ₁ : ∫ x, ρ x = 1)
    {u : X → Y} (hu : MemLp u 2 volume) : MemLp (sobolevMollify ρ u) 2 volume := by
  exact (eLpNorm_sobolevMollify_le hρ.measurable hρ₀ (integrable_of_integral_eq_one hρ₁) hρ₁
    hu.aestronglyMeasurable).trans_lt hu.eLpNorm_lt_top

/-- Mass-one kernels with shrinking support approximate any L² map in L². -/
theorem exists_radius_eLpNorm_sobolevMollify_sub_lt {u : X → Y} (hu : MemLp u 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {ρ : X → ℝ}, Continuous ρ → HasCompactSupport ρ →
      support ρ ⊆ ball 0 r → (∀ y, 0 ≤ ρ y) → (∫ y, ρ y) = 1 →
        eLpNorm (sobolevMollify ρ u - u) 2 volume < ENNReal.ofReal ε := by
  let c := ENNReal.ofReal (ε / 4)
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨g, hgc, hug, hg, hgLp⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hc.ne'
  obtain ⟨r, hr, happrox⟩ := exists_radius_eLpNorm_sobolevMollify_sub_lt_of_continuous hg hgc hc
  refine ⟨r, hr, ?_⟩
  intro ρ hρ hρc hρs hρ₀ hρ₁
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hsum : sobolevMollify ρ u - u = sobolevMollify ρ (u - g) + (sobolevMollify ρ g - g) + (g - u) := by
    rw [sobolevMollify_sub hρ hρc (hu.locallyIntegrable htwo) (hgLp.locallyIntegrable htwo)]
    abel
  have hgu : eLpNorm (g - u) 2 volume ≤ c := by rwa [eLpNorm_sub_comm]
  have hρi := integrable_of_integral_eq_one hρ₁
  have hE := (eLpNorm_sobolevMollify_le hρ.measurable hρ₀ hρi hρ₁ (hu.sub hgLp).aestronglyMeasurable).trans hug
  rw [hsum]
  calc
    _ ≤ eLpNorm (sobolevMollify ρ (u - g) + (sobolevMollify ρ g - g)) 2 volume + eLpNorm (g - u) 2 volume :=
      eLpNorm_add_le htwo
    _ ≤ (eLpNorm (sobolevMollify ρ (u - g)) 2 volume + eLpNorm (sobolevMollify ρ g - g) 2 volume) + c :=
      add_le_add (eLpNorm_add_le htwo) hgu
    _ ≤ c + c + c := add_le_add (add_le_add hE (happrox hρs hρ₀ hρ₁).le) le_rfl
    _ < ENNReal.ofReal ε := by
      dsimp only [c]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith)

/-- A globally defined Sobolev map with compact support inside an open set
belongs to the zero-trace space on that set. Both the map and its weak
gradient are approximated by the same smooth compactly supported convolution. -/
theorem HasW1pGradient.hasW12ZeroGradient_of_hasCompactSupport {U : Set X}
    (hU : IsOpen U) {u : X → Y} {G : X → X →L[ℝ] Y}
    (hu : HasW1pGradient 2 univ u G) (hcomp : HasCompactSupport u) (hUu : tsupport u ⊆ U) :
    HasW1pZeroGradient 2 U u G := by
  have huLp : MemLp u 2 (volume : Measure X) := by simpa only [Measure.restrict_univ] using hu.1
  have hGLp : MemLp G 2 (volume : Measure X) := by simpa only [Measure.restrict_univ] using hu.2.1
  refine ⟨⟨huLp.mono_measure Measure.restrict_le_self, hGLp.mono_measure Measure.restrict_le_self,
    hu.2.2.mono (subset_univ _)⟩, ?_⟩
  intro ε hε
  obtain ⟨b, hb, hbε⟩ := exists_between hε
  have hbt : b ≠ ⊤ := ne_top_of_lt hbε
  have hbr : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbt
  obtain ⟨δ, hδ, hδU⟩ := hcomp.isCompact.exists_cthickening_subset_open hU hUu
  obtain ⟨r₁, hr₁, huLim⟩ := exists_radius_eLpNorm_sobolevMollify_sub_lt huLp hbr
  obtain ⟨r₂, hr₂, hGLim⟩ := exists_radius_eLpNorm_sobolevMollify_sub_lt hGLp hbr
  let r := min δ (min r₁ r₂)
  have hr : 0 < r := lt_min hδ (lt_min hr₁ hr₂)
  let bump : ContDiffBump (0 : X) := ⟨r / 2, r, by positivity, by linarith⟩
  let ρ := bump.normed volume
  have hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ := bump.contDiff_normed
  have hρc : HasCompactSupport ρ := bump.hasCompactSupport_normed (μ := volume)
  have hρs : support ρ = ball 0 r := bump.support_normed_eq (μ := volume)
  have hρ₀ : ∀ x, 0 ≤ ρ x := bump.nonneg_normed
  have hρ₁ : ∫ x, ρ x = 1 := bump.integral_normed (μ := volume)
  let w := sobolevMollify ρ u
  let K := tsupport u + closedBall (0 : X) r
  have hK : IsCompact K := hcomp.isCompact.add (isCompact_closedBall _ _)
  have hwK : tsupport w ⊆ K := by
    apply closure_minimal _ hK.isClosed
    exact (sobolevMollify_support_subset u).trans
      (add_subset_add subset_closure (hρs.subset.trans ball_subset_closedBall))
  have hKU : K ⊆ U := by
    rintro x ⟨y, hy, z, hz, rfl⟩
    apply hδU
    apply mem_cthickening_of_dist_le _ y _ _ hy
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hz).trans (min_le_left _ _)
  have hw : SmoothCompactlySupportedIn U w := ⟨
    contDiff_sobolevMollify hρ hρc (huLp.locallyIntegrable (by norm_num)),
    hK.of_isClosed_subset (isClosed_tsupport _) hwK, hwK.trans hKU⟩
  have hwD := fderiv_sobolevMollify_of_hasWeakFDerivOn_univ hρ hρc hu.2.2
  have e₁ : eLpNorm (w - u) 2 volume < b := by
    rw [← ENNReal.ofReal_toReal hbt]
    exact huLim hρ.continuous hρc (hρs.subset.trans
      (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))) hρ₀ hρ₁
  have e₂ : eLpNorm (sobolevMollify ρ G - G) 2 volume < b := by
    rw [← ENNReal.ofReal_toReal hbt]
    exact hGLim hρ.continuous hρc (hρs.subset.trans
      (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))) hρ₀ hρ₁
  refine ⟨w, hw, (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (e₁.trans hbε), ?_⟩
  rw [show fderiv ℝ w = sobolevMollify ρ G from hwD]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (e₂.trans hbε)

end Convolution

end FatSingularSets
