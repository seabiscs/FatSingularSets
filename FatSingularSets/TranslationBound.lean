module

public import FatSingularSets.DifferenceQuotient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Uniform L² bounds on difference quotients

The difference of a Sobolev map under translation is bounded in L² by
step length times the L² norm of the weak gradient. Together with the
interior Caccioppoli estimate this controls the gradient quotients.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace FatSingularSets

section Translation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] in
private theorem translationDifference_eq_segment_integral {u : X → Y}
    (hu : ContDiff ℝ 1 u) (x h : X) :
    translationDifference h u x = ∫ t in (0 : ℝ)..1, fderiv ℝ u (x + t • h) h := by
  let f (t : ℝ) := u (x + t • h)
  let D (t : ℝ) := fderiv ℝ u (x + t • h) h
  have hd (t : ℝ) : HasDerivAt f (D t) t := by
    have hline : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa only [one_smul, id_eq] using (((hasDerivAt_id t).smul_const h).const_add x)
    exact ((hu.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t hline
  have hc : Continuous D := (ContinuousLinearMap.apply ℝ Y h).continuous.comp
    ((hu.continuous_fderiv (by norm_num)).comp (continuous_const.add (continuous_id.smul continuous_const)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)
    (a := 0) (b := 1)
  simpa only [translationDifference, f, D, zero_smul, one_smul, add_zero] using he.symm

/-- The translation estimate for a continuously differentiable map follows
from averaging its derivative along parallel line segments. -/
theorem eLpNorm_translationDifference_le_of_contDiff {u : X → Y}
    (hu : ContDiff ℝ 1 u) (h : X) :
    eLpNorm (translationDifference h u) 2 volume ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ u) 2 volume := by
  let τ : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure τ := ⟨by
    change (volume.restrict (Ioc (0 : ℝ) 1)) univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  have hDer := hu.continuous_fderiv (by norm_num)
  let f (x : X) (t : ℝ) := fderiv ℝ u (x + t • h)
  let T (x : X) (t : ℝ) := ‖f x t‖ₑ ^ (2 : ℝ)
  have hf (x : X) : Continuous (f x) := hDer.comp (continuous_const.add
    (continuous_id.smul continuous_const))
  have hpoint (x : X) : ‖translationDifference h u x‖ₑ ^ (2 : ℝ) ≤
      ‖h‖ₑ ^ (2 : ℝ) * ∫⁻ t, T x t ∂τ := by
    have hFTC : translationDifference h u x = ∫ t, f x t h ∂τ := by
      rw [translationDifference_eq_segment_integral hu, intervalIntegral.integral_of_le zero_le_one]
    have hInt : ‖translationDifference h u x‖ₑ ≤
        ‖h‖ₑ * ∫⁻ t, ‖f x t‖ₑ ∂τ := by
      rw [hFTC, ← lintegral_const_mul' ‖h‖ₑ _ (by finiteness)]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
      simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖h‖]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _)
    have hCS : (∫⁻ t, ‖f x t‖ₑ ∂τ) ≤ (∫⁻ t, T x t ∂τ) ^ (1 / (2 : ℝ)) := by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
        one_mul] using ENNReal.lintegral_mul_le_Lp_mul_Lq τ Real.HolderConjugate.two_two
          (hf x).enorm.aemeasurable (g := fun _ => 1) aemeasurable_const
    have hmul : ‖h‖ₑ * (∫⁻ t, ‖f x t‖ₑ ∂τ) ≤
        ‖h‖ₑ * (∫⁻ t, T x t ∂τ) ^ (1 / (2 : ℝ)) := by gcongr
    have hb := ENNReal.rpow_le_rpow (hInt.trans hmul)
      (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at hb
    exact hb
  have hm : AEMeasurable (uncurry T) ((volume : Measure X).prod τ) :=
    (ENNReal.continuous_rpow_const.comp
      (hDer.comp (continuous_fst.add (continuous_snd.smul continuous_const))).enorm).measurable.aemeasurable
  have hcontinuous : Continuous (translationDifference h u) :=
    (hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous
  have hnorm : eLpNorm (translationDifference h u) 2 volume ^ (2 : ℝ) =
      ∫⁻ x, ‖translationDifference h u x‖ₑ ^ (2 : ℝ) :=
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hcontinuous.aestronglyMeasurable
  have hnorm' : eLpNorm (fderiv ℝ u) 2 volume ^ (2 : ℝ) =
      ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) :=
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hDer.aestronglyMeasurable
  have hsym (t : ℝ) : (∫⁻ x, T x t) = ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) := by
    let e := Homeomorph.addRight (t • h)
    have hp : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
      map_add_right_eq_self volume _⟩
    exact hp.lintegral_comp_emb e.measurableEmbedding (fun x => ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ))
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [hnorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hnorm']
  calc
    _ ≤ ∫⁻ x, ‖h‖ₑ ^ (2 : ℝ) * (∫⁻ t, T x t ∂τ) := lintegral_mono hpoint
    _ = ‖h‖ₑ ^ (2 : ℝ) * ∫⁻ x, ∫⁻ t, T x t ∂τ :=
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
    _ = _ := by
      rw [lintegral_lintegral_swap hm]
      simp only [hsym, lintegral_const, measure_univ, mul_one]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ Y] [CompleteSpace Y] in
/-- Translation differences are at most twice the L² norm. This is the
continuity estimate used when replacing a map by its smooth approximants. -/
theorem eLpNorm_translationDifference_le_add {u : X → Y}
    (hu : AEStronglyMeasurable u volume) (h : X) :
    eLpNorm (translationDifference h u) 2 volume ≤ eLpNorm u 2 volume + eLpNorm u 2 volume := by
  let e := Homeomorph.addRight h
  have hp : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
    map_add_right_eq_self volume _⟩
  change eLpNorm (u ∘ e - u) 2 volume ≤ _
  refine (eLpNorm_sub_le (p := 2) (by norm_num)).trans_eq ?_
  rw [eLpNorm_comp_measurePreserving hu hp]

/-- The L² difference-quotient estimate for a global weak gradient. It
passes the smooth estimate to the limit by the checked mollification
identity and the contraction of the mollifier on the weak gradient. -/
theorem HasW1pGradient.eLpNorm_translationDifference_le {u : X → Y} {G : X → X →L[ℝ] Y}
    (hu : HasW1pGradient 2 univ u G) (h : X) :
    eLpNorm (translationDifference h u) 2 volume ≤ ‖h‖ₑ * eLpNorm G 2 volume := by
  have huLp : MemLp u 2 (volume : Measure X) := by simpa only [Measure.restrict_univ] using hu.1
  have hGLp : MemLp G 2 (volume : Measure X) := by simpa only [Measure.restrict_univ] using hu.2.1
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let e := Homeomorph.addRight h
  have hpres : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
    map_add_right_eq_self volume _⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let ε' := (ε : ℝ) / 4
  have hε' : 0 < ε' := div_pos hε (by norm_num)
  obtain ⟨r, hr, happrox⟩ := exists_radius_eLpNorm_sobolevMollify_sub_lt huLp hε'
  let bump : ContDiffBump (0 : X) := ⟨r / 2, r, by positivity, by linarith⟩
  let ρ := bump.normed volume
  let w := sobolevMollify ρ u
  have hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ := bump.contDiff_normed
  have hρc : HasCompactSupport ρ := bump.hasCompactSupport_normed (μ := volume)
  have hρs : support ρ ⊆ ball 0 r := (bump.support_normed_eq (μ := volume)).subset
  have hρ₀ : ∀ x, 0 ≤ ρ x := bump.nonneg_normed
  have hρ₁ : ∫ x, ρ x = 1 := bump.integral_normed (μ := volume)
  have hρi : Integrable ρ := integrable_of_integral_eq_one hρ₁
  have hw : ContDiff ℝ 1 w := contDiff_sobolevMollify (hρ.of_le
    (WithTop.coe_le_coe.mpr (by simp))) hρc (huLp.locallyIntegrable hp)
  have hwD : fderiv ℝ w = sobolevMollify ρ G :=
    fderiv_sobolevMollify_of_hasWeakFDerivOn_univ hρ hρc hu.2.2
  have hD := eLpNorm_translationDifference_le_of_contDiff hw h
  rw [hwD] at hD
  have hbound : eLpNorm (translationDifference h w) 2 volume ≤ ‖h‖ₑ * eLpNorm G 2 volume :=
    hD.trans (by
      gcongr
      exact eLpNorm_sobolevMollify_le hρ.continuous.measurable hρ₀ hρi hρ₁ hGLp.aestronglyMeasurable)
  have herr : eLpNorm (u - w) 2 volume ≤ ENNReal.ofReal ε' := by
    rw [eLpNorm_sub_comm]
    exact (happrox hρ.continuous hρc hρs hρ₀ hρ₁).le
  have hwmeas : AEStronglyMeasurable w volume := hw.continuous.aestronglyMeasurable
  have hmeasDiff (f : X → Y) (hf : AEStronglyMeasurable f volume) :
      AEStronglyMeasurable (translationDifference h f) volume := by
    change AEStronglyMeasurable (f ∘ e - f) volume
    exact ((hpres.aestronglyMeasurable_comp_iff e.measurableEmbedding).mpr hf).sub hf
  have hsum : translationDifference h u =
      translationDifference h w + translationDifference h (u - w) := by
    funext x
    simp only [translationDifference, Pi.add_apply, Pi.sub_apply]
    abel
  rw [hsum]
  calc
    _ ≤ eLpNorm (translationDifference h w) 2 volume +
        eLpNorm (translationDifference h (u - w)) 2 volume :=
      eLpNorm_add_le hp
    _ ≤ ‖h‖ₑ * eLpNorm G 2 volume + (ENNReal.ofReal ε' + ENNReal.ofReal ε') :=
      add_le_add hbound ((eLpNorm_translationDifference_le_add
        (huLp.aestronglyMeasurable.sub hwmeas) h).trans (add_le_add herr herr))
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.ofReal_add hε'.le hε'.le]
      apply ENNReal.ofReal_le_coe.mpr
      dsimp only [ε']
      have hεr : 0 < (ε : ℝ) := hε
      linarith only [hεr]

end Translation

private theorem eLpNorm_two_sq_eq_ofReal_integral {X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X} {f : X → Y}
    (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num)
    hf.aestronglyMeasurable
  have h' : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := h
  rw [h', ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (p := 2) (by decide))
      (.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The interior gradient differences are bounded in L² by a constant times
the length of the step. The two fixed cutoffs serve to localize the estimate:
the larger cutoff is one on both copies of the smaller test domain. -/
theorem IsLocalMinimizer.eLpNorm_gradient_translationDifference_le {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U V : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω)
    {η χ : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η)
    (hχ : SmoothCompactlySupportedIn V χ) {B : ℝ} (hB : ∀ x, ‖fderiv ℝ η x‖ ≤ B) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Euclidean n, (· + h) '' closure U ⊆ Ω →
      (∀ x ∈ U, χ x = 1 ∧ χ (x + h) = 1) →
      eLpNorm (fun x => η x • gradientMatrix (translationDifference h G x)) 2
        (volume.restrict U) ≤ C * ‖h‖ₑ := by
  let w (x : Euclidean n) := χ x • u x
  let H (x : Euclidean n) := χ x • G x + (fderiv ℝ χ x).smulRight (u x)
  let M := gradientMatrixCLM n N
  let A := (2 * L ^ 2 / ν) * (‖M‖ * B) ^ 2 / (ν / 2)
  have hν := hF.1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := ENNReal.ofReal A ^ (1 / (2 : ℝ))
  have hVbase : HasW1pGradient 2 V u G := by
    obtain ⟨hu₀, hG₀⟩ := hmin.1.2 _ hVc hVΩ
    exact ⟨hu₀.mono_measure (Measure.restrict_mono subset_closure le_rfl),
      hG₀.mono_measure (Measure.restrict_mono subset_closure le_rfl),
      hmin.1.1.mono (subset_closure.trans hVΩ)⟩
  have hw : HasW1pGradient 2 univ w H := hVbase.smooth_cutoff_smul_global hV hχ
  have hHLp : MemLp H 2 (volume : Measure (Euclidean n)) := by
    simpa only [Measure.restrict_univ] using hw.2.1
  refine ⟨K * eLpNorm H 2 volume,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      hHLp.eLpNorm_lt_top.ne, ?_⟩
  intro h hshift hχone
  let μ : Measure (Euclidean n) := volume.restrict U
  let P (x : Euclidean n) := η x • M (translationDifference h G x)
  let v := translationDifference h u
  obtain ⟨hv, hδG⟩ := hmin.1.translationDifference_memLp hU hUc hUΩ h hshift
  have hD : MemLp (fun x => M (translationDifference h G x)) 2 μ :=
    hδG.continuousLinearMap_comp M
  obtain ⟨Bη, hBη⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  have hP : MemLp P 2 μ := hD.of_le_mul
    (hη.1.continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable)
    (.of_forall fun x => by
      change ‖η x • M (translationDifference h G x)‖ ≤ Bη * ‖M (translationDifference h G x)‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hBη x) (norm_nonneg _))
  have hEq : v =ᵐ[μ] translationDifference h w := by
    apply (ae_restrict_iff' hU.measurableSet).mpr
    exact .of_forall fun x hx => by
      obtain ⟨h₁, h₂⟩ := hχone x hx
      simp [v, w, translationDifference, h₁, h₂]
  have htr : eLpNorm v 2 μ ≤ ‖h‖ₑ * eLpNorm H 2 volume :=
    (eLpNorm_congr_ae hEq).le.trans
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hw.eLpNorm_translationDifference_le h))
  have henergy := hmin.caccioppoli_difference hF hΩ hU hUc hUΩ h hshift hη hB
  have hi : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ A * ∫ x, ‖v x‖ ^ 2 ∂μ := by
    have hpos : 0 < ν / 2 := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    change (ν / 2) * (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ (ν / 2) * (A * ∫ x, ‖v x‖ ^ 2 ∂μ)
    refine henergy.trans_eq ?_
    dsimp only [A, M, v, μ]
    field_simp [hν.ne']
  have hPbound : eLpNorm P 2 μ ≤ K * eLpNorm v 2 μ := by
    apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
    rw [eLpNorm_two_sq_eq_ofReal_integral hP,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      eLpNorm_two_sq_eq_ofReal_integral hv]
    dsimp only [K]
    rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal hi
  change eLpNorm P 2 μ ≤ _
  refine hPbound.trans ?_
  calc
    _ ≤ K * (‖h‖ₑ * eLpNorm H 2 volume) := by gcongr
    _ = _ := by ac_rfl

/-- Every interior point has a ball on which all sufficiently short gradient
quotients are uniformly bounded in L², with no cutoff or admissibility
assumption on the minimizer. -/
theorem IsLocalMinimizer.exists_ball_eLpNorm_gradient_translationDifference_le {n N : ℕ}
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {x₀ : Euclidean n} (hx₀ : x₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ Ω ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ h : Euclidean n, ‖h‖ < r →
        eLpNorm (fun x => gradientMatrix (translationDifference h G x)) 2
          (volume.restrict (ball x₀ r)) ≤ C * ‖h‖ₑ := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r := R / 8
  have hr : 0 < r := by positivity
  have hr₂ : 2 * r < R := by dsimp [r]; linarith
  have hr₃ : 3 * r < R := by dsimp [r]; linarith
  have hr₄ : 4 * r < R := by dsimp [r]; linarith
  let U := ball x₀ (2 * r)
  let V := ball x₀ (4 * r)
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := isOpen_ball
  have hUcball : closure U ⊆ closedBall x₀ (2 * r) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hVcball : closure V ⊆ closedBall x₀ (4 * r) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hUc : IsCompact (closure U) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hUcball
  have hVc : IsCompact (closure V) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hVcball
  have hUΩ : closure U ⊆ Ω := hUcball.trans ((closedBall_subset_ball hr₂).trans hRΩ)
  have hVΩ : closure V ⊆ Ω := hVcball.trans ((closedBall_subset_ball hr₄).trans hRΩ)
  let η : ContDiffBump x₀ := ⟨r, 3 * r / 2, hr, by linarith⟩
  let χ : ContDiffBump x₀ := ⟨3 * r, 7 * r / 2, by positivity, by linarith⟩
  have hη : SmoothCompactlySupportedIn U η := ⟨η.contDiff, η.hasCompactSupport, by
    rw [η.tsupport_eq]; exact closedBall_subset_ball (by dsimp [η]; linarith)⟩
  have hχ : SmoothCompactlySupportedIn V χ := ⟨χ.contDiff, χ.hasCompactSupport, by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by dsimp [χ]; linarith)⟩
  have hηC : ContDiff ℝ 1 η := η.contDiff
  obtain ⟨B, hB⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hηC.continuous_fderiv (by norm_num))
  obtain ⟨C, hC, hbound⟩ := hmin.eLpNorm_gradient_translationDifference_le
    hF hΩ hU hUc hUΩ hV hVc hVΩ hη hχ hB
  have hrU : ball x₀ r ⊆ U := ball_subset_ball (by linarith)
  refine ⟨r, hr, hrU.trans (subset_closure.trans hUΩ), C, hC, ?_⟩
  intro h hh
  have hdist (y : Euclidean n) (hy : y ∈ closedBall x₀ (2 * r)) :
      dist (y + h) x₀ < 3 * r := by
    have h₁ := dist_triangle (y + h) y x₀
    have h₂ : dist (y + h) y = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    rw [h₂] at h₁
    linarith only [h₁, mem_closedBall.mp hy, hh]
  have hshift : (· + h) '' closure U ⊆ Ω := by
    rintro z ⟨y, hy, rfl⟩
    exact hRΩ (mem_ball.mpr ((hdist y (hUcball hy)).trans hr₃))
  have hχone (y : Euclidean n) (hy : y ∈ U) : χ y = 1 ∧ χ (y + h) = 1 := by
    have hy' : y ∈ closedBall x₀ (2 * r) := ball_subset_closedBall hy
    exact ⟨χ.one_of_mem_closedBall (closedBall_subset_closedBall (by
      dsimp [χ]; linarith) hy'), χ.one_of_mem_closedBall (mem_closedBall.mpr (hdist y hy').le)⟩
  have heq : (fun y => gradientMatrix (translationDifference h G y)) =ᵐ[volume.restrict (ball x₀ r)]
      (fun y => η y • gradientMatrix (translationDifference h G y)) := by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    exact .of_forall fun y hy => by
      change gradientMatrix (translationDifference h G y) =
        η y • gradientMatrix (translationDifference h G y)
      rw [η.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  rw [eLpNorm_congr_ae heq]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hrU le_rfl)).trans (hbound h hshift hχone)

end FatSingularSets
