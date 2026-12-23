module

public import FatSingularSets.LinearComparisonError
public import FatSingularSets.LinearSystemExcess
public import FatSingularSets.LinearSystemScaling
public import FatSingularSets.MatrixRegularity
public import FatSingularSets.NullStationarity

@[expose] public section

/-! One-scale Schauder estimate for a linear system with Hölder coefficients. -/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace FatSingularSets

/-- The weak divergence-form equation with variable coefficients and a flux on
its right-hand side. -/
def SolvesVariableLinearSystem {n N : ℕ}
    (A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ)
    (f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ)
    (Ω : Set (Euclidean n)) (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Prop :=
  ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
    (∫ x in Ω, A x (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) =
      ∫ x in Ω, f x (gradientMatrix (fderiv ℝ φ x))

private theorem continuousOn_of_dist_holder {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {U : Set X} {F : X → Y} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist (F x) (F y) ≤ C * dist x y ^ β) : ContinuousOn F U := by
  have hH : HolderOnWith (NNReal.mk C hC) (Real.toNNReal β) F U := by
    intro x hx y hy
    have hb := ENNReal.ofReal_le_ofReal (h x hx y hy)
    rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le,
      ← edist_dist, ← edist_dist, ENNReal.ofReal_eq_coe_nnreal hC] at hb
    simpa only [Real.coe_toNNReal _ hβ.le] using hb
  exact hH.continuousOn (Real.toNNReal_pos.mpr hβ)

private theorem aestronglyMeasurable_apply_field {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {A : X → E →L[ℝ] F} {u : X → E}
    (hA : AEStronglyMeasurable A μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => A x (u x)) μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂ hA hu

private theorem affine_hasW12Gradient_ball {n N : ℕ} (T : Euclidean n →L[ℝ] Euclidean N)
    (x : Euclidean n) (r : ℝ) :
    HasW1pGradient 2 (ball x r) T (fun _ => T) := by
  let μ := volume.restrict (ball x r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hLp : MemLp T 2 μ := by
    refine MemLp.of_le_mul (c := ‖T‖ * (‖x‖ + r)) (memLp_const (μ := μ) (1 : ℝ))
      T.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) isOpen_ball.measurableSet] with z hz
    have hz' : ‖z‖ ≤ ‖x‖ + r := by
      have hd : ‖z - x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
      have haalt := norm_add_le (z - x) x
      rw [sub_add_cancel] at haalt
      linarith
    calc
      ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      _ ≤ ‖T‖ * (‖x‖ + r) := mul_le_mul_of_nonneg_left hz' (norm_nonneg T)
      _ = (‖T‖ * (‖x‖ + r)) * ‖(1 : ℝ)‖ := by simp
  exact ⟨hLp, memLp_const _, by
    have hid : fderiv ℝ (⇑T) = fun _ => T := funext fun _ => T.fderiv
    rw [← hid]
    exact HasWeakFDerivOn.of_contDiffOn isOpen_ball T.contDiff.contDiffOn⟩

set_option synthInstance.maxHeartbeats 100000 in
private theorem integral_constantFlux_smoothTest_eq_zero {n N : ℕ}
    {U : Set (Euclidean n)} {φ : Euclidean n → Euclidean N}
    (hφ : SmoothCompactlySupportedIn U φ) (Q : GradientMatrix N n →L[ℝ] ℝ) :
    (∫ x in U, Q (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  let B := Q.comp (gradientMatrixCLM n N)
  have hint : IntegrableOn (fderiv ℝ φ) U :=
    ((hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv (𝕜 := ℝ))).integrableOn
  change (∫ x in U, B (fderiv ℝ φ x)) = 0
  rw [B.integral_comp_comm hint, integral_fderiv_smoothTest_eq_zero hφ, map_zero]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The additive comparison estimate allows a nonzero flux error even when the
large-ball excess is zero. -/
private theorem ballExcess_sq_le_of_additive_comparison {n N : ℕ} {x : Euclidean n}
    {r θ C D : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C)
    {F l : Euclidean n → GradientMatrix N n}
    (hF : MemLp F 2 (volume.restrict (ball x r)))
    (hl : MemLp l 2 (volume.restrict (ball x r))) (a : GradientMatrix N n)
    (hosc : (∫ y in ball x (θ * r), ‖l y - a‖ ^ 2) ≤
      C * θ ^ (n + 2) * (∫ y in ball x r, ‖l y‖ ^ 2))
    (herr : (∫ y in ball x r, ‖l y - (F y - ballAverage volume F x r)‖ ^ 2) ≤
      (volume : Measure (Euclidean n)).real (ball x r) * D ^ 2) :
    ballExcess volume F x (θ * r) ^ 2 ≤
      4 * C * θ ^ 2 * ballExcess volume F x r ^ 2 +
        (4 * C * θ ^ 2 + 2 * θ⁻¹ ^ n) * D ^ 2 := by
  let B := ball x r
  let S := ball x (θ * r)
  let V := (volume : Measure (Euclidean n)).real B
  let W := (volume : Measure (Euclidean n)).real S
  let m := ballAverage volume F x r
  let g (y : Euclidean n) := F y - m
  let E := ballExcess volume F x r
  have hsub : S ⊆ B := ball_subset_ball (mul_le_of_le_one_left hr.le hθ₁)
  have hSμ : volume.restrict S ≤ volume.restrict B := Measure.restrict_mono hsub le_rfl
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_ne_top
  have hW : 0 < W := ENNReal.toReal_pos (measure_ball_pos volume x (mul_pos hθ hr)).ne' measure_ball_ne_top
  have hg : MemLp g 2 (volume.restrict B) := hF.sub (memLp_const (μ := volume.restrict B) m)
  have hd : MemLp (l - g) 2 (volume.restrict B) := hl.sub hg
  have heq : (∫ y in B, ‖g y‖ ^ 2) = V * E ^ 2 := by
    change (∫ y in B, ‖g y‖ ^ 2) = V * ballExcess volume F x r ^ 2
    rw [ballExcess_sq_eq_average, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hnorm : (∫ y in B, ‖l y‖ ^ 2) ≤ 2 * (V * E ^ 2) + 2 * (V * D ^ 2) := by
    have h := integral_norm_sq_add_le hg hd
    change (∫ y in B, ‖g y + (l y - g y)‖ ^ 2) ≤
      2 * (∫ y in B, ‖g y‖ ^ 2) + 2 * (∫ y in B, ‖l y - g y‖ ^ 2) at h
    simp_rw [add_sub_cancel, heq] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (by norm_num)))
  have herrS : (∫ y in S, ‖g y - l y‖ ^ 2) ≤ V * D ^ 2 := by
    simp_rw [norm_sub_rev (g _) (l _)]
    exact (setIntegral_mono_set (hd.integrable_norm_pow (p := 2) (by decide))
      (.of_forall fun _ => sq_nonneg _) (.of_forall hsub)).trans herr
  have hnear : (∫ y in S, ‖F y - (m + a)‖ ^ 2) ≤
      2 * (V * D ^ 2) + 2 * (C * θ ^ (n + 2) * (2 * (V * E ^ 2) + 2 * (V * D ^ 2))) := by
    have hlS := hl.mono_measure hSμ
    have h := integral_norm_sq_add_le ((hg.mono_measure hSμ).sub hlS) (hlS.sub (memLp_const a))
    change (∫ y in S, ‖g y - l y + (l y - a)‖ ^ 2) ≤ _ at h
    have he (y : Euclidean n) : g y - a = F y - (m + a) := by dsimp [g]; abel
    simp_rw [sub_add_sub_cancel, he] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left herrS (by norm_num))
      (mul_le_mul_of_nonneg_left (hosc.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
        (by norm_num)))
  have hmin := integral_sq_sub_average_le (hF.mono_measure hSμ) (m + a)
  have hratio : V / W = θ⁻¹ ^ n := by
    simpa only [V, W, B, S, finrank_euclideanSpace_fin] using
      measureReal_ball_div_mul (volume : Measure (Euclidean n)) x x hr hθ
  have hinv : W⁻¹ * V = θ⁻¹ ^ n := by rw [mul_comm, ← div_eq_mul_inv, hratio]
  have hpow : θ⁻¹ ^ n * θ ^ (n + 2) = θ ^ 2 := by
    rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ.ne', one_pow, one_mul]
  rw [ballExcess_sq_eq_average]
  change W⁻¹ * (∫ y in S, ‖F y - (⨍ z in S, F z)‖ ^ 2) ≤ _
  refine (mul_le_mul_of_nonneg_left (hmin.trans hnear) (inv_nonneg.mpr hW.le)).trans_eq ?_
  calc
    _ = (W⁻¹ * V) * (2 * D ^ 2 + 4 * C * θ ^ (n + 2) * (E ^ 2 + D ^ 2)) := by ring
    _ = _ := by
      rw [hinv]
      calc
        _ = 2 * θ⁻¹ ^ n * D ^ 2 + 4 * C * (θ⁻¹ ^ n * θ ^ (n + 2)) * (E ^ 2 + D ^ 2) := by ring
        _ = _ := by rw [hpow]; ring

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Freeze the coefficients at the center and subtract the mean gradient before
solving the homogeneous comparison problem. -/
private theorem exists_variable_frozenComparison {n N : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Euclidean n)}
    {A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hsol : SolvesVariableLinearSystem A f Ω G)
    (hA : ContinuousOn A Ω) (hf : ContinuousOn f Ω)
    {x : Euclidean n} {r ν δ : ℝ} (hr : 0 < r) (hν : 0 < ν) (hδ : 0 ≤ δ)
    (hell : ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    (hsub : ball x r ⊆ Ω) (hu : HasW1pGradient 2 (ball x r) u G)
    (hAδ : ∀ y ∈ ball x r, ‖A y - A x‖ ≤ δ)
    (hfδ : ∀ y ∈ ball x r, ‖f y - f x‖ ≤ δ) :
    let B := ball x r
    let Z := fun y => gradientMatrix (G y)
    let T := ballAverage volume G x r
    let E := ballExcess volume Z x r
    let m := ballAverage volume Z x r
    ∃ (w : Euclidean n → Euclidean N) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      HasW1pGradient 2 B ((u - ⇑T) + w) (fun y => G y - T + H y) ∧
      SolvesLinearSystem (A x) B (fun y => G y - T + H y) ∧
      (∫ y in B, ‖gradientMatrix (H y)‖ ^ 2) ≤
        (volume : Measure (Euclidean n)).real B * (2 * ν⁻¹ * δ * (E + (1 + ‖m‖))) ^ 2 := by
  let _ : NormedSpace ℝ (GradientMatrix N n) := inferInstance
  let _ : NormedSpace ℝ (GradientMatrix N n →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ) := inferInstance
  dsimp only
  let B := ball x r
  let μ : Measure (Euclidean n) := volume.restrict B
  let V := (volume : Measure (Euclidean n)).real B
  let M := gradientMatrixCLM n N
  let Z (y : Euclidean n) := M (G y)
  let T := ballAverage volume G x r
  let D (y : Euclidean n) := G y - T
  let m := ballAverage volume Z x r
  let g (y : Euclidean n) := Z y - m
  let E := ballExcess volume Z x r
  let b := 1 + ‖m‖
  let Q (y : Euclidean n) := (A y - A x) (Z y) - (f y - f x)
  let ev : (GradientMatrix N n →L[ℝ] ℝ) →L[ℝ] GradientMatrix N n →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ _
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm : m = M T := ballAverage_clm_comp M (hu.2.1.integrable (by norm_num))
  have hD : HasW1pGradient 2 B (u - ⇑T) D := by
    convert hu.add (affine_hasW12Gradient_ball (-T) x r) using 1
    · ext y
      simp only [Pi.sub_apply, Pi.add_apply, neg_apply, sub_eq_add_neg]
    · ext y v i
      rfl
  have hZ : MemLp Z 2 μ := hu.2.1.continuousLinearMap_comp M
  have hg : MemLp g 2 μ := hZ.sub (memLp_const (μ := μ) m)
  have hAm : AEStronglyMeasurable A μ := (hA.mono hsub).aestronglyMeasurable measurableSet_ball
  have hfm : AEStronglyMeasurable f μ := (hf.mono hsub).aestronglyMeasurable measurableSet_ball
  have hΔAm : AEStronglyMeasurable (fun y => A y - A x) μ :=
    hAm.sub aestronglyMeasurable_const
  have hΔfm : AEStronglyMeasurable (fun y => f y - f x) μ :=
    hfm.sub aestronglyMeasurable_const
  have hΔAZm : AEStronglyMeasurable (fun y => (A y - A x) (Z y)) μ :=
    aestronglyMeasurable_apply_field (A := fun y => A y - A x) (u := Z)
      hΔAm hZ.aestronglyMeasurable
  have hQm : AEStronglyMeasurable Q μ := by
    change AEStronglyMeasurable ((fun y => (A y - A x) (Z y)) - (fun y => f y - f x)) μ
    exact hΔAZm.sub hΔfm
  have hbound {y : Euclidean n} (hy : y ∈ B) : ‖Q y‖ ≤ δ * (‖g y‖ + b) := by
    have hZy : ‖Z y‖ ≤ ‖g y‖ + ‖m‖ := by
      simpa only [g, sub_add_cancel] using norm_add_le (g y) m
    calc
      _ ≤ ‖(A y - A x) (Z y)‖ + ‖f y - f x‖ := norm_sub_le _ _
      _ ≤ δ * ‖Z y‖ + δ := add_le_add
        (((A y - A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAδ y hy) (norm_nonneg _)))
        (hfδ y hy)
      _ ≤ δ * (‖g y‖ + ‖m‖) + δ := add_le_add (mul_le_mul_of_nonneg_left hZy hδ) le_rfl
      _ = _ := by dsimp [b]; ring
  have hb : 0 ≤ b := by positivity
  have hGmajor : MemLp (fun y => ‖g y‖ + b) 2 μ := hg.norm.add (memLp_const (μ := μ) b)
  have hQ : MemLp Q 2 μ := by
    refine MemLp.of_le_mul hGmajor hQm (c := δ) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hb)]
    exact hbound hy
  have hfLp : MemLp f 2 μ := by
    refine MemLp.of_bound hfm (δ + ‖f x‖) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    have hfy : ‖f y‖ ≤ ‖f y - f x‖ + ‖f x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f y - f x) (f x)
    exact hfy.trans (add_le_add (hfδ y hy) le_rfl)
  have hAZ : MemLp (fun y => A y (Z y)) 2 μ := by
    refine MemLp.of_le_mul hZ (aestronglyMeasurable_apply_field (A := A) (u := Z) hAm hZ.aestronglyMeasurable)
      (c := δ + ‖A x‖) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    have hAy : ‖A y‖ ≤ ‖A y - A x‖ + ‖A x‖ := by
      have he : A y - A x + A x = A y := by
        ext Z W
        simp only [add_apply, sub_apply, sub_add_cancel]
      have h := norm_add_le (A y - A x) (A x)
      rwa [he] at h
    have h : ‖A y‖ ≤ δ + ‖A x‖ := by
      exact hAy.trans (add_le_add (hAδ y hy) le_rfl)
    exact ((A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hstat (φ : Euclidean n → Euclidean N) (hφ : SmoothCompactlySupportedIn B φ) :
      (∫ y in B, (A x (gradientMatrix (D y)) + Q y) (gradientMatrix (fderiv ℝ φ y))) = 0 := by
    let P (y : Euclidean n) := M (fderiv ℝ φ y)
    have hP : MemLp P 2 μ :=
      ((hφ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        (hφ.2.1.fderiv (𝕜 := ℝ))).continuousLinearMap_comp M
    have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
      ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
        (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
    have hAi : Integrable (fun y => A y (Z y) (P y)) μ :=
      memLp_one_iff_integrable.mp (ev.memLp_of_bilin 1 hAZ hP)
    have hfi : Integrable (fun y => f y (P y)) μ :=
      memLp_one_iff_integrable.mp (ev.memLp_of_bilin 1 hfLp hP)
    let c := A x (M T) - f x
    have hci : Integrable (fun y => c (P y)) μ := c.integrable_comp (hP.integrable (by norm_num))
    have he (y : Euclidean n) : A x (M (D y)) + Q y = A y (Z y) - f y - c := by
      simp only [D, Q, c, Z, map_sub, sub_apply]
      abel
    change (∫ y, (A x (M (D y)) + Q y) (P y) ∂μ) = 0
    simp_rw [he, sub_apply]
    have hdiff : Integrable (fun y => A y (Z y) (P y) - f y (P y)) μ := hAi.sub hfi
    rw [integral_sub hdiff hci, integral_sub hAi hfi]
    have hzero (F : Euclidean n → GradientMatrix N n →L[ℝ] ℝ) {U : Set (Euclidean n)}
        (hBU : B ⊆ U) : (∫ y in U, F y (P y)) = ∫ y, F y (P y) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz := fderiv_of_notMem_tsupport ℝ (f := φ)
        (fun h => hy (hBU (hφ.2.2 h)))
      simp only [P, hz, map_zero]
    have hs := hsol φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
    change (∫ y in Ω, A y (Z y) (P y)) = ∫ y in Ω, f y (P y) at hs
    rw [hzero _ hsub, hzero _ hsub] at hs
    have hstatB : (∫ y in B, A y (Z y) (P y)) = ∫ y in B, f y (P y) := by
      rwa [hzero _ subset_rfl, hzero _ subset_rfl]
    rw [hstatB, sub_self]
    change 0 - (∫ y in B, c (gradientMatrix (fderiv ℝ φ y))) = 0
    rw [integral_constantFlux_smoothTest_eq_zero hφ c, sub_zero]
  obtain ⟨w, H, _, hcomp, hs, herr⟩ :=
    exists_linearComparison_of_flux_error_of_two_le hn isOpen_ball isBounded_ball hν hell hD hQ hstat
  refine ⟨w, H, hcomp, hs, herr.trans ?_⟩
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_ne_top
  have hE : 0 ≤ E := ballExcess_nonneg _ _ _ _
  have hgE : (∫ y in B, ‖g y‖ ^ 2) = V * E ^ 2 := by
    change (∫ y in B, ‖g y‖ ^ 2) = V * ballExcess volume Z x r ^ 2
    rw [ballExcess_sq_eq_average, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hintg := hg.integrable_norm_pow (p := 2) (by decide)
  have hbint : Integrable (fun _ : Euclidean n => b ^ 2) μ := integrable_const _
  have hupper : (∫ y in B, ‖Q y‖ ^ 2) ≤ (2 * δ ^ 2) * (V * E ^ 2 + V * b ^ 2) := by
    have he : (2 * δ ^ 2) * (V * E ^ 2 + V * b ^ 2) =
        ∫ y in B, (2 * δ ^ 2) * (‖g y‖ ^ 2 + b ^ 2) := by
      rw [integral_const_mul, integral_add hintg hbint, hgE, integral_const, smul_eq_mul,
        measureReal_restrict_apply_univ]
    rw [he]
    refine integral_mono_ae (hQ.integrable_norm_pow (p := 2) (by decide))
      ((hintg.add hbint).const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    exact (pow_le_pow_left₀ (norm_nonneg _) (hbound hy) 2).trans
      (by nlinarith only [sq_nonneg (δ * (‖g y‖ - b))])
  refine (mul_le_mul_of_nonneg_left hupper (sq_nonneg _)).trans ?_
  change ν⁻¹ ^ 2 * ((2 * δ ^ 2) * (V * E ^ 2 + V * b ^ 2)) ≤
    V * (2 * ν⁻¹ * δ * (E + b)) ^ 2
  calc
    _ = V * (2 * (ν⁻¹ * δ) ^ 2 * (E ^ 2 + b ^ 2)) := by ring
    _ ≤ V * (4 * (ν⁻¹ * δ) ^ 2 * (E + b) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hV.le
      have hu : E ^ 2 + b ^ 2 ≤ 2 * (E + b) ^ 2 := by nlinarith only [mul_nonneg hE hb, sq_nonneg E, sq_nonneg b]
      nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (ν⁻¹ * δ))]
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The matrix-gradient excess contracts at a fixed smaller radius, up to the
Hölder oscillations of the coefficients and of the flux. -/
theorem exists_linearSchauder_oneScale {n N : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Euclidean n)}
    {A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) (hsol : SolvesVariableLinearSystem A f Ω G)
    {ν L β C : ℝ} (hν : 0 < ν) (hβ : 0 < β) (hC : 0 ≤ C)
    (hL : ∀ x ∈ Ω, ‖A x‖ ≤ L)
    (hell : ∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    (hAβ : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (A x) (A y) ≤ C * dist x y ^ β)
    (hfβ : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (f x) (f y) ≤ C * dist x y ^ β) :
    ∃ θ R K : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < R ∧ 0 ≤ K ∧
      ∀ x : Euclidean n, ∀ r : ℝ, 0 < r → r ≤ R → closedBall x r ⊆ Ω →
        let Z := fun y => gradientMatrix (G y)
        ballExcess volume Z x (θ * r) ≤ (1 / 4) * ballExcess volume Z x r +
          K * r ^ β * (1 + ‖ballAverage volume Z x r‖) := by
  have hA := continuousOn_of_dist_holder hC hβ hAβ
  have hf := continuousOn_of_dist_holder hC hβ hfβ
  obtain ⟨C₀, hC₀, hlinear⟩ :=
    exists_linearSystem_matrix_oscillation_ball (N := N) (L := L) (by omega : 0 < n) hν
  let θ := min (1 / 2 : ℝ) (16 * Real.sqrt C₀)⁻¹
  have hθ : 0 < θ := lt_min (by norm_num) (inv_pos.mpr (by positivity))
  have hθ₁ : θ ≤ 1 / 2 := min_le_left _ _
  let a := 2 * Real.sqrt C₀ * θ
  have ha : 0 ≤ a := by positivity
  have ha_small : a ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (16 * Real.sqrt C₀)⁻¹)
      (show 0 ≤ 2 * Real.sqrt C₀ by positivity)
    refine h.trans_eq ?_
    field_simp [Real.sqrt_ne_zero'.mpr hC₀]
    ring
  let b := Real.sqrt (4 * C₀ * θ ^ 2 + 2 * θ⁻¹ ^ n)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  let K := b * (2 * ν⁻¹ * C)
  have hK : 0 ≤ K := by positivity
  let ρ := (8 * (K + 1))⁻¹
  have hρ : 0 < ρ := by positivity
  let R := ρ ^ β⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos hρ _
  have hRβ : R ^ β = ρ := by
    dsimp only [R]
    rw [← Real.rpow_mul hρ.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  refine ⟨θ, R, K, hθ, hθ₁, hR, hK, ?_⟩
  intro x r hr hrR hball
  let B := ball x r
  let M := gradientMatrixCLM n N
  let Z (y : Euclidean n) := M (G y)
  let T := ballAverage volume G x r
  let E := ballExcess volume Z x r
  let m := ballAverage volume Z x r
  let δ := C * r ^ β
  let D := 2 * ν⁻¹ * δ * (E + (1 + ‖m‖))
  have hδ : 0 ≤ δ := by positivity
  have hE : 0 ≤ E := ballExcess_nonneg _ _ _ _
  have hD : 0 ≤ D := by positivity
  have hx : x ∈ Ω := hball (mem_closedBall_self hr.le)
  have hB : B ⊆ Ω := ball_subset_closedBall.trans hball
  obtain ⟨hu₀, hG₀⟩ := hu.2 (closedBall x r) (isCompact_closedBall _ _) hball
  have huB : HasW1pGradient 2 B u G :=
    ⟨hu₀.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),
      hG₀.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl), hu.1.mono hB⟩
  have hAδ (y : Euclidean n) (hy : y ∈ B) : ‖A y - A x‖ ≤ δ := by
    have h := (hAβ y (hB hy) x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le hβ.le) hC)
    simpa only [dist_eq_norm (A y) (A x)] using h
  have hfδ (y : Euclidean n) (hy : y ∈ B) : ‖f y - f x‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (hfβ y (hB hy) x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le hβ.le) hC)
  obtain ⟨w, H, hc, hsc, herr⟩ :=
    exists_variable_frozenComparison hn hsol hA hf hr hν hδ (hell x hx) hB huB hAδ hfδ
  let l (y : Euclidean n) := M (G y - T + H y)
  have hl : MemLp l 2 (volume.restrict B) := hc.2.1.continuousLinearMap_comp M
  have hZ : MemLp Z 2 (volume.restrict B) := huB.2.1.continuousLinearMap_comp M
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm : m = M T := ballAverage_clm_comp M (huB.2.1.integrable (by norm_num))
  have hq : (∫ y in B, ‖l y - (Z y - m)‖ ^ 2) ≤ (volume : Measure (Euclidean n)).real B * D ^ 2 := by
    have he (y : Euclidean n) : l y - (Z y - m) = M (H y) := by
      rw [hm]
      change M (G y - T + H y) - (M (G y) - M T) = _
      rw [map_add, map_sub, add_sub_cancel_left]
    simp_rw [he]
    exact herr
  obtain ⟨P, hP⟩ := hlinear hr (hL x hx) (hell x hx) hc hsc θ hθ hθ₁
  have hP' : (∫ y in ball x (θ * r), ‖l y - P‖ ^ 2) ≤
      C₀ * θ ^ (n + 2) * (∫ y in B, ‖l y‖ ^ 2) := by
    change (∫ y in ball x (r * θ), ‖l y - P‖ ^ 2) ≤
      C₀ * θ ^ (n + 2) * (∫ y in B, ‖l y‖ ^ 2) at hP
    rwa [mul_comm θ r]
  have hest := ballExcess_sq_le_of_additive_comparison hr hθ (hθ₁.trans (by norm_num))
    hC₀.le hZ hl P hP' hq
  have hsmall : ballExcess volume Z x (θ * r) ≤ a * E + b * D := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg ha hE) (mul_nonneg hb hD))
    refine hest.trans ?_
    change 4 * C₀ * θ ^ 2 * E ^ 2 + (4 * C₀ * θ ^ 2 + 2 * θ⁻¹ ^ n) * D ^ 2 ≤ _
    have heq₁ : a ^ 2 = 4 * C₀ * θ ^ 2 := by
      dsimp [a]
      rw [mul_pow, mul_pow, Real.sq_sqrt hC₀.le]
      ring
    have heq₂ : b ^ 2 = 4 * C₀ * θ ^ 2 + 2 * θ⁻¹ ^ n :=
      Real.sq_sqrt (by positivity)
    rw [← heq₂, ← heq₁, ← mul_pow, ← mul_pow]
    nlinarith only [mul_nonneg (mul_nonneg ha hE) (mul_nonneg hb hD)]
  have hKr : K * r ^ β ≤ 1 / 8 := by
    have hpow := Real.rpow_le_rpow hr.le hrR hβ.le
    rw [hRβ] at hpow
    calc
      _ ≤ K * ρ := mul_le_mul_of_nonneg_left hpow hK
      _ ≤ (K + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      _ = _ := by dsimp [ρ]; field_simp
  change ballExcess volume Z x (θ * r) ≤ (1 / 4) * E + K * r ^ β * (1 + ‖m‖)
  have hcoef : a + K * r ^ β ≤ (1 / 4 : ℝ) := by linarith only [ha_small, hKr]
  refine hsmall.trans ?_
  calc
    _ = (a + K * r ^ β) * E + K * r ^ β * (1 + ‖m‖) := by dsimp [D, δ, K]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcoef hE) le_rfl


end FatSingularSets
