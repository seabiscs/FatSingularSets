module

public import FatSingularSets.WeakDifferentiability

@[expose] public section

/-!
# Interior second weak derivatives for linear systems

Translated tests in the linear divergence equation bound the gradient
quotients. The increments of the coefficients and forcing enter as an
error of order equal to the step length.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

private theorem memLp_two_of_continuousOn_compact {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] {K : Set (Euclidean n)} {g : Euclidean n → Y}
    (hK : IsCompact K) (hg : ContinuousOn g K) : MemLp g 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  exact .of_bound (hg.aestronglyMeasurable_of_isCompact hK hK.measurableSet) B
    ((ae_restrict_iff' hK.measurableSet).mpr (.of_forall hB))

private theorem integrable_flux_test {n N : ℕ} {Ω : Set (Euclidean n)}
    {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ} (hQ : ContinuousOn Q Ω)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ) :
    Integrable fun x => Q x (gradientMatrix (fderiv ℝ φ x)) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · have hg := (gradientMatrixCLM n N).continuous.comp (hφ.1.continuous_fderiv (by simp))
    exact ((hQ.mono hφ.2.2).clm_apply hg.continuousOn).integrableOn_compact hφ.2.1
  · intro y hy
    by_contra hn
    have hz : fderiv ℝ φ y = 0 := image_eq_zero_of_notMem_tsupport
      (fun hy' => hn (tsupport_fderiv_subset ℝ (f := φ) hy'))
    exact hy (by change Q y (gradientMatrixCLM n N (fderiv ℝ φ y)) = 0; rw [hz, map_zero, map_zero])

private theorem translated_flux_test {n N : ℕ} {Ω U : Set (Euclidean n)}
    {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ} (hQ : ContinuousOn Q Ω)
    (hs : ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
      (∫ x, Q x (gradientMatrix (fderiv ℝ φ x))) = 0)
    (hUΩ : U ⊆ Ω) (h : Euclidean n) (hshift : ∀ x ∈ U, x + h ∈ Ω)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn U φ) :
    (∫ x in U, translationDifference h Q x (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  let ψ (x : Euclidean n) := φ (x - h)
  let e := Homeomorph.subRight h
  have hψ : SmoothCompactlySupportedIn Ω ψ := by
    refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const), hφ.2.1.comp_homeomorph e, ?_⟩
    change tsupport (φ ∘ e) ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro x hx
    simpa only [sub_add_cancel] using hshift (x - h) (hφ.2.2 hx)
  let I (x : Euclidean n) := Q x (gradientMatrix (fderiv ℝ ψ x))
  let J (x : Euclidean n) := Q x (gradientMatrix (fderiv ℝ φ x))
  let Iₕ (x : Euclidean n) := Q (x + h) (gradientMatrix (fderiv ℝ φ x))
  have hφΩ : SmoothCompactlySupportedIn Ω φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUΩ⟩
  have htrans : I ∘ (· + h) = Iₕ := by
    funext x
    change Q (x + h) (gradientMatrix (fderiv ℝ ψ (x + h))) = _
    rw [show fderiv ℝ ψ (x + h) = fderiv ℝ φ (x + h - h) from fderiv_comp_sub h,
      add_sub_cancel_right]
  have hpres : MeasurePreserving (· + h) volume volume :=
    ⟨measurable_add_const h, map_add_right_eq_self volume h⟩
  have hI : Integrable Iₕ := htrans ▸ hpres.integrable_comp_of_integrable (integrable_flux_test hQ hψ)
  have hI₀ : (∫ x, Iₕ x) = 0 := by
    rw [← htrans]
    exact (hpres.integral_comp (Homeomorph.addRight h).measurableEmbedding I).trans (hs ψ hψ)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · change (∫ x, Iₕ x - J x) = 0
    rw [integral_sub hI (integrable_flux_test hQ hφΩ), hI₀, show (∫ x, J x) = 0 from hs φ hφΩ,
      sub_zero]
  · intro x hx
    have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hφ.2.2 (tsupport_fderiv_subset ℝ (f := φ) hx')))
    change translationDifference h Q x (gradientMatrixCLM n N (fderiv ℝ φ x)) = 0
    rw [hz, map_zero, map_zero]

private theorem linear_cutoff_young {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν L B J t η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hJ : 0 ≤ J)
    {A : V →L[ℝ] V →L[ℝ] ℝ} (hL : ‖A‖ ≤ L)
    {Z W : V} {E : V →L[ℝ] ℝ} (hco : ν * ‖Z‖ ^ 2 ≤ A Z Z)
    (hW : ‖W‖ ≤ B * t) (hE : ‖E‖ ≤ J * t) :
    (ν / 2) * ‖η • Z‖ ^ 2 ≤ (A Z + E) (η ^ 2 • Z + (2 * η) • W) +
      ((2 * L * B + J) ^ 2 / (2 * ν) + 2 * J * B) * t ^ 2 := by
  let a := η * ‖Z‖
  let c := 2 * L * B + J
  have hL₀ : 0 ≤ L := (norm_nonneg A).trans hL
  have hco' : ν * a ^ 2 ≤ η ^ 2 * A Z Z := by
    change ν * (η * ‖Z‖) ^ 2 ≤ _
    calc
      ν * (η * ‖Z‖) ^ 2 = η ^ 2 * (ν * ‖Z‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hco (sq_nonneg _)
  have hA : ‖A Z‖ ≤ L * ‖Z‖ := (A.le_opNorm Z).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hW' : ‖(A Z + E) W‖ ≤ (L * ‖Z‖ + J * t) * (B * t) := by
    refine ((A Z + E).le_opNorm W).trans ?_
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add hA hE)) hW (norm_nonneg _)
      (by positivity)
  have hcross : -((2 * η) * (A Z + E) W) ≤
      2 * L * B * a * t + 2 * J * B * t ^ 2 := by
    calc
      _ = (2 * η) * (-(A Z + E) W) := by ring
      _ ≤ (2 * η) * ‖(A Z + E) W‖ :=
        mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact neg_le_abs _) (by positivity)
      _ ≤ (2 * η) * ((L * ‖Z‖ + J * t) * (B * t)) :=
        mul_le_mul_of_nonneg_left hW' (by positivity)
      _ = 2 * L * B * a * t + η * (2 * J * B * t ^ 2) := by dsimp [a]; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hη₁)
  have hcross' : -(η ^ 2 * E Z) ≤ J * a * t := by
    have hu : ‖E Z‖ ≤ J * t * ‖Z‖ := (E.le_opNorm Z).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    calc
      _ = η ^ 2 * (-E Z) := by ring
      _ ≤ η ^ 2 * ‖E Z‖ := mul_le_mul_of_nonneg_left
        (by rw [Real.norm_eq_abs]; exact neg_le_abs _) (sq_nonneg _)
      _ ≤ η ^ 2 * (J * t * ‖Z‖) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = η * (J * a * t) := by dsimp [a]; ring
      _ ≤ _ := mul_le_of_le_one_left (by dsimp [a]; positivity) hη₁
  have hy : c * a * t ≤ (ν / 2) * a ^ 2 + (c ^ 2 / (2 * ν)) * t ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * ν by positivity)).mp
    field_simp [hν.ne']
    nlinarith only [sq_nonneg (ν * a - c * t)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
  change (ν / 2) * a ^ 2 ≤ _
  simp only [map_add, map_smul, smul_eq_mul, add_apply]
  change (ν / 2) * a ^ 2 ≤
    η ^ 2 * (A Z Z + E Z) + (2 * η) * (A Z W + E W) +
      (c ^ 2 / (2 * ν) + 2 * J * B) * t ^ 2
  change -((2 * η) * (A Z W + E W)) ≤ _ at hcross
  dsimp only [c] at hy ⊢
  linarith only [hco', hcross, hcross', hy]

private theorem contDiffOn_lipschitz_bound {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ω K : Set (Euclidean n)}
    {g : Euclidean n → Y} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hK : IsCompact K) (hKv : Convex ℝ K) (hKΩ : K ⊆ Ω) :
    ∃ B ≥ 0, ∀ x ∈ K, ∀ y ∈ K, ‖g y - g x‖ ≤ B * ‖y - x‖ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hKΩ)
  refine ⟨max B 0, le_max_right _ _, fun x hx y hy => ?_⟩
  exact hKv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg.differentiableOn_one z (hKΩ hz)).differentiableAt (hΩ.mem_nhds (hKΩ hz)))
    (fun z hz => (hB z hz).trans (le_max_left _ _)) hx hy

private theorem eLpNorm_two_le_of_norm_sq_integral {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} {g : X → Y} (hg : MemLp g 2 μ)
    {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (h : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ D * t ^ 2) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal D ^ (1 / (2 : ℝ)) * ENNReal.ofReal t := by
  have heq : eLpNorm g 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hpow : eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ :=
      eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg.aestronglyMeasurable
    rw [hpow,
      ofReal_integral_eq_lintegral_ofReal (hg.integrable_norm_pow (p := 2) (by decide))
        (.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr
    intro x
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  rw [heq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, ← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul hD]
  exact ENNReal.ofReal_le_ofReal h

private theorem linear_matrix_translation_bound {n N : ℕ} {Ω : Set (Euclidean n)}
    (hΩ : IsOpen Ω) {w : Euclidean n → Euclidean N} (hw : ContDiffOn ℝ 1 w Ω)
    {A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ 1 A Ω) (hf : ContDiffOn ℝ 1 f Ω) {ν : ℝ} (hν : 0 < ν)
    (hell : ∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    (hstat : ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
      (∫ x, (A x (gradientMatrix (fderiv ℝ w x)) - f x) (gradientMatrix (fderiv ℝ φ x))) = 0)
    {x₀ : Euclidean n} (hx₀ : x₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ Ω ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ h : Euclidean n, ‖h‖ < r → eLpNorm
        (fun x => gradientMatrix (translationDifference h (fderiv ℝ w) x)) 2
        (volume.restrict (ball x₀ r)) ≤ C * ‖h‖ₑ := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r := R / 4
  have hr : 0 < r := by positivity
  let U := ball x₀ (2 * r)
  let K := closedBall x₀ (3 * r)
  let μ : Measure (Euclidean n) := volume.restrict U
  let M := gradientMatrixCLM n N
  let G := fderiv ℝ w
  let Q (x : Euclidean n) := A x (M (G x)) - f x
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKv : Convex ℝ K := convex_closedBall _ _
  have hKΩ : K ⊆ Ω := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRΩ
  have hUcball : closure U ⊆ closedBall x₀ (2 * r) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hUc : IsCompact (closure U) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hUcball
  have hUcK : closure U ⊆ K := hUcball.trans (closedBall_subset_closedBall (by linarith))
  have hUΩ : closure U ⊆ Ω := hUcK.trans hKΩ
  have h₀K : x₀ ∈ K := mem_closedBall_self (by positivity)
  have hGc : ContinuousOn G Ω := hw.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hZc : ContinuousOn (M ∘ G) Ω := M.continuous.comp_continuousOn hGc
  have hQc : ContinuousOn Q Ω := (hA.continuousOn.clm_apply hZc).sub hf.continuousOn
  have hlocal : HasLocalW12Gradient Ω w G := by
    refine ⟨HasWeakFDerivOn.of_contDiffOn hΩ hw, fun K hK hKΩ => ?_⟩
    exact ⟨memLp_two_of_continuousOn_compact hK (hw.continuousOn.mono hKΩ),
      memLp_two_of_continuousOn_compact hK (hGc.mono hKΩ)⟩
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (f := A) (hA.continuousOn.mono hKΩ)
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL x₀ h₀K)
  obtain ⟨Lz, hLz⟩ := hK.exists_bound_of_continuousOn (hZc.mono hKΩ)
  have hLz₀ : 0 ≤ Lz := (norm_nonneg _).trans (hLz x₀ h₀K)
  obtain ⟨Lw, hLw₀, hLw⟩ := contDiffOn_lipschitz_bound hΩ hw hK hKv hKΩ
  obtain ⟨La, hLa₀, hLa⟩ := contDiffOn_lipschitz_bound hΩ hA hK hKv hKΩ
  obtain ⟨Lf, hLf₀, hLf⟩ := contDiffOn_lipschitz_bound hΩ hf hK hKv hKΩ
  let η : ContDiffBump x₀ := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hη : SmoothCompactlySupportedIn U η := ⟨η.contDiff, η.hasCompactSupport, by
    rw [η.tsupport_eq]; exact closedBall_subset_ball (by dsimp [η]; linarith)⟩
  have hη' : Continuous (fderiv ℝ η) := (show ContDiff ℝ 1 η from η.contDiff).continuous_fderiv (by simp)
  obtain ⟨Bη, hBη⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hη'
  have hBη₀ : 0 ≤ Bη := (norm_nonneg _).trans (hBη x₀)
  let B := ‖M‖ * Bη * Lw
  let J := La * Lz + Lf
  let d := (2 * L * B + J) ^ 2 / (2 * ν) + 2 * J * B
  let D := μ.real univ * d / (ν / 2)
  let C := ENNReal.ofReal D ^ (1 / (2 : ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hrU : ball x₀ r ⊆ U := ball_subset_ball (by linarith)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨r, hr, hrU.trans (subset_closure.trans hUΩ), C, ?_, ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  intro h hh
  let τ (x : Euclidean n) := x + h
  have hτK : MapsTo τ (closure U) K := by
    intro y hy
    have hdist := dist_triangle (y + h) y x₀
    have heq : dist (y + h) y = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    rw [heq] at hdist
    exact mem_closedBall.mpr (by linarith only [hdist, mem_closedBall.mp (hUcball hy), hh])
  have hτΩ : MapsTo τ (closure U) Ω := hτK.mono_right hKΩ
  have hshift : (· + h) '' closure U ⊆ Ω := by
    rintro y ⟨z, hz, rfl⟩
    exact hτΩ hz
  let v := translationDifference h w
  let ΔG := translationDifference h G
  let ΔQ := translationDifference h Q
  let Z (x : Euclidean n) := M (ΔG x)
  let W (x : Euclidean n) := M ((fderiv ℝ η x).smulRight (v x))
  let E (x : Euclidean n) := (A (x + h) - A x) (M (G x)) - (f (x + h) - f x)
  let H := cutoffDifferenceGradient η v ΔG
  have hdiff := hlocal.translationDifference isOpen_ball hUc hUΩ h hshift
  have ht := hdiff.cutoffDifference_zero isOpen_ball hη
  have hτc : Continuous τ := continuous_id.add continuous_const
  have hΔQc : ContinuousOn ΔQ (closure U) :=
    (hQc.comp hτc.continuousOn hτΩ).sub (hQc.mono hUΩ)
  have hΔQLp : MemLp ΔQ 2 μ := (memLp_two_of_continuousOn_compact hUc hΔQc).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hzer : (∫ x, ΔQ x (M (H x)) ∂μ) = 0 := by
    apply stationary_on_W12Zero_of_smooth hΔQLp ?_ ht
    intro φ hφ
    exact translated_flux_test hQc hstat (subset_closure.trans hUΩ) h
      (fun x hx => hτΩ (subset_closure hx)) hφ
  have hZ : ContinuousOn Z (closure U) := M.continuous.comp_continuousOn
    ((hGc.comp hτc.continuousOn hτΩ).sub (hGc.mono hUΩ))
  have hv : ContinuousOn v (closure U) := (hw.continuousOn.comp hτc.continuousOn hτΩ).sub
    (hw.continuousOn.mono hUΩ)
  let S : (Euclidean n →L[ℝ] ℝ) →L[ℝ] Euclidean N →L[ℝ] (Euclidean n →L[ℝ] Euclidean N) :=
    ContinuousLinearMap.smulRightL ℝ (Euclidean n) (Euclidean N)
  have hW : ContinuousOn W (closure U) := M.continuous.comp_continuousOn
    ((S.continuous.comp_continuousOn hη'.continuousOn).clm_apply hv)
  have hH (x : Euclidean n) : M (H x) = η x ^ 2 • Z x + (2 * η x) • W x := by
    change M (η x ^ 2 • ΔG x + (2 * η x) • (fderiv ℝ η x).smulRight (v x)) = _
    rw [map_add, map_smul, map_smul]
  have hHc : ContinuousOn (fun x => M (H x)) (closure U) := by
    simp only [hH]
    exact ((hη.1.continuous.continuousOn.pow 2).smul hZ).add
      ((continuousOn_const.mul hη.1.continuous.continuousOn).smul hW)
  have hI : Integrable (fun x => ΔQ x (M (H x))) μ :=
    ((hΔQc.clm_apply hHc).integrableOn_compact hUc).mono_set subset_closure
  have hP : MemLp (fun x => η x • Z x) 2 μ :=
    (memLp_two_of_continuousOn_compact hUc (hη.1.continuous.continuousOn.smul hZ)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hpoint (y : Euclidean n) (hy : y ∈ U) :
      (ν / 2) * ‖η y • Z y‖ ^ 2 ≤ ΔQ y (M (H y)) + d * ‖h‖ ^ 2 := by
    have hyK := hUcK (subset_closure hy)
    have hyK' := hτK (subset_closure hy)
    have htr : y + h - y = h := add_sub_cancel_left y h
    have hvb : ‖v y‖ ≤ Lw * ‖h‖ := by
      simpa only [v, translationDifference, htr] using hLw y hyK (y + h) hyK'
    have hAb : ‖A (y + h) - A y‖ ≤ La * ‖h‖ := by
      simpa only [htr] using hLa y hyK (y + h) hyK'
    have hfb : ‖f (y + h) - f y‖ ≤ Lf * ‖h‖ := by
      simpa only [htr] using hLf y hyK (y + h) hyK'
    have hWb : ‖W y‖ ≤ B * ‖h‖ := by
      calc
        _ ≤ ‖M‖ * ‖(fderiv ℝ η y).smulRight (v y)‖ := M.le_opNorm _
        _ = ‖M‖ * (‖fderiv ℝ η y‖ * ‖v y‖) := by rw [ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ ‖M‖ * (Bη * (Lw * ‖h‖)) := by gcongr; exact hBη y
        _ = _ := by dsimp only [B]; ring
    have hEb : ‖E y‖ ≤ J * ‖h‖ := by
      calc
        _ ≤ ‖(A (y + h) - A y) (M (G y))‖ + ‖f (y + h) - f y‖ := norm_sub_le _ _
        _ ≤ (La * ‖h‖) * Lz + Lf * ‖h‖ := by
          refine add_le_add (((A (y + h) - A y).le_opNorm _).trans ?_) hfb
          exact mul_le_mul hAb (hLz y hyK) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [J]; ring
    have hflux : ΔQ y = A (y + h) (Z y) + E y := by
      change A (y + h) (M (G (y + h))) - f (y + h) - (A y (M (G y)) - f y) =
        A (y + h) (M (G (y + h) - G y)) + ((A (y + h) - A y) (M (G y)) - (f (y + h) - f y))
      simp only [map_sub, sub_apply]
      abel
    rw [hH, hflux]
    exact linear_cutoff_young hν η.nonneg η.le_one (norm_nonneg _) hB hJ
      (hL (y + h) hyK') (hell (y + h) (hKΩ hyK') (Z y)) hWb hEb
  have hconst : Integrable (fun _ : Euclidean n => d * ‖h‖ ^ 2) μ := integrable_const _
  have henergy := integral_mono_ae
    ((hP.integrable_norm_pow (p := 2) (by decide)).const_mul (ν / 2)) (hI.add hconst)
    ((ae_restrict_iff' measurableSet_ball).mpr (.of_forall hpoint))
  change (∫ x, (ν / 2) * ‖η x • Z x‖ ^ 2 ∂μ) ≤
    ∫ x, ΔQ x (M (H x)) + d * ‖h‖ ^ 2 ∂μ at henergy
  rw [integral_const_mul, integral_add hI hconst, hzer, zero_add, integral_const, smul_eq_mul] at henergy
  have henergy' : (∫ x, ‖η x • Z x‖ ^ 2 ∂μ) ≤ D * ‖h‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < ν / 2 by positivity)).mp
    refine henergy.trans_eq ?_
    dsimp only [D]
    field_simp [hν.ne']
  have hPb := eLpNorm_two_le_of_norm_sq_integral hP hD (norm_nonneg h) henergy'
  have heq : (fun y => M (ΔG y)) =ᵐ[volume.restrict (ball x₀ r)] (fun y => η y • Z y) := by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    exact .of_forall fun y hy => by
      change Z y = η y • Z y
      rw [η.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  change eLpNorm (fun y => M (ΔG y)) 2 (volume.restrict (ball x₀ r)) ≤ _
  rw [eLpNorm_congr_ae heq]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hrU le_rfl)).trans
    (by simpa only [C, ofReal_norm] using hPb)

/-- A `C¹` solution of a linear elliptic divergence system with `C¹`
coefficients and forcing has second weak derivatives locally in `L²`. -/
theorem linear_exists_ball_hasW22Gradient {n N : ℕ} {Ω : Set (Euclidean n)}
    (hΩ : IsOpen Ω) {w : Euclidean n → Euclidean N} (hw : ContDiffOn ℝ 1 w Ω)
    {A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ 1 A Ω) (hf : ContDiffOn ℝ 1 f Ω) {ν : ℝ} (hν : 0 < ν)
    (hell : ∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    (hstat : ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
      (∫ x, (A x (gradientMatrix (fderiv ℝ w x)) - f x) (gradientMatrix (fderiv ℝ φ x))) = 0)
    {x : Euclidean n} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ Ω ∧ ∃ H, HasW1pGradient 2 (ball x r) (fderiv ℝ w) H := by
  obtain ⟨R, hR, hRΩ, C, hC, hbound⟩ := linear_matrix_translation_bound hΩ hw hA hf hν hell hstat hx
  have hGc := hw.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hGcmp (K : Set (Euclidean n)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :=
    memLp_two_of_continuousOn_compact hK (hGc.mono hKΩ)
  obtain ⟨H, hH⟩ := exists_hasW12Gradient_of_eLpNorm_matrix_translationDifference
    (hGc.locallyIntegrableOn hΩ.measurableSet) hGcmp hR hRΩ hC hbound
  exact ⟨R / 4, by positivity, (ball_subset_ball (by linarith)).trans hRΩ, H, hH⟩

end FatSingularSets
