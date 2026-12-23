module

public import FatSingularSets.HolderDerivatives
public import FatSingularSets.LinearSchauderHolder
public import FatSingularSets.WeakFluxDerivative

@[expose] public section

/-!
# Local linear Schauder regularity for stationary fluxes
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace FatSingularSets

private theorem continuousOn_of_holder_modulus {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {U : Set X} {F : X → Y} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist (F x) (F y) ≤ C * dist x y ^ β) : ContinuousOn F U := by
  have hH : HolderOnWith (NNReal.mk C hC) (Real.toNNReal β) F U := by
    intro x hx y hy
    have hb := ENNReal.ofReal_le_ofReal (h x hx y hy)
    rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le,
      ← edist_dist, ← edist_dist, ENNReal.ofReal_eq_coe_nnreal hC] at hb
    simpa only [Real.coe_toNNReal _ hβ.le] using hb
  exact hH.continuousOn (Real.toNNReal_pos.mpr hβ)

private theorem aestronglyMeasurable_flux_apply {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {A : X → E →L[ℝ] F} {u : X → E}
    (hA : AEStronglyMeasurable A μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => A x (u x)) μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂ hA hu

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
private theorem stationaryFlux_eq_setIntegral
    {n N : ℕ} {x : Euclidean n} {r : ℝ}
    {A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : MemLp G 2 (volume.restrict (ball x r)))
    (hs : StationaryFlux (ball x r) (fun y => A y (gradientMatrix (G y)) - f y))
    (hA : ContinuousOn A (ball x r)) (hf : ContinuousOn f (ball x r))
    {L M : ℝ} (hAL : ∀ y ∈ ball x r, ‖A y‖ ≤ L)
    (hfM : ∀ y ∈ ball x r, ‖f y‖ ≤ M)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn (ball x r) φ) :
    (∫ y in ball x r, A y (gradientMatrix (G y)) (gradientMatrix (fderiv ℝ φ y))) =
      ∫ y in ball x r, f y (gradientMatrix (fderiv ℝ φ y)) := by
  let B := ball x r
  let μ : Measure (Euclidean n) := volume.restrict B
  let D := gradientMatrixCLM n N
  let Z (y : Euclidean n) := D (G y)
  let P (y : Euclidean n) := D (fderiv ℝ φ y)
  let E := GradientMatrix N n
  let ev : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hZ : MemLp Z 2 μ := hG.continuousLinearMap_comp D
  have hAm : AEStronglyMeasurable A μ := hA.aestronglyMeasurable measurableSet_ball
  have hfLp : MemLp f 2 μ := by
    apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_ball) M
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    exact hfM y hy
  have hAZ : MemLp (fun y => A y (Z y)) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun y => A y (Z y)) μ :=
      aestronglyMeasurable_flux_apply (A := A) (u := Z) hAm hZ.aestronglyMeasurable
    refine MemLp.of_le_mul (c := L) hZ hmeas ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    exact ((A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAL y hy) (norm_nonneg _))
  have hP : MemLp P 2 μ :=
    ((hφ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv (𝕜 := ℝ))).continuousLinearMap_comp D
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
      (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
  have hAi : Integrable (fun y => A y (Z y) (P y)) μ :=
    memLp_one_iff_integrable.mp (ev.memLp_of_bilin 1 hAZ hP)
  have hfi : Integrable (fun y => f y (P y)) μ :=
    memLp_one_iff_integrable.mp (ev.memLp_of_bilin 1 hfLp hP)
  have hstat : (∫ y in B, (A y (Z y) - f y) (P y)) = 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (hs φ hφ)
    intro y hy
    have hsub : tsupport (fderiv ℝ φ) ⊆ B :=
      (tsupport_fderiv_subset ℝ).trans hφ.2.2
    have hd : fderiv ℝ φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h))
    simp only [P, hd, map_zero]
  change (∫ y in B, A y (Z y) (P y)) = ∫ y in B, f y (P y)
  simp only [sub_apply] at hstat
  rw [integral_sub hAi hfi, sub_eq_zero] at hstat
  exact hstat

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- For a stationary divergence-form flux with locally Hölder coefficients
and right-hand side, the weak gradient has a locally Hölder representative. -/
theorem exists_holder_of_stationaryFlux {n N : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    {w : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hw : HasW1pGradient 2 Ω w G) (hs : StationaryFlux Ω (fun x => A x (gradientMatrix (G x)) - f x))
    {ν : ℝ} (hν : 0 < ν) (hell : ∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    {x : Euclidean n} (hx : x ∈ Ω) (hA : LocalHolder A x) (hf : LocalHolder f x) :
    ∃ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ H =ᵐ[volume.restrict U] G ∧
      ContinuousOn H U ∧ LocalHolder H x := by
  obtain ⟨_, V, hV, β, C, hβ, hC, hmod⟩ := hA.pair hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hΩ.mem_nhds hx))
  let B := ball x r
  have hBΩ : B ⊆ Ω := hball.trans inter_subset_right
  have hxB : x ∈ B := mem_ball_self hr
  have hAmod (y : Euclidean n) (hy : y ∈ B) (z : Euclidean n) (hz : z ∈ B) :
      dist (A y) (A z) ≤ C * dist y z ^ β := by
    have h := hmod y (hball hy).1 z (hball hz).1
    rw [Prod.dist_eq] at h
    exact (le_max_left _ _).trans h
  have hfmod (y : Euclidean n) (hy : y ∈ B) (z : Euclidean n) (hz : z ∈ B) :
      dist (f y) (f z) ≤ C * dist y z ^ β := by
    have h := hmod y (hball hy).1 z (hball hz).1
    rw [Prod.dist_eq] at h
    exact (le_max_right _ _).trans h
  have hAm : ContinuousOn A B := continuousOn_of_holder_modulus hC hβ hAmod
  have hfm : ContinuousOn f B := continuousOn_of_holder_modulus hC hβ hfmod
  let L := C * r ^ β + ‖A x‖
  let M := C * r ^ β + ‖f x‖
  have hL (y : Euclidean n) (hy : y ∈ B) : ‖A y‖ ≤ L := by
    have h := (hAmod y hy x hxB).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le hβ.le) hC)
    rw [← dist_zero_right (A y)]
    exact (dist_triangle (A y) (A x) 0).trans (by
      rw [dist_zero_right (A x)]
      exact add_le_add_left h _)
  have hM (y : Euclidean n) (hy : y ∈ B) : ‖f y‖ ≤ M := by
    have h := (hfmod y hy x hxB).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le hβ.le) hC)
    rw [← dist_zero_right (f y)]
    exact (dist_triangle (f y) (f x) 0).trans (by
      rw [dist_zero_right (f x)]
      exact add_le_add_left h _)
  have hG : MemLp G 2 (volume.restrict B) :=
    hw.2.1.mono_measure (Measure.restrict_mono hBΩ le_rfl)
  have hlocal : HasLocalW12Gradient B w G := by
    refine ⟨hw.2.2.mono hBΩ, fun T _ hT => ?_⟩
    have hμ : volume.restrict T ≤ volume.restrict Ω := Measure.restrict_mono (hT.trans hBΩ) le_rfl
    exact ⟨hw.1.mono_measure hμ, hw.2.1.mono_measure hμ⟩
  have hsol : SolvesVariableLinearSystem A f B G :=
    fun _ hφ => stationaryFlux_eq_setIntegral hG (hs.mono hBΩ) hAm hfm hL hM hφ
  obtain ⟨U, H, hU, hxU, hUB, hHe, γ, C', hγ, hC', hmod'⟩ :=
    exists_holder_linear_solution hn isOpen_ball hlocal hsol hν hβ hC hL
      (fun y hy => hell y (hBΩ hy)) hAmod hfmod hxB
  have hHc : ContinuousOn H U := continuousOn_of_holder_modulus hC' hγ hmod'
  exact ⟨U, H, hU, hxU, hUB.trans hBΩ, hHe, hHc,
    hHc.continuousAt (hU.mem_nhds hxU), U, hU.mem_nhds hxU, γ, C', hγ, hC', hmod'⟩

end FatSingularSets
