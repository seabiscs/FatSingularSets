module

public import FatSingularSets.LinearSystemWeakOscillation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# Rescaling the weak system and its interior gradient oscillation
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

/-- Translate and rescale a Euclidean ball by a positive factor. -/
noncomputable def ballDilation {n : ℕ} (x₀ : Euclidean n) {R : ℝ} (hR : 0 < R) :
    Euclidean n ≃ₜ Euclidean n :=
  (Homeomorph.smul (isUnit_iff_ne_zero.mpr hR.ne').unit).trans (Homeomorph.addLeft x₀)

private theorem ballDilation_apply {n : ℕ} (x₀ : Euclidean n) {R : ℝ} (hR : 0 < R)
    (x : Euclidean n) : ballDilation x₀ hR x = x₀ + R • x := rfl

private theorem ballDilation_symm_apply {n : ℕ} (x₀ : Euclidean n) {R : ℝ} (hR : 0 < R)
    (y : Euclidean n) : (ballDilation x₀ hR).symm y = R⁻¹ • (y - x₀) := by
  apply (ballDilation x₀ hR).injective
  simp only [Homeomorph.apply_symm_apply, ballDilation_apply, smul_smul, mul_inv_cancel₀ hR.ne',
    one_smul, add_sub_cancel]

private theorem ballDilation_preimage_ball {n : ℕ} (x₀ : Euclidean n) {R : ℝ} (hR : 0 < R)
    (r : ℝ) : ballDilation x₀ hR ⁻¹' ball x₀ (R * r) = ball 0 r := by
  ext x
  simp [ballDilation_apply, mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg hR.le,
    mul_lt_mul_iff_right₀ hR]

private theorem ballDilation_map_restrict_ball {n : ℕ} (x₀ : Euclidean n)
    {R : ℝ} (hR : 0 < R) (r : ℝ) :
    Measure.map (ballDilation x₀ hR) ((volume : Measure (Euclidean n)).restrict (ball 0 r)) =
      ENNReal.ofReal ((R ^ n)⁻¹) • (volume.restrict (ball x₀ (R * r))) := by
  let X := Euclidean n
  let e := ballDilation x₀ hR
  let w : X → X := (R • ·)
  let a : X → X := (x₀ + ·)
  have hw : Measurable w := (continuous_id.const_smul R : Continuous (fun x : X => R • x)).measurable
  have ha : Measurable a := (continuous_const.add continuous_id : Continuous (fun x : X => x₀ + x)).measurable
  have hdim : Module.finrank ℝ X = n := by simp [X]
  have hm : Measure.map e (volume : Measure X) = ENNReal.ofReal ((R ^ n)⁻¹) • volume := by
    change Measure.map (a ∘ w) volume = _
    rw [← Measure.map_map ha hw, Measure.map_addHaar_smul _ hR.ne', hdim,
      abs_of_nonneg (by positivity), Measure.map_smul _ ha.aemeasurable, map_add_left_eq_self]
  rw [← ballDilation_preimage_ball x₀ hR r, ← Measure.restrict_map e.continuous.measurable measurableSet_ball,
    hm, Measure.restrict_smul]

private theorem integral_ballDilation {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x₀ : Euclidean n)
    {R : ℝ} (hR : 0 < R) (r : ℝ) (f : Euclidean n → Y) :
    (∫ x in ball 0 r, f (ballDilation x₀ hR x)) =
      ((R ^ n)⁻¹ : ℝ) • ∫ y in ball x₀ (R * r), f y := by
  let e := ballDilation x₀ hR
  calc
    _ = ∫ y, f y ∂Measure.map e (volume.restrict (ball 0 r)) :=
      (integral_map_equiv e.toMeasurableEquiv f).symm
    _ = _ := by
      rw [ballDilation_map_restrict_ball x₀ hR r, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

private theorem smooth_test_ballDilation_symm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (x₀ : Euclidean n) {R : ℝ} (hR : 0 < R) {φ : Euclidean n → Y}
    (hφ : SmoothCompactlySupportedIn (ball 0 1) φ) :
    SmoothCompactlySupportedIn (ball x₀ R) (φ ∘ (ballDilation x₀ hR).symm) := by
  let e := ballDilation x₀ hR
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (e.symm : Euclidean n → Euclidean n) := by
    rw [show (e.symm : Euclidean n → Euclidean n) = (fun y : Euclidean n => R⁻¹ • (y - x₀)) from
      funext (ballDilation_symm_apply x₀ hR)]
    exact ((contDiff_id.sub (contDiff_const (c := x₀))) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : Euclidean n => y - x₀)).const_smul R⁻¹
  refine ⟨hφ.1.comp hs, hφ.2.1.comp_homeomorph e.symm, ?_⟩
  rw [tsupport_comp_eq_preimage]
  intro y hy
  have hy' := hφ.2.2 hy
  have hy'' : e (e.symm y) ∈ ball x₀ (R * 1) := by
    change e.symm y ∈ e ⁻¹' ball x₀ (R * 1)
    rw [ballDilation_preimage_ball x₀ hR]
    exact hy'
  simpa only [e.apply_symm_apply, mul_one] using hy''

private theorem fderiv_test_ballDilation_symm {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (x₀ : Euclidean n) {R : ℝ} (hR : 0 < R) {φ : Euclidean n → Y}
    (hφ : Differentiable ℝ φ) (x : Euclidean n) :
    fderiv ℝ (φ ∘ (ballDilation x₀ hR).symm) (ballDilation x₀ hR x) =
      R⁻¹ • fderiv ℝ φ x := by
  let e := ballDilation x₀ hR
  let S : Euclidean n →L[ℝ] Euclidean n := R⁻¹ • ContinuousLinearMap.id ℝ _
  have hs (y : Euclidean n) : HasFDerivAt (e.symm : Euclidean n → Euclidean n) S y := by
    rw [show (e.symm : Euclidean n → Euclidean n) = (fun y : Euclidean n => R⁻¹ • (y - x₀)) from
      funext (ballDilation_symm_apply x₀ hR)]
    have hd := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀
    exact hd.const_smul R⁻¹
  have hd := (hφ (e.symm (e x))).hasFDerivAt.comp (e x) (hs (e x))
  rw [e.symm_apply_apply] at hd
  rw [hd.fderiv]
  ext v
  simp [S]

private theorem integral_test_eq_setIntegral {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set (Euclidean n)}
    {φ : Euclidean n → ℝ} (hφ : SmoothCompactlySupportedIn U φ)
    (u : Euclidean n → Y) (v : Euclidean n) :
    (∫ x, fderiv ℝ φ x v • u x) = ∫ x in U, fderiv ℝ φ x v • u x := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (hφ.2.2 (tsupport_fderiv_subset ℝ h)))
  rw [hz, zero_apply, zero_smul]

private theorem integral_test_eq_setIntegral' {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set (Euclidean n)}
    {φ : Euclidean n → ℝ} (hφ : SmoothCompactlySupportedIn U φ) (u : Euclidean n → Y) :
    (∫ x, φ x • u x) = ∫ x in U, φ x • u x := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), zero_smul]

/-- Pulling a map back by a positive dilation and dividing its values by the
dilation factor pulls back the weak gradient without changing its values. -/
theorem HasW1pGradient.rescale_ball {n N : ℕ} {x₀ : Euclidean n} {R : ℝ} (hR : 0 < R)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 (ball x₀ R) u G) :
    HasW1pGradient 2 (ball 0 1) (fun x => R⁻¹ • u (ballDilation x₀ hR x))
      (G ∘ ballDilation x₀ hR) := by
  let e := ballDilation x₀ hR
  let U := ball (0 : Euclidean n) 1
  let V := ball x₀ R
  let U₀ (x : Euclidean n) := R⁻¹ • u (e x)
  have he := ballDilation_map_restrict_ball x₀ hR 1
  rw [mul_one] at he
  have hU₀ : MemLp U₀ 2 (volume.restrict U) := by
    have hu' := hu.1.smul_measure (c := ENNReal.ofReal ((R ^ n)⁻¹)) ENNReal.ofReal_ne_top
    change MemLp (R⁻¹ • (u ∘ (ballDilation x₀ hR))) 2 (volume.restrict (ball 0 1))
    exact ((he.symm ▸ hu').comp_of_map e.continuous.measurable.aemeasurable).const_smul R⁻¹
  have hG₀ : MemLp (G ∘ e) 2 (volume.restrict U) := by
    have hG' := hu.2.1.smul_measure (c := ENNReal.ofReal ((R ^ n)⁻¹)) ENNReal.ofReal_ne_top
    exact (he.symm ▸ hG').comp_of_map e.continuous.measurable.aemeasurable
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (isCompact_closedBall (0 : Euclidean n) 1).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  have hui : IntegrableOn U₀ U := hU₀.integrable (by norm_num)
  have hGi : IntegrableOn (G ∘ e) U := hG₀.integrable (by norm_num)
  refine ⟨hU₀, hG₀, hui.locallyIntegrableOn, hGi.locallyIntegrableOn, ?_⟩
  intro φ hφ d
  let ψ := φ ∘ e.symm
  have hψ := smooth_test_ballDilation_symm x₀ hR hφ
  have hweak := hu.2.2.2.2 ψ hψ d
  rw [integral_test_eq_setIntegral' hψ, integral_test_eq_setIntegral hψ] at hweak
  rw [integral_test_eq_setIntegral' hφ, integral_test_eq_setIntegral hφ]
  have hψe (x : Euclidean n) : ψ (e x) = φ x := by simp [ψ]
  have hψDe (x : Euclidean n) : fderiv ℝ ψ (e x) = R⁻¹ • fderiv ℝ φ x :=
    fderiv_test_ballDilation_symm x₀ hR (hφ.1.differentiable (by simp)) x
  have he₁ : (∫ x in U, φ x • (G ∘ e) x d) =
      ((R ^ n)⁻¹ : ℝ) • ∫ y in V, ψ y • G y d := by
    have hi := integral_ballDilation x₀ hR 1 (fun y => ψ y • G y d)
    change (∫ x in U, ψ (e x) • G (e x) d) =
      ((R ^ n)⁻¹ : ℝ) • ∫ y in ball x₀ (R * 1), ψ y • G y d at hi
    simpa only [hψe, mul_one, comp_apply] using hi
  have he₂ : (∫ x in U, fderiv ℝ φ x d • U₀ x) =
      ((R ^ n)⁻¹ : ℝ) • ∫ y in V, fderiv ℝ ψ y d • u y := by
    have hi := integral_ballDilation x₀ hR 1 (fun y => fderiv ℝ ψ y d • u y)
    change (∫ x in U, fderiv ℝ ψ (e x) d • u (e x)) =
      ((R ^ n)⁻¹ : ℝ) • ∫ y in ball x₀ (R * 1), fderiv ℝ ψ y d • u y at hi
    simpa only [hψDe, mul_one, smul_apply, smul_eq_mul, U₀, smul_smul, mul_comm] using hi
  change (∫ x in U, φ x • (G ∘ e) x d) = -∫ x in U, fderiv ℝ φ x d • U₀ x
  rw [he₁, he₂, hweak, smul_neg]

/-- The constant-coefficient equation is invariant under the same change
of scale. -/
theorem SolvesLinearSystem.rescale_ball {n N : ℕ} {x₀ : Euclidean n} {R : ℝ} (hR : 0 < R)
    {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (h : SolvesLinearSystem A (ball x₀ R) G) :
    SolvesLinearSystem A (ball 0 1) (G ∘ ballDilation x₀ hR) := by
  let e := ballDilation x₀ hR
  let U := ball (0 : Euclidean n) 1
  intro φ hφ
  let ψ := φ ∘ e.symm
  have hψ := smooth_test_ballDilation_symm x₀ hR hφ
  have hψDe (x : Euclidean n) : fderiv ℝ ψ (e x) = R⁻¹ • fderiv ℝ φ x :=
    fderiv_test_ballDilation_symm x₀ hR (hφ.1.differentiable (by simp)) x
  let M := gradientMatrixCLM n N
  let L (x : Euclidean n) := A (M (G (e x))) (M (fderiv ℝ φ x))
  have hi := integral_ballDilation (Y := ℝ) x₀ hR 1
    (fun y => A (M (G y)) (M (fderiv ℝ ψ y)))
  change (∫ x in U, A (M (G (e x))) (M (fderiv ℝ ψ (e x)))) =
    ((R ^ n)⁻¹ : ℝ) • ∫ y in ball x₀ (R * 1), A (M (G y)) (M (fderiv ℝ ψ y)) at hi
  simp_rw [hψDe, map_smul, smul_eq_mul, integral_const_mul, mul_one] at hi
  have hz : (∫ y in ball x₀ R, A (M (G y)) (M (fderiv ℝ ψ y))) = 0 := h ψ hψ
  rw [hz, mul_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hR.ne')

/-- Gradient oscillation on any ball, in the Frobenius norm used for the
energy. The decay constant is independent of the ball and of the system. -/
theorem exists_linearSystem_matrix_oscillation_ball {n N : ℕ} (hn : 0 < n)
    {ν L : ℝ} (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
      {x₀ : Euclidean n} {R : ℝ} (_hR : 0 < R)
      {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
      ‖A‖ ≤ L → (∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z) →
      HasW1pGradient 2 (ball x₀ R) u G → SolvesLinearSystem A (ball x₀ R) G →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → ∃ P : GradientMatrix N n,
        (∫ x in ball x₀ (R * θ), ‖gradientMatrix (G x) - P‖ ^ 2) ≤
          C * θ ^ (n + 2) * (∫ z in ball x₀ R, ‖gradientMatrix (G z)‖ ^ 2) := by
  obtain ⟨C, hC, hosc⟩ := exists_linearSystem_gradient_oscillation (N := N) (L := L) hn hν
  obtain ⟨K, hK, hKm⟩ := exists_norm_le_norm_gradientMatrix n N
  let M := gradientMatrixCLM n N
  refine ⟨‖M‖ ^ 2 * C * K ^ 2 + 1, by positivity, ?_⟩
  intro A x₀ R hR u G hL hco hu h θ hθ hθ'
  let e := ballDilation x₀ hR
  let F := G ∘ e
  have hu' := hu.rescale_ball hR
  obtain ⟨P, hP⟩ := hosc hL hco hu' (h.rescale_ball hR) θ hθ hθ'
  have hP' : (∫ x in ball x₀ (R * θ), ‖G x - P‖ ^ 2) ≤
      C * θ ^ (n + 2) * (∫ z in ball x₀ R, ‖G z‖ ^ 2) := by
    change (∫ x in ball 0 θ, ‖F x - P‖ ^ 2) ≤
      C * θ ^ (n + 2) * (∫ z in ball 0 1, ‖F z‖ ^ 2) at hP
    have h₁ := integral_ballDilation x₀ hR θ (fun x => ‖G x - P‖ ^ 2)
    have h₂ := integral_ballDilation x₀ hR 1 (fun x => ‖G x‖ ^ 2)
    change (∫ x in ball 0 θ, ‖F x - P‖ ^ 2) = _ at h₁
    change (∫ z in ball 0 1, ‖F z‖ ^ 2) = _ at h₂
    rw [h₁, h₂, smul_eq_mul, smul_eq_mul, mul_one] at hP
    exact (mul_le_mul_iff_right₀ (show 0 < (R ^ n)⁻¹ by positivity)).mp
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hP)
  refine ⟨M P, ?_⟩
  let W := ball x₀ (R * θ)
  let V := ball x₀ R
  have hWV : W ⊆ V := ball_subset_ball (by nlinarith)
  have hfinite : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  have hG : MemLp G 2 (volume.restrict W) := hu.2.1.mono_measure (Measure.restrict_mono hWV le_rfl)
  have hZ := (hG.sub (memLp_const P)).continuousLinearMap_comp M
  have hEm (Z : Euclidean n →L[ℝ] Euclidean N) :
      ‖M Z‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖Z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm Z) _
  have hE : (∫ z in V, ‖G z‖ ^ 2) ≤ K ^ 2 * ∫ z in V, ‖M (G z)‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (hu.2.1.integrable_norm_pow (p := 2) (by decide))
      ((MemLp.integrable_norm_pow (p := 2) (hu.2.1.continuousLinearMap_comp M) (by decide)).const_mul _)
      (fun z => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hKm _) _)
  change (∫ x in W, ‖M (G x) - M P‖ ^ 2) ≤ _
  simp_rw [← map_sub]
  calc
    _ ≤ ∫ x in W, ‖M‖ ^ 2 * ‖G x - P‖ ^ 2 :=
      integral_mono (hZ.integrable_norm_pow (p := 2) (by decide))
        ((MemLp.integrable_norm_pow (p := 2) (hG.sub (memLp_const P)) (by decide)).const_mul _)
        (fun x => hEm (G x - P))
    _ = ‖M‖ ^ 2 * ∫ x in W, ‖G x - P‖ ^ 2 := integral_const_mul _ _
    _ ≤ ‖M‖ ^ 2 * (C * θ ^ (n + 2) * (K ^ 2 * ∫ z in V, ‖M (G z)‖ ^ 2)) := by
      gcongr
      exact hP'.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    _ ≤ _ := by
      rw [show ‖M‖ ^ 2 * (C * θ ^ (n + 2) * (K ^ 2 * ∫ z in V, ‖M (G z)‖ ^ 2)) =
        (‖M‖ ^ 2 * C * K ^ 2) * (θ ^ (n + 2) * ∫ z in V, ‖M (G z)‖ ^ 2) by ring]
      rw [mul_assoc (‖M‖ ^ 2 * C * K ^ 2 + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hθ.le _)
        (integral_nonneg (fun _ => sq_nonneg _)))

end FatSingularSets
