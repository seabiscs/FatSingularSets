module

public import FatSingularSets.LinearSystemExcess
public import FatSingularSets.LinearSystemMollify
public import FatSingularSets.LinearSystemOscillation

@[expose] public section

/-!
# Gradient oscillation of weak solutions
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

private theorem eLpNorm_two_pow_eq_ofReal_integral {X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X} {f : X → Y} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [show eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ from
      eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (p := 2) (by decide))
      (.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem memLp_indicator_ball {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {u : Euclidean n → Y} {r : ℝ} (hu : MemLp u 2 (volume.restrict (ball 0 r))) :
    MemLp ((ball 0 r).indicator u) 2 volume ∧ Integrable ((ball 0 r).indicator u) := by
  have hμ : IsFiniteMeasure (volume.restrict (ball (0 : Euclidean n) r)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (isCompact_closedBall (0 : Euclidean n) r).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  exact ⟨(memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hu,
    integrable_indicator_iff measurableSet_ball |>.mpr (hu.integrable (by norm_num))⟩

set_option maxHeartbeats 600000 in
/-- Weak solutions of the constant-coefficient linear system have the same
uniform squared L² gradient oscillation decay as the smooth system. -/
theorem exists_linearSystem_gradient_oscillation {n N : ℕ} (hn : 0 < n)
    {ν L : ℝ} (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
      {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
      ‖A‖ ≤ L → (∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z) →
      HasW1pGradient 2 (ball 0 1) u G → SolvesLinearSystem A (ball 0 1) G →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → ∃ P : Euclidean n →L[ℝ] Euclidean N,
        (∫ x in ball 0 θ, ‖G x - P‖ ^ 2) ≤
          C * θ ^ (n + 2) * (∫ z in ball 0 1, ‖G z‖ ^ 2) := by
  obtain ⟨C, hC, hosc⟩ := exists_linearSystem_gradient_oscillation_smooth (N := N) (L := L) hn hν
  refine ⟨2 * (1 + C), by positivity, ?_⟩
  intro A u G hL hco hu h θ hθ hθ'
  let X := Euclidean n
  let U := ball (0 : X) 1
  let U' := ball (0 : X) (3 / 4)
  let W := ball (0 : X) θ
  let E := ∫ z in U, ‖G z‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hW : W ⊆ U' := ball_subset_ball (by linarith)
  have hWU : W ⊆ U := hW.trans (ball_subset_ball (by norm_num))
  rcases hE.eq_or_lt with he | hE
  · refine ⟨0, ?_⟩
    simp only [sub_zero]
    change (∫ x in W, ‖G x‖ ^ 2) ≤ 2 * (1 + C) * θ ^ (n + 2) * E
    rw [← he, mul_zero, he]
    exact setIntegral_mono_set (hu.2.1.integrable_norm_pow (p := 2) (by decide))
      (.of_forall fun _ => sq_nonneg _) (.of_forall hWU)
  let u₀ := U.indicator u
  let G₀ := U.indicator G
  obtain ⟨hu₀, hu₀i⟩ := memLp_indicator_ball hu.1
  obtain ⟨hG₀, hG₀i⟩ := memLp_indicator_ball hu.2.1
  let ε := Real.sqrt (θ ^ (n + 2) * E)
  have hε : 0 < ε := Real.sqrt_pos_of_pos (by positivity)
  obtain ⟨s, hs, happ⟩ := exists_radius_eLpNorm_sobolevMollify_sub_lt hG₀ hε
  let t := min s (1 / 4)
  have ht : 0 < t := lt_min hs (by norm_num)
  let η : ContDiffBump (0 : X) := ⟨t / 2, t, by positivity, by linarith⟩
  let ρ := η.normed volume
  have hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ := η.contDiff_normed
  have hρc : HasCompactSupport ρ := η.hasCompactSupport_normed (μ := volume)
  have hρs : support ρ ⊆ ball 0 t := (η.support_normed_eq (μ := volume)).subset
  have hρsc : tsupport ρ ⊆ closedBall 0 t :=
    closure_minimal (hρs.trans ball_subset_closedBall) isClosed_closedBall
  have hρ₀ : ∀ x, 0 ≤ ρ x := η.nonneg_normed
  have hρ₁ : ∫ x, ρ x = 1 := η.integral_normed (μ := volume)
  have htgap : (3 / 4 : ℝ) + t ≤ 1 := by have := min_le_right s (1 / 4); linarith
  let v := sobolevMollify ρ u₀
  let H := sobolevMollify ρ G₀
  have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v := contDiff_sobolevMollify hρ hρc hu₀i.locallyIntegrable
  have hvD : EqOn (fderiv ℝ v) H U' :=
    hu.2.2.fderiv_sobolevMollify_indicator htgap hρ hρc hρsc hu₀i.locallyIntegrable hG₀i.locallyIntegrable
  have hsol₀ : SolvesLinearSystem A U G₀ := by
    intro φ hφ
    refine (integral_congr_ae ?_).trans (h φ hφ)
    refine (ae_restrict_iff' measurableSet_ball).mpr (.of_forall fun z hz => ?_)
    change A (gradientMatrix (U.indicator G z)) _ = A (gradientMatrix (G z)) _
    rw [indicator_of_mem hz]
  have hsolH := hsol₀.mollify htgap hρ.continuous hρc hρs hG₀i
  have hsolv : SolvesLinearSystem A U' (fderiv ℝ v) := by
    intro φ hφ
    refine (integral_congr_ae ?_).trans (hsolH φ hφ)
    refine (ae_restrict_iff' measurableSet_ball).mpr (.of_forall fun z hz => ?_)
    change A (gradientMatrix (fderiv ℝ v z)) _ = A (gradientMatrix (H z)) _
    rw [hvD hz]
  have hcontr : eLpNorm H 2 volume ≤ eLpNorm G₀ 2 volume :=
    eLpNorm_sobolevMollify_le hρ.continuous.measurable hρ₀
      (integrable_of_integral_eq_one hρ₁) hρ₁ hG₀.aestronglyMeasurable
  have hHLp : MemLp H 2 volume := memLp_iff.mpr (hcontr.trans_lt hG₀.eLpNorm_lt_top)
  have hE₀ : (∫ z, ‖G₀ z‖ ^ 2) = E := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
    · exact setIntegral_congr_fun measurableSet_ball (fun z hz => by simp [G₀, hz])
    · exact fun z hz => by simp [G₀, hz]
  have hEH : (∫ z in U', ‖fderiv ℝ v z‖ ^ 2) ≤ E := by
    have hc := ENNReal.rpow_le_rpow hcontr (show (0 : ℝ) ≤ 2 by norm_num)
    rw [eLpNorm_two_pow_eq_ofReal_integral hHLp, eLpNorm_two_pow_eq_ofReal_integral hG₀, hE₀] at hc
    calc
      _ = ∫ z in U', ‖H z‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by rw [hvD hz]
      _ ≤ ∫ z, ‖H z‖ ^ 2 :=
        setIntegral_le_integral (hHLp.integrable_norm_pow (p := 2) (by decide)) (.of_forall fun _ => sq_nonneg _)
      _ ≤ E := (ENNReal.ofReal_le_ofReal_iff hE.le).mp hc
  have herror : (∫ z in W, ‖G z - fderiv ℝ v z‖ ^ 2) ≤ θ ^ (n + 2) * E := by
    have hb := happ hρ.continuous hρc (hρs.trans (ball_subset_ball (min_le_left _ _))) hρ₀ hρ₁
    have hc := ENNReal.rpow_le_rpow hb.le (show (0 : ℝ) ≤ 2 by norm_num)
    rw [eLpNorm_two_pow_eq_ofReal_integral (hHLp.sub hG₀), ENNReal.rpow_two,
      ← ENNReal.ofReal_pow hε.le, Real.sq_sqrt (by positivity)] at hc
    calc
      _ = ∫ z in W, ‖(H - G₀) z‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by
          change ‖G z - fderiv ℝ v z‖ ^ 2 = ‖H z - U.indicator G z‖ ^ 2
          rw [hvD (hW hz), indicator_of_mem (hWU hz), norm_sub_rev]
      _ ≤ ∫ z, ‖(H - G₀) z‖ ^ 2 :=
        setIntegral_le_integral ((hHLp.sub hG₀).integrable_norm_pow (p := 2) (by decide))
          (.of_forall fun _ => sq_nonneg _)
      _ ≤ _ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hc
  let P := fderiv ℝ v 0
  refine ⟨P, ?_⟩
  let μ : Measure X := volume.restrict W
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (isCompact_closedBall (0 : X) θ).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  have hD : MemLp (fderiv ℝ v) 2 μ := (hv.continuous_fderiv (by simp)).memLp_two_ball 0 θ
  have hG : MemLp G 2 μ := hu.2.1.mono_measure (Measure.restrict_mono hWU le_rfl)
  have hsum := integral_norm_sq_add_le (hG.sub hD) (hD.sub (memLp_const P))
  simp only [Pi.sub_apply, sub_add_sub_cancel] at hsum
  have hf := hosc hL hco hv hsolv θ hθ hθ'
  calc
    _ ≤ 2 * (∫ z in W, ‖G z - fderiv ℝ v z‖ ^ 2)
        + 2 * (∫ z in W, ‖fderiv ℝ v z - P‖ ^ 2) := hsum
    _ ≤ 2 * (θ ^ (n + 2) * E) + 2 * (C * θ ^ (n + 2) * E) := by
      gcongr
      exact hf.trans (mul_le_mul_of_nonneg_left hEH (by positivity))
    _ = _ := by ring

end FatSingularSets
