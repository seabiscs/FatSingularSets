module

public import FatSingularSets.LinearSystemMollify
public import FatSingularSets.SobolevClosure

@[expose] public section

/-! # Local chain rule for a continuous Sobolev field -/

open Filter MeasureTheory Metric Function Set
open scoped ENNReal ContDiff Topology

namespace FatSingularSets
namespace WeakChain

variable {n : ℕ} {a : Euclidean n} {R r : ℝ}
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {u : Euclidean n → Y} {G : Euclidean n → Euclidean n →L[ℝ] Y}

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem memLp_ball_of_continuousOn (hu : ContinuousOn u (closedBall a r)) :
    MemLp u 2 (volume.restrict (ball a r)) := by
  have : IsFiniteMeasure (volume.restrict (ball a r)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (isCompact_closedBall a r).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  obtain ⟨C, hC⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn hu
  refine (memLp_const (1 : ℝ)).of_le_mul (c := C)
    ((hu.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) ?_
  exact ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
    simpa only [norm_one, mul_one] using hC x (ball_subset_closedBall hx)

theorem approx (hr : r < R) (hu : HasW1pGradient 2 (ball a R) u G)
    (hc : ContinuousOn u (closedBall a R)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ v : Euclidean n → Y, ContDiff ℝ ∞ v ∧
      (∀ x ∈ ball a r, dist (v x) (u x) ≤ δ) ∧
      eLpNorm (fderiv ℝ v - G) 2 (volume.restrict (ball a r)) ≤ ENNReal.ofReal ε := by
  let U := ball a R
  have hu₀ : MemLp (U.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hu.1
  have hG₀ : MemLp (U.indicator G) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hu.2.1
  obtain ⟨s, hs, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall a R).uniformContinuousOn_of_continuous hc) δ hδ
  obtain ⟨b, hb, happ⟩ := exists_radius_eLpNorm_sobolevMollify_sub_lt hG₀ hε
  let t := min b (min s (R - r))
  have ht : 0 < t := lt_min hb (lt_min hs (sub_pos.mpr hr))
  have hgap : r + t ≤ R := by
    have := (min_le_right b (min s (R - r))).trans (min_le_right _ _)
    dsimp [t]
    linarith
  let η : ContDiffBump (0 : Euclidean n) := ⟨t / 2, t, by positivity, by linarith⟩
  let ρ := η.normed volume
  have hρ : ContDiff ℝ ∞ ρ := η.contDiff_normed
  have hρc : HasCompactSupport ρ := η.hasCompactSupport_normed
  have hρs : support ρ ⊆ ball 0 t := (η.support_normed_eq (μ := volume)).subset
  have hρsc : tsupport ρ ⊆ closedBall 0 t :=
    closure_minimal (hρs.trans ball_subset_closedBall) isClosed_closedBall
  have hρ₀ : ∀ x, 0 ≤ ρ x := η.nonneg_normed
  have hρ₁ : ∫ x, ρ x = 1 := η.integral_normed
  have hu' := hu₀.locallyIntegrable (by norm_num)
  refine ⟨sobolevMollify ρ (U.indicator u), contDiff_sobolevMollify hρ hρc hu', ?_, ?_⟩
  · intro x hx
    rw [sobolevMollify, convolution_flip]
    refine dist_convolution_le hδ.le hρs hρ₀ hρ₁ hu₀.aestronglyMeasurable ?_
    intro y hy
    have hyU : y ∈ U := by
      exact (dist_triangle y x a).trans_lt ((add_lt_add (mem_ball.mp hy) (mem_ball.mp hx)).trans_le
        (by linarith : t + r ≤ R))
    rw [indicator_of_mem hyU]
    exact (hmod y (ball_subset_closedBall hyU) x
      (ball_subset_closedBall (ball_subset_ball hr.le hx))
      ((mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  · have hlim := happ hρ.continuous hρc (hρs.trans (ball_subset_ball (min_le_left _ _))) hρ₀ hρ₁
    refine le_trans ?_ ((eLpNorm_mono_measure _ (Measure.restrict_le_self (s := ball a r))).trans hlim.le)
    apply le_of_eq
    refine eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, hu.2.2.fderiv_sobolevMollify_indicator hgap hρ hρc hρsc
      hu' (hG₀.locallyIntegrable (by norm_num)) hx, indicator_of_mem (ball_subset_ball hr.le hx)]

private theorem mul_small {M : ℝ≥0∞} (hM : M ≠ ⊤) {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t * M < b := by
  have h : Tendsto (fun t : ℝ => ENNReal.ofReal t * M) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h₀) (Or.inr hM)
  exact (eventually_mem_nhdsWithin.and (h.eventually (gt_mem_nhds hb))).exists

variable [FiniteDimensional ℝ Y]

set_option maxHeartbeats 900000 in
/-- Local chain rule. No global growth bound on the derivative of the
outer function is required. -/
theorem comp (hr : r < R) (hu : HasW1pGradient 2 (ball a R) u G)
    (hc : ContinuousOn u (closedBall a R)) {P : Y → Z} (hP : ContDiff ℝ 1 P) :
    HasW1pGradient 2 (ball a r) (P ∘ u) (fun x => (fderiv ℝ P (u x)).comp (G x)) := by
  let μ := volume.restrict (ball a r)
  let A := fderiv ℝ P
  have ha : Continuous A := hP.continuous_fderiv (by norm_num)
  let L := ContinuousLinearMap.compL ℝ (Euclidean n) Y Z
  have hG : MemLp G 2 μ := hu.2.1.mono_measure
    (Measure.restrict_mono (ball_subset_ball hr.le) le_rfl)
  have hc' := hc.mono (closedBall_subset_closedBall hr.le)
  have hU := memLp_ball_of_continuousOn (hP.continuous.comp_continuousOn hc')
  obtain ⟨M, hM⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn hc'
  let K := closedBall (0 : Y) (M + 1)
  have hk : IsCompact K := isCompact_closedBall _ _
  have huK (x) (hx : x ∈ ball a r) : u x ∈ K :=
    mem_closedBall_zero_iff.mpr ((hM x (ball_subset_closedBall hx)).trans (by linarith))
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn ha.continuousOn
  have haμ : AEStronglyMeasurable (A ∘ u) μ :=
    ha.comp_aestronglyMeasurable ((hc'.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball)
  have hD : MemLp (fun x => (A (u x)).comp (G x)) 2 μ :=
    hG.of_le_mul (c := B) (L.aestronglyMeasurable_comp₂ haμ hG.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hB _ (huK x hx)) (norm_nonneg _)))
  refine ⟨hU, hD, hasWeakFDerivOn_of_eLpNorm_approximation (by norm_num) hU hD ?_⟩
  intro ε hε
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (isCompact_closedBall a r).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  have hone : MemLp (fun _ : Euclidean n => (1 : ℝ)) 2 μ := memLp_const _
  obtain ⟨b, hb, hbε⟩ := exists_between hε
  obtain ⟨t, ht, ht'⟩ := mul_small hone.eLpNorm_lt_top.ne hε
  obtain ⟨s, hs, hs'⟩ := mul_small hG.eLpNorm_lt_top.ne (ENNReal.half_pos hb.ne')
  obtain ⟨d, hd, hd'⟩ := mul_small (ENNReal.ofReal_ne_top (r := B)) (ENNReal.half_pos hb.ne')
  obtain ⟨σ, hσ, hσ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hP.continuous.continuousOn) t ht
  obtain ⟨τ, hτ, hτ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous ha.continuousOn) s hs
  obtain ⟨v, hv, hvu, hvG⟩ := approx hr hu hc hd
    (lt_min zero_lt_one (lt_min (half_pos hσ) (half_pos hτ)))
  have hvK (x) (hx : x ∈ ball a r) : v x ∈ K := by
    apply mem_closedBall_zero_iff.mpr
    have := (hvu x hx).trans (min_le_left _ _)
    rw [dist_eq_norm] at this
    exact (norm_le_norm_sub_add (v x) (u x)).trans (by linarith [hM x (ball_subset_closedBall hx)])
  have hsm := hP.comp (hv.of_le (by simp))
  have hW := memLp_ball_of_continuousOn (a := a) (r := r) hsm.continuous.continuousOn
  have hDW := memLp_ball_of_continuousOn (a := a) (r := r)
    (hsm.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨_, _, ⟨hW, hDW, HasWeakFDerivOn.of_contDiffOn isOpen_ball hsm.contDiffOn⟩, ?_, ?_⟩
  · apply lt_of_le_of_lt _ ht'
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hW.sub hU).aestronglyMeasurable
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
    rw [norm_one, mul_one, Pi.sub_apply, ← dist_eq_norm]
    exact (hσ' _ (hvK x hx) _ (huK x hx)
      (((hvu x hx).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
        (half_lt_self hσ))).le
  · let Q (x : Euclidean n) := (A (v x)).comp (fderiv ℝ v x - G x)
    let T (x : Euclidean n) := (A (v x) - A (u x)).comp (G x)
    have hsplit : fderiv ℝ (P ∘ v) - (fun x => (A (u x)).comp (G x)) = Q + T := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Q, T, A,
        fderiv_comp x (hP.differentiable (by norm_num) _) (hv.differentiable (by simp) _),
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      abel
    have hav : AEStronglyMeasurable (A ∘ v) μ := (ha.comp hv.continuous).aestronglyMeasurable
    have hQ : AEStronglyMeasurable Q μ := L.aestronglyMeasurable_comp₂ hav
      ((hv.continuous_fderiv (by simp)).aestronglyMeasurable.sub hG.aestronglyMeasurable)
    have hT : AEStronglyMeasurable T μ :=
      L.aestronglyMeasurable_comp₂ (hav.sub haμ) hG.aestronglyMeasurable
    rw [hsplit]
    refine lt_of_le_of_lt ((eLpNorm_add_le (f := Q) (g := T) (p := 2) (μ := μ) (by norm_num)).trans ?_) hbε
    rw [← ENNReal.add_halves b]
    apply add_le_add
    · rw [mul_comm] at hd'
      refine le_trans ?_ hd'.le
      refine le_trans ?_ (mul_le_mul_right hvG (ENNReal.ofReal B))
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hQ
      exact ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hB _ (hvK x hx)) (norm_nonneg _))
    · refine le_trans ?_ hs'.le
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hT
      refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← dist_eq_norm]
      exact (hτ' _ (hvK x hx) _ (huK x hx)
        (((hvu x hx).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
          (half_lt_self hτ))).le

end WeakChain
end FatSingularSets
