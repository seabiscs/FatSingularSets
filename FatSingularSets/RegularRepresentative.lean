module

public import FatSingularSets.LinearSystemMollify
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! # Classical representatives on the regular set

The weak derivative is an equivalence class. On a regular ball we approximate
the map in L² and the derivative uniformly, then identify the classical
primitive by a subsequence converging almost everywhere. Local primitives
agree everywhere on open intersections.
-/

open Filter MeasureTheory Metric Function Set
open scoped ENNReal ContDiff Topology

namespace FatSingularSets
namespace RegularRepresentative

variable {n N : ℕ} {u : Euclidean n → Euclidean N}
    {G H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {a : Euclidean n} {R r : ℝ}

private theorem continuous_gradient (hu : HasWeakFDerivOn (ball a R) u G)
    (hc : ContinuousOn H (closedBall a R)) (he : H =ᵐ[volume.restrict (ball a R)] G) :
    HasWeakFDerivOn (ball a R) u H := by
  refine ⟨hu.1, (hc.mono ball_subset_closedBall).locallyIntegrableOn measurableSet_ball, ?_⟩
  intro φ hφ v
  refine (integral_congr_ae ?_).trans (hu.2.2 φ hφ v)
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp he] with x hx
  by_cases h : x ∈ ball a R
  · rw [hx h]
  · have hz : φ x = 0 := by
      by_contra hn
      exact h (hφ.2.2 (subset_tsupport φ hn))
    simp [hz]

set_option maxHeartbeats 600000 in
private theorem approximation (hr : r < R)
    (hu : HasW1pGradient 2 (ball a R) u H) (hc : ContinuousOn H (closedBall a R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euclidean n → Euclidean N, ContDiff ℝ ∞ v ∧
      eLpNorm (v - (ball a R).indicator u) 2 volume < ENNReal.ofReal ε ∧
      ∀ x ∈ ball a r, dist (fderiv ℝ v x) (H x) ≤ ε := by
  let U := ball a R
  have hu₀ : MemLp (U.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hu.1
  have hH₀ : MemLp (U.indicator H) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hu.2.1
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall a R).uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨b, hb, happ⟩ := exists_radius_eLpNorm_sobolevMollify_sub_lt hu₀ hε
  let t := min b (min δ (R - r))
  have ht : 0 < t := lt_min hb (lt_min hδ (sub_pos.mpr hr))
  have hgap : r + t ≤ R := by
    have := (min_le_right b (min δ (R - r))).trans (min_le_right _ _)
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
  refine ⟨sobolevMollify ρ (U.indicator u), contDiff_sobolevMollify hρ hρc hu',
    happ hρ.continuous hρc (hρs.trans (ball_subset_ball (min_le_left _ _))) hρ₀ hρ₁, ?_⟩
  intro x hx
  rw [hu.2.2.fderiv_sobolevMollify_indicator hgap hρ hρc hρsc hu'
    (hH₀.locallyIntegrable (by norm_num)) hx, sobolevMollify, convolution_flip]
  refine dist_convolution_le hε.le hρs hρ₀ hρ₁ hH₀.aestronglyMeasurable ?_
  intro y hy
  have hyU : y ∈ U := by
    exact (dist_triangle y x a).trans_lt ((add_lt_add (mem_ball.mp hy) (mem_ball.mp hx)).trans_le
      (by linarith : t + r ≤ R))
  rw [indicator_of_mem hyU]
  exact (hmod y (ball_subset_closedBall hyU) x
    (ball_subset_closedBall (ball_subset_ball hr.le hx))
    ((mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le

/-- Local primitive with a prescribed continuous representative of the
weak gradient. The derivative conclusion holds at every interior point. -/
theorem on_ball (hr : 0 < r) (hrR : r < R)
    (hu : HasW1pGradient 2 (ball a R) u G) (hc : ContinuousOn H (closedBall a R))
    (he : H =ᵐ[volume.restrict (ball a R)] G) :
    ∃ v : Euclidean n → Euclidean N, v =ᵐ[volume.restrict (ball a r)] u ∧
      ContDiffOn ℝ 1 v (ball a r) ∧ EqOn (fderiv ℝ v) H (ball a r) := by
  have hw : HasW1pGradient 2 (ball a R) u H :=
    ⟨hu.1, (memLp_congr_ae he).mpr hu.2.1, continuous_gradient hu.2.2 hc he⟩
  obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hsm hLp hD using fun j => approximation hrR hw hc (hε j)
  let u₀ := (ball a R).indicator u
  have heLp : Tendsto (fun j => eLpNorm (f j - u₀) 2 volume) atTop (𝓝 0) := by
    have hl := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun j => bot_le) (fun j => (hLp j).le)
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) heLp).exists_seq_tendsto_ae
  let F (i : ℕ) := f (σ i)
  let D (i : ℕ) := fderiv ℝ (F i)
  have hd : TendstoUniformlyOn D H atTop (ball a r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun b hb => ?_
    filter_upwards [(hlim.comp hσ.tendsto_atTop).eventually (gt_mem_nhds hb)] with i hi x hx
    rw [dist_comm]
    exact (hD (σ i) x hx).trans_lt hi
  have hf : ∀ i, ∀ x ∈ ball a r, HasFDerivAt (F i) (D i x) x :=
    fun i x _ => ((hsm (σ i)).differentiable (by simp) x).hasFDerivAt
  obtain ⟨x₀, hx, ht⟩ := (Measure.dense_of_ae hae).inter_open_nonempty
    (ball a r) isOpen_ball (nonempty_ball.mpr hr)
  have hpt : ∀ x ∈ ball a r, ∃ y, Tendsto (fun i => F i x) atTop (𝓝 y) := fun x hx' =>
    cauchySeq_tendsto_of_complete (cauchy_map_of_uniformCauchySeqOn_fderiv isOpen_ball
      (convex_ball a r).isPreconnected hd.uniformCauchySeqOn hf hx hx' ht.cauchy_map)
  choose! v hv using hpt
  have hder (x) (hx : x ∈ ball a r) := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hd hf hv hx
  have heq : EqOn (fderiv ℝ v) H (ball a r) := fun x hx => (hder x hx).fderiv
  refine ⟨v, ?_, ?_, heq⟩
  · filter_upwards [ae_restrict_of_ae (s := ball a r) hae, ae_restrict_mem measurableSet_ball]
      with x ht' hx'
    have h := tendsto_nhds_unique (hv x hx') ht'
    exact h.trans (indicator_of_mem (ball_subset_ball hrR.le hx') _)
  · rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx' => (hder x hx').differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr ((hc.mono
      ((ball_subset_ball hrR.le).trans ball_subset_closedBall)).congr heq)

end RegularRepresentative

/-- A single representative on the entire regular set, with the supplied
weak gradient as its classical derivative almost everywhere. -/
theorem HasLocalW12Gradient.exists_contDiffOn_one_regularSet {n N : ℕ}
    {Ω : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) :
    ∃ v : Euclidean n → Euclidean N, v =ᵐ[volume.restrict Ω] u ∧
      ContDiffOn ℝ 1 v (regularSet Ω G) ∧
      fderiv ℝ v =ᵐ[volume.restrict (regularSet Ω G)] G := by
  classical
  let S := regularSet Ω G
  have hS : IsOpen S := isOpen_regularSet Ω G
  have hloc : ∀ a : S, ∃ U : Set (Euclidean n), IsOpen U ∧ a.val ∈ U ∧ U ⊆ S ∧
      ∃ v : Euclidean n → Euclidean N, v =ᵐ[volume.restrict U] u ∧
        ContDiffOn ℝ 1 v U ∧ fderiv ℝ v =ᵐ[volume.restrict U] G := by
    intro a
    obtain ⟨V, hV, ha, hVΩ, H, hc, he⟩ := a.property
    obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds ha)
    have hsub := ball_subset_closedBall.trans hB
    obtain ⟨hu₂, hG₂⟩ := hu.2 _ (isCompact_closedBall _ _) (hB.trans hVΩ)
    have hW : HasW1pGradient 2 (ball a.val R) u G :=
      ⟨hu₂.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),
       hG₂.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl),
       hu.1.mono (hsub.trans hVΩ)⟩
    obtain ⟨v, hv, hC, hD⟩ := RegularRepresentative.on_ball (half_pos hR)
      (half_lt_self hR) hW (hc.mono hB) (ae_restrict_of_ae_restrict_of_subset hsub he)
    have hUV := (ball_subset_ball (half_lt_self hR).le).trans hsub
    refine ⟨_, isOpen_ball, mem_ball_self (half_pos hR), fun x hx =>
      ⟨V, hV, hUV hx, hVΩ, H, hc, he⟩, v, hv, hC, ?_⟩
    exact EventuallyEq.trans (g := H) (ae_restrict_of_forall_mem measurableSet_ball hD)
      (ae_restrict_of_ae_restrict_of_subset hUV he)
  choose U ho ha hs f he hc hd using hloc
  let v (x : Euclidean n) := if hx : x ∈ S then f ⟨x, hx⟩ x else u x
  have heq (a : S) : EqOn v (f a) (U a) := by
    intro x hx
    let b : S := ⟨x, hs a hx⟩
    have hab : f b =ᵐ[volume.restrict (U b ∩ U a)] f a :=
      EventuallyEq.trans (g := u) (ae_restrict_of_ae_restrict_of_subset inter_subset_left (he b))
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (he a).symm)
    dsimp only [v]
    rw [dite_eq_left (hs a hx)]
    exact Measure.eqOn_open_of_ae_eq hab ((ho b).inter (ho a))
      ((hc b).continuousOn.mono inter_subset_left) ((hc a).continuousOn.mono inter_subset_right)
      ⟨ha b, hx⟩
  have hcover : S ⊆ ⋃ a, U a := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, ha ⟨x, hx⟩⟩
  obtain ⟨T, ht, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  rw [← hT] at hcover
  have hae : v =ᵐ[volume.restrict S] u := by
    apply ae_restrict_of_ae_restrict_of_subset hcover
    exact (ae_restrict_biUnion_iff U ht _).mpr fun a _ =>
      EventuallyEq.trans (g := f a) (ae_restrict_of_forall_mem (ho a).measurableSet (heq a)) (he a)
  refine ⟨v, ?_, ?_, ?_⟩
  · apply ae_restrict_of_ae
    filter_upwards [(ae_restrict_iff' hS.measurableSet).mp hae] with x hx
    by_cases h : x ∈ S
    · exact hx h
    · exact dite_eq_right h
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    let a : S := ⟨x, hx⟩
    exact ⟨U a, ho a, ha a, ((hc a).congr (heq a)).mono inter_subset_right⟩
  · apply ae_restrict_of_ae_restrict_of_subset hcover
    refine (ae_restrict_biUnion_iff U ht _).mpr fun a _ => ?_
    refine EventuallyEq.trans (g := fderiv ℝ (f a)) ?_ (hd a)
    exact ae_restrict_of_forall_mem (ho a).measurableSet fun x hx =>
      (show v =ᶠ[𝓝 x] f a from eventually_of_mem ((ho a).mem_nhds hx) (heq a)).fderiv_eq

end FatSingularSets
