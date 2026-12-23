module

public import FatSingularSets.ExcessIteration
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Continuous representatives from excess decay
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
theorem ballAverage_eq_closedBallAverage (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (f : X → Y) (x : X) {r : ℝ} (hr : 0 < r) :
    ballAverage μ f x r = ⨍ y in closedBall x r, f y ∂μ := by
  have ha : ball x r =ᵐ[μ] closedBall x r := by
    have hs : ∀ᵐ y ∂μ, y ∉ sphere x r := by
      rw [ae_iff]
      rw [show {y : X | ¬ y ∉ sphere x r} = sphere x r by ext; simp]
      exact Measure.addHaar_sphere_of_ne_zero μ x hr.ne'
    filter_upwards [hs] with y hy
    simp only [mem_sphere] at hy
    -- Outside the null set, membership in the two sets agrees.
    exact propext (lt_iff_le_and_ne.trans (and_iff_left hy))
  unfold ballAverage
  rw [Measure.restrict_congr_set ha]

/-- Differentiation of the locally square-integrable function on any set of
centers whose initial balls stay in one ball of square integrability. -/
theorem ae_tendsto_ballAverage_of_memLp (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {U T : Set X} {r θ : ℝ} (hT : MeasurableSet T) (hTfin : μ T ≠ ⊤)
    (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hUT : ∀ x ∈ U, ball x r ⊆ T) (hU : MeasurableSet U)
    (hf : MemLp f 2 (μ.restrict T)) :
    ∀ᵐ x ∂ μ.restrict U,
      Tendsto (fun k : ℕ => ballAverage μ f x (θ ^ k * r)) atTop (𝓝 (f x)) := by
  let g := T.indicator f
  let : IsFiniteMeasure (μ.restrict T) := ⟨by simpa using hTfin.lt_top⟩
  have hg : Integrable g μ := (integrable_indicator_iff hT).mpr (hf.integrable (by norm_num))
  have hrlim : Tendsto (fun k : ℕ => θ ^ k * r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).mul_const r
    · exact mul_pos (pow_pos hθ _) hr
  have hdiff := (IsUnifLocDoublingMeasure.ae_tendsto_average μ hg.locallyIntegrable (1 : ℝ)).filter_mono
    (ae_mono (Measure.restrict_le_self (s := U)))
  filter_upwards [hdiff, ae_restrict_mem hU] with x hx hxU
  have hcenters : ∀ᶠ k : ℕ in atTop, x ∈ closedBall x (1 * (θ ^ k * r)) :=
    Eventually.of_forall fun k => mem_closedBall_self (by positivity)
  have hc := hx (fun _ : ℕ => x) (fun k : ℕ => θ ^ k * r) hrlim hcenters
  have hxT := hUT x hxU (mem_ball_self hr)
  have hgx : g x = f x := indicator_of_mem hxT _
  rw [hgx] at hc
  convert hc using 1
  funext k
  have hs : 0 < θ ^ k * r := mul_pos (pow_pos hθ _) hr
  rw [← ballAverage_eq_closedBallAverage μ g x hs]
  apply average_congr
  apply (ae_restrict_iff' measurableSet_ball).mpr
  exact Eventually.of_forall fun y hy =>
    (indicator_of_mem
      (hUT x hxU (ball_subset_ball (mul_le_of_le_one_left hr.le
        (pow_le_one₀ hθ.le hθ₁.le)) hy)) _).symm

/-- Uniform geometric decay of the root mean-square excess on a region yields
a continuous limit of means and a quantitative bound on the error at each scale. -/
theorem exists_continuousOn_of_ballExcess_decay (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {U : Set X} {r θ κ ε : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ < 1) (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hε : 0 ≤ ε) (hf : ∀ x ∈ U, MemLp f 2 (μ.restrict (ball x r)))
    (hE : ∀ x ∈ U, ∀ k : ℕ, ballExcess μ f x (θ ^ k * r) ≤ ε * κ ^ k) :
    ∃ g : X → Y, ContinuousOn g U ∧
      (∀ x ∈ U, Tendsto (fun k : ℕ => ballAverage μ f x (θ ^ k * r)) atTop (𝓝 (g x))) ∧
      ∀ x ∈ U, ∀ k : ℕ, dist (ballAverage μ f x (θ ^ k * r)) (g x) ≤
        (θ⁻¹ ^ Module.finrank ℝ X * ε / (1 - κ)) * κ ^ k := by
  let s (k : ℕ) := θ ^ k * r
  let a (x : X) (k : ℕ) := ballAverage μ f x (s k)
  let K : ℝ := θ⁻¹ ^ Module.finrank ℝ X
  let A := K * ε / (1 - κ)
  have hK : 0 ≤ K := pow_nonneg (inv_nonneg.mpr hθ.le) _
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hK hε) (sub_nonneg.mpr hκ₁.le)
  have hs (k : ℕ) : 0 < s k := mul_pos (pow_pos hθ _) hr
  have hs_le (k : ℕ) : s k ≤ r := mul_le_of_le_one_left hr.le (pow_le_one₀ hθ.le hθ₁.le)
  have hs_succ (k : ℕ) : s (k + 1) = θ * s k := by dsimp [s]; rw [pow_succ]; ring
  have hL (x : X) (hx : x ∈ U) (k : ℕ) : MemLp f 2 (μ.restrict (ball x (s k))) :=
    (hf x hx).mono_measure (Measure.restrict_mono (ball_subset_ball (hs_le k)) le_rfl)
  have hcompare (x : X) (hx : x ∈ U) (y : X) (k : ℕ)
      (hsub : ball y (s (k + 1)) ⊆ ball x (s k)) :
      dist (a x k) (a y (k + 1)) ≤ K * ε * κ ^ k := by
    have hsub' : ball y (θ * s k) ⊆ ball x (s k) := by simpa only [hs_succ] using hsub
    have h := dist_ballAverage_le_of_subset μ (hs k) hθ hsub' (hL x hx k)
    rw [← hs_succ] at h
    exact h.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hE x hx k) hK)
  have hinc (x : X) (hx : x ∈ U) (k : ℕ) : dist (a x k) (a x (k + 1)) ≤ K * ε * κ ^ k :=
    hcompare x hx x k (ball_subset_ball (by rw [hs_succ]; exact mul_le_of_le_one_left (hs k).le hθ₁.le))
  have hsum : Summable (fun k : ℕ => K * ε * κ ^ k) :=
    (summable_geometric_of_lt_one hκ hκ₁).mul_left _
  have hconv (x : X) (hx : x ∈ U) : ∃ y, Tendsto (a x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (hinc x hx) hsum)
  classical
  let g (x : X) : Y := if hx : x ∈ U then (hconv x hx).choose else 0
  have hg (x : X) (hx : x ∈ U) : Tendsto (a x) atTop (𝓝 (g x)) := by
    simpa only [g, dite_eq_left hx] using (hconv x hx).choose_spec
  have htail (x : X) (hx : x ∈ U) (k : ℕ) : dist (a x k) (g x) ≤ A * κ ^ k := by
    have h := dist_le_tsum_of_dist_le_of_tendsto _ (hinc x hx) hsum (hg x hx) k
    calc
      _ ≤ ∑' j : ℕ, K * ε * κ ^ (k + j) := h
      _ = (K * ε * κ ^ k) * (∑' j : ℕ, κ ^ j) := by
        simp only [pow_add, ← mul_assoc, tsum_mul_left]
      _ = _ := by rw [tsum_geometric_of_lt_one hκ hκ₁]; dsimp [A]; ring
  refine ⟨g, ?_, hg, htail⟩
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  have hlim : Tendsto (fun k : ℕ => (2 * A * κ + 2 * K * ε) * κ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ₁).const_mul (2 * A * κ + 2 * K * ε)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  have hδ : 0 < (1 - θ) * s k := mul_pos (sub_pos.mpr hθ₁) (hs k)
  refine ⟨_, hδ, ?_⟩
  intro y hy hxy
  have hsub : ball y (s (k + 1)) ⊆ ball x (s k) := by
    intro z hz
    rw [mem_ball, hs_succ] at hz
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith only [hz, hxy]))
  have hcross := hcompare x hx y k hsub
  have hxx := hinc x hx k
  have hxg := htail x hx (k + 1)
  have hyg := htail y hy (k + 1)
  calc
    dist (g y) (g x) ≤ dist (a y (k + 1)) (g y) + dist (a x k) (a y (k + 1)) +
        dist (a x k) (a x (k + 1)) + dist (a x (k + 1)) (g x) := by
      have h₁ := dist_triangle (g y) (a y (k + 1)) (g x)
      have h₂ := dist_triangle (a y (k + 1)) (a x k) (g x)
      have h₃ := dist_triangle (a x k) (a x (k + 1)) (g x)
      rw [dist_comm (g y) (a y (k + 1))] at h₁
      rw [dist_comm (a y (k + 1)) (a x k)] at h₂
      linarith only [h₁, h₂, h₃]
    _ ≤ A * κ ^ (k + 1) + K * ε * κ ^ k + K * ε * κ ^ k + A * κ ^ (k + 1) :=
      add_le_add (add_le_add (add_le_add hyg hcross) hxx) hxg
    _ = (2 * A * κ + 2 * K * ε) * κ ^ k := by rw [pow_succ]; ring
    _ < η := hk k le_rfl

/-- Uniform excess decay and local square integrability yield a continuous
representative of the original function on the region of centers. -/
theorem exists_continuousOn_ae_eq_of_ballExcess_decay (μ : Measure X)
    [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {U T : Set X} {r θ κ ε : ℝ}
    (hT : MeasurableSet T) (hTfin : μ T ≠ ⊤) (hU : MeasurableSet U)
    (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ < 1) (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hε : 0 ≤ ε) (hUT : ∀ x ∈ U, ball x r ⊆ T) (hf : MemLp f 2 (μ.restrict T))
    (hE : ∀ x ∈ U, ∀ k : ℕ, ballExcess μ f x (θ ^ k * r) ≤ ε * κ ^ k) :
    ∃ g : X → Y, ContinuousOn g U ∧ g =ᵐ[μ.restrict U] f := by
  obtain ⟨g, hgc, hgl, _⟩ := exists_continuousOn_of_ballExcess_decay μ hr hθ hθ₁ hκ hκ₁
    hε (fun x hx => hf.mono_measure (Measure.restrict_mono (hUT x hx) le_rfl)) hE
  refine ⟨g, hgc, ?_⟩
  filter_upwards [ae_tendsto_ballAverage_of_memLp μ hT hTfin hr hθ hθ₁ hUT hU hf,
    ae_restrict_mem hU] with x hxf hxU
  exact tendsto_nhds_unique (hgl x hxU) hxf

/-- A single ball with small excess and reserve in its mean bound yields a
continuous representative on the concentric ball of half the radius. -/
theorem exists_continuousOn_ae_eq_of_singleScale (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {Ω : Set X} {x : X} {R M ε θ κ r : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hr : 0 < r) (hrR : r ≤ R) (hsub : ball x r ⊆ Ω)
    (hf : MemLp f 2 (μ.restrict (ball x r)))
    (hmean : ‖ballAverage μ f x r‖ +
      ((2 : ℝ) ^ Module.finrank ℝ X *
        (1 + 2 * (θ⁻¹ ^ Module.finrank ℝ X / (1 - κ)))) * ballExcess μ f x r ≤ M)
    (hexcess : 2 * (2 : ℝ) ^ Module.finrank ℝ X * ballExcess μ f x r ≤ ε)
    (himprove : HasBallExcessImprovement μ f Ω R M ε θ κ) :
    ∃ g : X → Y, ContinuousOn g (ball x (r / 2)) ∧ g =ᵐ[μ.restrict (ball x (r / 2))] f := by
  let K := (2 : ℝ) ^ Module.finrank ℝ X
  let A := θ⁻¹ ^ Module.finrank ℝ X / (1 - κ)
  have hK : 0 ≤ K := by positivity
  have hA : 0 ≤ A := div_nonneg (pow_nonneg (inv_nonneg.mpr hθ.le) _) (sub_pos.mpr hκ₁).le
  have hsmall : 0 < r / 2 := by positivity
  have hcontain (y : X) (hy : y ∈ ball x (r / 2)) : ball y (r / 2) ⊆ ball x r := by
    intro z hz
    rw [mem_ball] at hy hz ⊢
    exact (dist_triangle z y x).trans_lt (by linarith only [hy, hz])
  have hdecay (y : X) (hy : y ∈ ball x (r / 2)) (k : ℕ) :
      ballExcess μ f y (θ ^ k * (r / 2)) ≤ ε * κ ^ k := by
    have hcontain' : ball y ((1 / 2 : ℝ) * r) ⊆ ball x r := by
      convert hcontain y hy using 2; ring
    have hdist : dist (ballAverage μ f x r) (ballAverage μ f y (r / 2)) ≤
        K * ballExcess μ f x r := by
      simpa only [one_div, inv_inv, inv_mul_eq_div, K] using
        dist_ballAverage_le_of_subset μ hr (by norm_num : (0 : ℝ) < 1 / 2) hcontain' hf
    have hlocal : ballExcess μ f y (r / 2) ≤ 2 * K * ballExcess μ f x r := by
      simpa only [one_div, inv_inv, inv_mul_eq_div, K] using
        ballExcess_le_of_subset μ hr (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hcontain' hf
    have hnorm : ‖ballAverage μ f y (r / 2)‖ ≤ ‖ballAverage μ f x r‖ + K * ballExcess μ f x r := by
      rw [← dist_zero_right (ballAverage μ f y (r / 2)), ← dist_zero_right (ballAverage μ f x r)]
      exact (dist_triangle_left _ _ (ballAverage μ f x r)).trans (by linarith only [hdist])
    have hreserve : ‖ballAverage μ f y (r / 2)‖ +
        A * ballExcess μ f y (r / 2) ≤ M := by
      calc
        _ ≤ ‖ballAverage μ f x r‖ + K * ballExcess μ f x r +
              A * (2 * K * ballExcess μ f x r) :=
          add_le_add hnorm (mul_le_mul_of_nonneg_left hlocal hA)
        _ = ‖ballAverage μ f x r‖ + K * (1 + 2 * A) * ballExcess μ f x r := by ring
        _ ≤ M := hmean
    have hLp := hf.mono_measure (Measure.restrict_mono (hcontain y hy) le_rfl)
    have hε := hlocal.trans hexcess
    have h := ballExcess_decay_of_singleScale μ hθ hθ₁ hκ hκ₁ hsmall
      (show r / 2 ≤ R by linarith only [hr, hrR]) ((hcontain y hy).trans hsub)
      hLp hreserve hε himprove k
    exact h.1.trans (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left hε (pow_nonneg hκ _))
  have hε : 0 ≤ ε := (mul_nonneg (mul_nonneg (by norm_num) hK)
    (ballExcess_nonneg _ _ _ _)).trans hexcess
  exact exists_continuousOn_ae_eq_of_ballExcess_decay μ measurableSet_ball measure_ball_ne_top
    measurableSet_ball hsmall hθ hθ₁ hκ hκ₁ hε hcontain hf hdecay

/-- If the mean converges and the excess vanishes at dyadic scales, single-scale
improvement at every mean cutoff gives a neighborhood with a continuous
representative. -/
theorem exists_continuousOn_ae_eq_of_dyadicBallExcess (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {Ω : Set X} {x : X} {a : Y}
    (hballs : ∀ᶠ k in atTop, ball x (dyadicRadius k) ⊆ Ω ∧
      MemLp f 2 (μ.restrict (ball x (dyadicRadius k))))
    (havg : Tendsto (dyadicBallAverage μ f x) atTop (𝓝 a))
    (hE : Tendsto (dyadicBallExcess μ f x) atTop (𝓝 0))
    (himprove : ∀ M > 0, ∃ R ε θ κ : ℝ, 0 < R ∧ 0 < ε ∧ 0 < θ ∧ θ < 1 ∧
      0 ≤ κ ∧ κ < 1 ∧ HasBallExcessImprovement μ f Ω R M ε θ κ) :
    ∃ r > 0, ball x r ⊆ Ω ∧
      ∃ g : X → Y, ContinuousOn g (ball x r) ∧ g =ᵐ[μ.restrict (ball x r)] f := by
  let M := ‖a‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨R, ε, θ, κ, hR, hε, hθ, hθ₁, hκ, hκ₁, hstep⟩ := himprove M hM
  let K := (2 : ℝ) ^ Module.finrank ℝ X
  let C := K * (1 + 2 * (θ⁻¹ ^ Module.finrank ℝ X / (1 - κ)))
  have hmean : ∀ᶠ k in atTop, ‖dyadicBallAverage μ f x k‖ +
      C * dyadicBallExcess μ f x k ≤ M := by
    have hlim := havg.norm.add (hE.const_mul C)
    rw [mul_zero, add_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds (show ‖a‖ < M by dsimp [M]; linarith))).mono
      fun _ hk => hk.le
  have hexc : ∀ᶠ k in atTop, 2 * K * dyadicBallExcess μ f x k ≤ ε := by
    have hlim := hE.const_mul (2 * K)
    rw [mul_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds hε)).mono fun _ hk => hk.le
  have hrad : ∀ᶠ k in atTop, dyadicRadius k ≤ R :=
    (tendsto_dyadicRadius.eventually (gt_mem_nhds hR)).mono fun _ hk => hk.le
  obtain ⟨k, hk, hmk, hek, hrk⟩ := (hballs.and (hmean.and (hexc.and hrad))).exists
  have hr := dyadicRadius_pos k
  refine ⟨dyadicRadius k / 2, by positivity, ?_, ?_⟩
  · exact (ball_subset_ball (by linarith only [hr])).trans hk.1
  · exact exists_continuousOn_ae_eq_of_singleScale μ hθ hθ₁ hκ hκ₁ hr hrk hk.1 hk.2 hmk hek hstep

end FatSingularSets
