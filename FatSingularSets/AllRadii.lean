module

public import FatSingularSets.PartialRegularity

@[expose] public section

/-!
# All-radii characterization of the singular set
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

private theorem eventually_radius_lt {R : ℝ} (hR : 0 < R) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R :=
  (nhdsGT_basis _).mem_of_mem hR

/-- An almost-everywhere bound from a constant controls the mean and excess. -/
theorem ballAverage_sub_and_excess_le {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Euclidean n → Y} {x : Euclidean n} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f 2 (volume.restrict (ball x r))) {a : Y}
    {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ᵐ y ∂volume.restrict (ball x r), ‖f y - a‖ ≤ ε) :
    ‖ballAverage volume f x r - a‖ ≤ ε ∧ ballExcess volume f x r ≤ 2 * ε := by
  let B := ball x r
  let μ : Measure (Euclidean n) := (volume B)⁻¹ • volume.restrict B
  have hB₀ : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBtop : volume B ≠ ⊤ := measure_ball_ne_top
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hB₀ hBtop]⟩
  have hb' : ∀ᵐ y ∂μ, ‖f y - a‖ ≤ ε := Measure.ae_smul_measure hb _
  let m := ballAverage volume f x r
  have hm : m = ∫ y, f y ∂μ := setAverage_eq' volume f B
  have hLp := hf.smul_measure (ENNReal.inv_ne_top.mpr hB₀)
  have hfi : Integrable f μ := hLp.integrable (by norm_num)
  have ha : Integrable (fun y => f y - a) μ := hfi.sub (integrable_const a)
  have hmean : ‖m - a‖ ≤ ε := by
    calc
      ‖m - a‖ = ‖∫ y, (f y - a) ∂μ‖ := by
        rw [hm, integral_sub hfi (integrable_const a), integral_const,
          probReal_univ, one_smul]
      _ ≤ ∫ y, ‖f y - a‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Euclidean n, ε ∂μ := integral_mono_ae ha.norm (integrable_const ε) hb'
      _ = ε := by rw [integral_const, probReal_univ, one_smul]
  refine ⟨hmean, ?_⟩
  have hsq : ∀ᵐ y ∂μ, ‖f y - m‖ ^ 2 ≤ (2 * ε) ^ 2 := hb'.mono fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le_norm_sub_add_norm_sub _ a _).trans
      (by rw [norm_sub_rev a m]; linarith)) _
  have hLpm : MemLp (fun y => f y - m) 2 μ := hLp.sub (memLp_const m)
  have hsqint := integral_mono_ae (hLpm.integrable_norm_pow (p := 2) (by decide))
    (integrable_const ((2 * ε) ^ 2)) hsq
  rw [integral_const, probReal_univ, one_smul] at hsqint
  rw [ballExcess, setAverage_eq']
  exact (Real.sqrt_le_sqrt hsqint).trans_eq (Real.sqrt_sq (by positivity))

set_option synthInstance.maxHeartbeats 100000 in
private theorem eventually_matrix_mean_sub_and_excess_le_of_regular {n N : ℕ}
    {Ω : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : HasLocalW12Gradient Ω u G) {x : Euclidean n} (hx : x ∈ regularSet Ω G) :
    ∃ a : GradientMatrix N n, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖ballAverage volume (fun z => gradientMatrix (G z)) x r - a‖ ≤ ε ∧
      ballExcess volume (fun z => gradientMatrix (G z)) x r ≤ 2 * ε := by
  obtain ⟨U, hU, hxU, hUΩ, g, hg, hge⟩ := hx
  let M := gradientMatrixCLM n N
  let f (z : Euclidean n) := M (G z)
  let c (z : Euclidean n) := M (g z)
  refine ⟨c x, fun ε hε => ?_⟩
  have hc : ContinuousAt c x :=
    (M.continuous.comp_continuousOn hg).continuousAt (hU.mem_nhds hxU)
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hU x hxU
  have hclosed : closedBall x (R / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hRsub
  have hLp0 := (hG.2 (closedBall x (R / 2)) (isCompact_closedBall _ _)
    (hclosed.trans hUΩ)).2.continuousLinearMap_comp M
  filter_upwards [eventually_radius_lt (lt_min hδ (by positivity : 0 < R / 2))]
    with r hr
  have hsub : ball x r ⊆ closedBall x (R / 2) :=
    (ball_subset_ball (hr.2.trans_le (min_le_right _ _)).le).trans ball_subset_closedBall
  have hLp : MemLp f 2 (volume.restrict (ball x r)) :=
    hLp0.mono_measure (Measure.restrict_mono hsub le_rfl)
  have heq := hge.filter_mono (ae_mono (Measure.restrict_mono (hsub.trans hclosed) le_rfl))
  refine ballAverage_sub_and_excess_le hr.1 hLp hε.le ?_
  filter_upwards [heq, ae_restrict_mem measurableSet_ball] with y hy hyB
  change ‖M (G y) - c x‖ ≤ ε
  rw [← hy, ← dist_eq_norm]
  exact (hdist ((mem_ball.mp hyB).trans (hr.2.trans_le (min_le_left _ _)))).le

private theorem liminf_sq_excess_eq_zero_of_eventually_excess_le {n N : ℕ}
    {f : Euclidean n → GradientMatrix N n} {x : Euclidean n}
    (hf : ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ballExcess volume f x r ≤ 2 * ε) :
    Filter.liminf (fun r => ENNReal.ofReal
      (⨍ y in ball x r, ‖f y - ballAverage volume f x r‖ ^ 2 ∂volume))
      (𝓝[>] (0 : ℝ)) = 0 := by
  apply le_antisymm ?_ bot_le
  refine le_of_forall_gt_imp_ge_of_dense fun B hB => ?_
  obtain ⟨b, hb, hbB⟩ := exists_between hB
  have hbfin : b ≠ ⊤ := ne_top_of_lt hbB
  let ε := Real.sqrt b.toReal / 2
  have hε : 0 < ε := div_pos (Real.sqrt_pos.mpr (ENNReal.toReal_pos hb.ne' hbfin)) (by norm_num)
  have hsq : (2 * ε) ^ 2 = b.toReal := by
    rw [show 2 * ε = Real.sqrt b.toReal by dsimp [ε]; ring,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  refine (liminf_le_of_frequently_le' ?_).trans hbB.le
  apply (hf ε hε).frequently.mono
  intro r hr
  have h := pow_le_pow_left₀ (ballExcess_nonneg volume f x r) hr 2
  rw [hsq, ballExcess_sq_eq_average] at h
  rw [← ENNReal.ofReal_toReal hbfin]
  exact ENNReal.ofReal_le_ofReal (by simpa [setAverage_eq, smul_eq_mul] using h)

/-- Continuity of a representative gives zero lower squared-excess limit and
a finite upper limit of the Frobenius mean norm, in every dimension. -/
theorem all_radii_limits_of_mem_regularSet {n N : ℕ}
    {Ω : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : HasLocalW12Gradient Ω u G) {x : Euclidean n} (hx : x ∈ regularSet Ω G) :
    Filter.liminf (fun r => ENNReal.ofReal
      (⨍ y in ball x r, ‖gradientMatrix (G y) -
        ballAverage volume (fun z => gradientMatrix (G z)) x r‖ ^ 2 ∂volume))
      (𝓝[>] (0 : ℝ)) = 0 ∧
    Filter.limsup (fun r => ENNReal.ofReal
      ‖ballAverage volume (fun z => gradientMatrix (G z)) x r‖)
      (𝓝[>] (0 : ℝ)) ≠ ⊤ := by
  obtain ⟨a, ha⟩ := eventually_matrix_mean_sub_and_excess_le_of_regular hG hx
  refine ⟨liminf_sq_excess_eq_zero_of_eventually_excess_le
    (fun ε hε => (ha ε hε).mono fun _ he => he.2), ?_⟩
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ‖ballAverage volume (fun z => gradientMatrix (G z)) x r‖ ≤
        ENNReal.ofReal (1 + ‖a‖) := by
    filter_upwards [ha 1 zero_lt_one] with r hr
    exact ENNReal.ofReal_le_ofReal ((norm_le_norm_sub_add _ a).trans
      (add_le_add_left hr.1 _))
  have h := limsup_le_of_le (by isBoundedDefault) hb
  intro ht
  rw [ht] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- Local matrix excess improvement, with constants selected after fixing a
bound on the mean gradient. -/
theorem IsLocalMinimizer.exists_local_matrix_excess_improvement {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) {x : Euclidean n} (hx : x ∈ Ω) :
    ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      MemLp (fun z => gradientMatrix (G z)) 2 (volume.restrict U) ∧
      ∀ M > 0, ∃ R ε θ κ : ℝ, 0 < R ∧ 0 < ε ∧ 0 < θ ∧ θ < 1 ∧
        0 ≤ κ ∧ κ < 1 ∧ HasBallExcessImprovement volume
          (fun z => gradientMatrix (G z)) U R M ε θ κ := by
  let : NeZero n := ⟨by omega⟩
  have hn₂ : 2 < n := by omega
  obtain ⟨R, hR, hRΩ, D, hu, hG⟩ := hmin.exists_ball_hasW22Gradient hF hΩ hx
  let U := ball x (R / 2)
  have hUR : U ⊆ ball x R := ball_subset_ball (by linarith)
  have hclosure : closure U ⊆ Ω := by
    change closure (ball x (R / 2)) ⊆ Ω
    rw [closure_ball _ (by positivity : 0 < R / 2).ne']
    exact (closedBall_subset_ball (by linarith)).trans hRΩ
  have hGU := hG.1.mono_measure (Measure.restrict_mono hUR le_rfl)
  refine ⟨U, isOpen_ball, mem_ball_self (by positivity), hUR.trans hRΩ,
    hGU.continuousLinearMap_comp (gradientMatrixCLM n N), ?_⟩
  let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
  have hnR : 2 < (n : ℝ) := by exact_mod_cast hn₂
  have hs : 2 < s := (lt_div_iff₀ (sub_pos.mpr hnR)).mpr (by ring_nf; linarith)
  obtain ⟨Cnorm, hCnorm, hgain⟩ := hmin.shifted_sobolev_gradient hn₂ hF hΩ
  obtain ⟨C, hC, havg⟩ := exists_normalized_interior_power_of_eLpNorm hn₂ Cnorm hCnorm
  obtain ⟨Cmat, hCmat, hgmat⟩ :=
    exists_matrixPowerGain_of_operatorPowerGain (n := n) (N := N) (s := s)
      (by linarith) hC
  apply hmin.hasMatrixBallExcess_of_interior_power_bound hn hF hΩ hclosure
      (η := 1 / 2) (by norm_num) (by norm_num) hs hCmat
  intro f y r hr hsub
  have hyR : ball y r ⊆ ball x R := hsub.trans hUR
  have huy : HasW1pGradient 2 (ball y r) u G :=
    ⟨hu.1.mono_measure (Measure.restrict_mono hyR le_rfl),
      hu.2.1.mono_measure (Measure.restrict_mono hyR le_rfl), hu.2.2.mono hyR⟩
  have hGy : HasW1pGradient 2 (ball y r) G D :=
    ⟨hG.1.mono_measure (Measure.restrict_mono hyR le_rfl),
      hG.2.1.mono_measure (Measure.restrict_mono hyR le_rfl), hG.2.2.mono hyR⟩
  let T := ballAverage volume G y r
  let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hD : MemLp (fun z => G z - T) 2 (volume.restrict (ball y r)) :=
    hGy.1.sub (memLp_const T)
  have hscale : 2 * ((1 / 2 : ℝ) * r) = r := by ring
  have hraw := hgain y (r := (1 / 2) * r) (by positivity)
    (by simpa only [hscale] using hyR.trans hRΩ)
    (by simpa only [hscale] using huy) (by simpa only [hscale] using hGy) T
  refine hgmat (G := G) (η := 1 / 2) hr (by norm_num) hGy.1 (havg hr hD ?_)
  simpa only [hscale] using hraw

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
private theorem IsLocalMinimizer.regular_of_small_all_radii_excess {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) {x : Euclidean n} (hx : x ∈ Ω)
    (he : Filter.liminf (fun r => ENNReal.ofReal
      (⨍ y in ball x r, ‖gradientMatrix (G y) -
        ballAverage volume (fun z => gradientMatrix (G z)) x r‖ ^ 2 ∂volume))
      (𝓝[>] (0 : ℝ)) = 0)
    (hm : Filter.limsup (fun r => ENNReal.ofReal
      ‖ballAverage volume (fun z => gradientMatrix (G z)) x r‖)
      (𝓝[>] (0 : ℝ)) ≠ ⊤) :
    x ∈ regularSet Ω G := by
  let f (z : Euclidean n) := gradientMatrix (G z)
  obtain ⟨U, hU, hxU, hUΩ, hf, himprove⟩ :=
    hmin.exists_local_matrix_excess_improvement hn hF hΩ hx
  let l := 𝓝[>] (0 : ℝ)
  let m := Filter.limsup (fun r => ENNReal.ofReal ‖ballAverage volume f x r‖) l
  obtain ⟨b, hb, hbtop⟩ := exists_between (lt_top_iff_ne_top.mpr hm)
  have hbfin : b ≠ ⊤ := hbtop.ne
  have hb_le : ∀ᶠ r in l, ‖ballAverage volume f x r‖ ≤ b.toReal := by
    have h := eventually_lt_of_limsup_lt (show m < b from hb)
    filter_upwards [h] with r hr
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg |>.mp
      (by simpa only [ENNReal.ofReal_toReal hbfin] using hr.le))
  obtain ⟨R, ε, θ, κ, hR, hε, hθ, hθ₁, hκ, hκ₁, himp⟩ :=
    himprove (b.toReal + 1) (by positivity)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hxU
  let K := (2 : ℝ) ^ Module.finrank ℝ (Euclidean n) *
    (1 + 2 * (θ⁻¹ ^ Module.finrank ℝ (Euclidean n) / (1 - κ)))
  let B := 2 * (2 : ℝ) ^ Module.finrank ℝ (Euclidean n)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by positivity) (add_nonneg zero_le_one
      (mul_nonneg (by norm_num) (div_nonneg (by positivity) (sub_pos.mpr hκ₁).le)))
  have hB : 0 ≤ B := by positivity
  let η := min (ε / (B + 1)) (1 / (K + 1))
  have hη : 0 < η := lt_min (div_pos hε (by linarith)) (div_pos zero_lt_one (by linarith))
  have hfreq : ∃ᶠ r in l, ENNReal.ofReal
      (⨍ y in ball x r, ‖f y - ballAverage volume f x r‖ ^ 2 ∂volume) <
        ENNReal.ofReal (η ^ 2) := by
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [he]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨r, hrE, hrM, hrPos, hrMin⟩ :=
    (hfreq.and_eventually (hb_le.and (eventually_radius_lt (lt_min hδ hR)))).exists
  have hrU : ball x r ⊆ U :=
    (ball_subset_ball (hrMin.trans_le (min_le_left _ _)).le).trans hδU
  have hLp := hf.mono_measure (Measure.restrict_mono hrU le_rfl)
  have hlt : ballExcess volume f x r < η := by
    apply (sq_lt_sq₀ (ballExcess_nonneg volume f x r) hη.le).mp
    rw [ballExcess_sq_eq_average]
    simpa [setAverage_eq, smul_eq_mul] using
      (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < η ^ 2)).mp hrE
  have hKη : K * ballExcess volume f x r ≤ 1 := by
    calc
      _ ≤ (K + 1) * ballExcess volume f x r :=
        mul_le_mul_of_nonneg_right (by linarith) (ballExcess_nonneg volume f x r)
      _ ≤ (K + 1) * (1 / (K + 1)) :=
        mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_right _ _)) (by linarith)
      _ = 1 := by field_simp
  have hBη : B * ballExcess volume f x r ≤ ε := by
    calc
      _ ≤ (B + 1) * ballExcess volume f x r :=
        mul_le_mul_of_nonneg_right (by linarith) (ballExcess_nonneg volume f x r)
      _ ≤ (B + 1) * (ε / (B + 1)) :=
        mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_left _ _)) (by linarith)
      _ = ε := by field_simp
  have hreserve : ‖ballAverage volume f x r‖ + K * ballExcess volume f x r ≤
      b.toReal + 1 := add_le_add hrM hKη
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_ae_eq_of_singleScale volume hθ hθ₁ hκ hκ₁
    hrPos (hrMin.trans_le (min_le_right _ _)).le hrU hLp hreserve hBη himp
  let A := gradientMatrixCLM n N
  obtain ⟨B', hB'⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr gradientMatrix_injective)
  let P := B'.toContinuousLinearMap
  refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self (by positivity),
    (ball_subset_ball (by linarith)).trans (hrU.trans hUΩ),
    P ∘ g, P.continuous.comp_continuousOn hg, ?_⟩
  filter_upwards [hge] with z hz
  change P (g z) = G z
  rw [hz]
  exact LinearMap.congr_fun hB' (G z)

set_option synthInstance.maxHeartbeats 100000 in
/-- In the dimensions of Theorem 1.1, the singular set is the union of the
positive lower squared-excess limit and the infinite upper mean-norm limit.
Both limits range over all positive radii tending to zero. -/
theorem IsLocalMinimizer.singularSet_eq_liminf_excess_union_limsup_average
    {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    singularSet Ω G =
      {x ∈ Ω | 0 < Filter.liminf (fun r => ENNReal.ofReal
        (⨍ y in ball x r, ‖gradientMatrix (G y) -
          ballAverage volume (fun z => gradientMatrix (G z)) x r‖ ^ 2 ∂volume))
        (𝓝[>] (0 : ℝ))} ∪
      {x ∈ Ω | Filter.limsup (fun r => ENNReal.ofReal
        ‖ballAverage volume (fun z => gradientMatrix (G z)) x r‖)
        (𝓝[>] (0 : ℝ)) = ⊤} := by
  ext x
  constructor
  · intro hx
    by_contra hb
    simp only [mem_union, mem_ofPred_eq, not_or] at hb
    exact hx.2 (hmin.regular_of_small_all_radii_excess hn hF hΩ hx.1
      (eq_bot_iff.mpr (le_of_not_gt fun h => hb.1 ⟨hx.1, h⟩))
      (fun h => hb.2 ⟨hx.1, h⟩))
  · intro hx
    have hxΩ : x ∈ Ω := hx.elim And.left And.left
    refine ⟨hxΩ, fun hreg => ?_⟩
    obtain ⟨he, hm⟩ := all_radii_limits_of_mem_regularSet hmin.1 hreg
    exact hx.elim (fun h => h.2.ne' he) (fun h => hm h.2)

end FatSingularSets
