module

public import FatSingularSets.CampanatoHolder
public import FatSingularSets.PlanarRegularity

@[expose] public section

/-!
# A Hölder representative of the gradient near regular points
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
private theorem IsLocalMinimizer.exists_holder_gradient_of_mem_regularSet_high
    {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) {x : Euclidean n} (hx : x ∈ regularSet Ω G) :
    ∃ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ H =ᵐ[volume.restrict U] G ∧
      ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
        ∀ y ∈ U, ∀ z ∈ U, dist (H y) (H z) ≤ C * dist y z ^ β := by
  obtain ⟨W, hW, hxW, hWΩ, g, hg, hge⟩ := hx
  obtain ⟨V, hV, hxV, hVΩ, hfV, himprove⟩ :=
    hmin.exists_local_matrix_excess_improvement hn hF hΩ (hWΩ hxW)
  let M := gradientMatrixCLM n N
  let f (z : Euclidean n) := M (G z)
  let c (z : Euclidean n) := M (g z)
  let a := c x
  have hc : ContinuousAt c x :=
    (M.continuous.comp_continuousOn hg).continuousAt (hW.mem_nhds hxW)
  obtain ⟨R, ε, θ, κ, hR, hε, hθ, hθ₁, hκ, hκ₁, himp⟩ :=
    himprove (‖a‖ + 1) (by positivity)
  let A := θ⁻¹ ^ Module.finrank ℝ (Euclidean n) / (1 - κ)
  have hA : 0 ≤ A := div_nonneg
    (pow_nonneg (inv_nonneg.mpr hθ.le) _) (sub_pos.mpr hκ₁).le
  let η := min (ε / 2) (1 / (1 + 2 * A))
  have hη : 0 < η := lt_min (by positivity) (div_pos zero_lt_one (by linarith))
  obtain ⟨d, hd, hdist⟩ := Metric.continuousAt_iff.mp hc η hη
  obtain ⟨b, hb, hbsub⟩ := Metric.isOpen_iff.mp (hV.inter hW) x ⟨hxV, hxW⟩
  let r := min R (min b d) / 2
  have hr : 0 < r := div_pos (lt_min hR (lt_min hb hd)) (by norm_num)
  have hsmall : 2 * r = min R (min b d) := by dsimp [r]; ring
  let T := ball x (2 * r)
  let U := ball x r
  have h2rV : T ⊆ V := ((ball_subset_ball (show 2 * r ≤ b by
    rw [hsmall]; exact (min_le_right _ _).trans (min_le_left _ _))).trans hbsub).trans inter_subset_left
  have h2rW : T ⊆ W := ((ball_subset_ball (show 2 * r ≤ b by
    rw [hsmall]; exact (min_le_right _ _).trans (min_le_left _ _))).trans hbsub).trans inter_subset_right
  have h2rd : 2 * r ≤ d := by rw [hsmall]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hrR : r ≤ R := by linarith only [hsmall, min_le_left R (min b d), hr]
  have hUT (y : Euclidean n) (hy : y ∈ U) : ball y r ⊆ T := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith only [mem_ball.mp hz, mem_ball.mp hy]))
  have hfT : MemLp f 2 (volume.restrict T) :=
    hfV.mono_measure (Measure.restrict_mono h2rV le_rfl)
  have hdecay (y : Euclidean n) (hy : y ∈ U) (k : ℕ) :
      ballExcess volume f y (θ ^ k * r) ≤ ε * κ ^ k := by
    have hsub := hUT y hy
    have hl := hfT.mono_measure (Measure.restrict_mono hsub le_rfl)
    have heq := hge.filter_mono (ae_mono (Measure.restrict_mono (hsub.trans h2rW) le_rfl))
    have havg : ‖ballAverage volume f y r - a‖ ≤ η ∧ ballExcess volume f y r ≤ 2 * η := by
      refine ballAverage_sub_and_excess_le hr hl hη.le ?_
      filter_upwards [heq, ae_restrict_mem measurableSet_ball] with z hz hzB
      change ‖M (G z) - c x‖ ≤ η
      rw [← hz, ← dist_eq_norm]
      exact (hdist ((mem_ball.mp (hsub hzB)).trans_le h2rd)).le
    have hE : ballExcess volume f y r ≤ ε := by
      have h := min_le_left (ε / 2) (1 / (1 + 2 * A))
      linarith only [havg.2, h]
    have h1 : (1 + 2 * A) * η ≤ 1 := by
      have hden : 0 < 1 + 2 * A := by linarith
      have h := (le_div_iff₀ hden).mp (show η ≤ 1 / (1 + 2 * A) from min_le_right _ _)
      simpa only [mul_comm η] using h
    have hmean : ‖ballAverage volume f y r‖ + A * ballExcess volume f y r ≤ ‖a‖ + 1 := by
      have ht := norm_le_norm_sub_add (ballAverage volume f y r) a
      have hE' := mul_le_mul_of_nonneg_left havg.2 hA
      linarith only [ht, havg.1, hE', h1]
    have hi := (ballExcess_decay_of_singleScale volume hθ hθ₁ hκ hκ₁ hr hrR
      (hsub.trans h2rV) hl hmean hE himp k).1
    exact hi.trans (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left hE (pow_nonneg hκ _))
  obtain ⟨j, hj, β, C, hβ, hC, hbound⟩ := exists_holderOn_ae_eq_of_ballExcess_decay volume
    measurableSet_ball measure_ball_ne_top measurableSet_ball hr hθ hθ₁ hκ hκ₁ hε.le hUT hfT hdecay
  obtain ⟨B, hB⟩ := M.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr gradientMatrix_injective)
  let P := B.toContinuousLinearMap
  have hP₀ : 0 ≤ ‖P‖ := norm_nonneg P
  let H := P ∘ j
  have hh : H =ᵐ[volume.restrict U] G := by
    filter_upwards [hj] with z hz
    change P (j z) = G z
    rw [hz]
    exact LinearMap.congr_fun hB (G z)
  refine ⟨U, H, isOpen_ball, mem_ball_self hr,
    ((ball_subset_ball (by linarith)).trans h2rV).trans hVΩ,
    hh, β, ‖P‖ * C, hβ, mul_nonneg hP₀ hC, ?_⟩
  intro y hy z hz
  have hP : dist (P (j y)) (P (j z)) ≤ ‖P‖ * dist (j y) (j z) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact P.le_opNorm _
  exact hP.trans ((mul_le_mul_of_nonneg_left (hbound y hy z hz) hP₀).trans_eq
    (by rw [mul_assoc]))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
private theorem IsLocalMinimizer.exists_holder_gradient_planar
    {N : ℕ} {ν L : ℝ} {F : GradientMatrix N 2 → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean 2)} (hΩ : IsOpen Ω) {u : Euclidean 2 → Euclidean N}
    {G : Euclidean 2 → Euclidean 2 →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {x : Euclidean 2} (hx : x ∈ Ω) :
    ∃ (U : Set (Euclidean 2)) (H : Euclidean 2 → Euclidean 2 →L[ℝ] Euclidean N),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ H =ᵐ[volume.restrict U] G ∧
      ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
        ∀ y ∈ U, ∀ z ∈ U, dist (H y) (H z) ≤ C * dist y z ^ β := by
  obtain ⟨R, hR, hRΩ, p, hp, D, hG⟩ := hmin.exists_planar_higher_gradient hF hΩ hx
  let T := ball x R
  let s := R / 2
  let U := ball x s
  let μ := localGradientEnergyMeasure (U := T) D p
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    have h := hG.2.1.enorm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_two.trans hp))
      ENNReal.ofReal_ne_top
    have hfin := h.eLpNorm_ne_top
    rw [eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable] at hfin
    simpa only [ENNReal.toReal_ofReal (zero_le_two.trans hp.le), enorm_eq_self] using hfin
  have hμtop := measure_ne_top μ univ
  obtain ⟨C, hC, hbound⟩ :=
    exists_ballExcess_le_of_hasW1pGradient (n := 2) (by omega) hp.le hG
  let β := (p - 2) / p
  let θ : ℝ := 1 / 2
  let E := C * s ^ β * (μ univ).toReal ^ (1 / p)
  have hs : 0 < s := by positivity
  have hθ : 0 < θ := by norm_num [θ]
  have hθ₁ : θ < 1 := by norm_num [θ]
  have hβ : 0 < β := div_pos (sub_pos.mpr hp) (zero_lt_two.trans hp)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hUT (y : Euclidean 2) (hy : y ∈ U) : ball y s ⊆ T := by
    intro z hz
    change dist z x < R
    exact (dist_triangle z y x).trans_lt (by
      have hzy := mem_ball.mp hz
      have hyx := mem_ball.mp hy
      dsimp [s] at hzy hyx
      linarith)
  have hdecay (y : Euclidean 2) (hy : y ∈ U) (k : ℕ) :
      ballExcess volume G y (θ ^ k * s) ≤ E * (θ ^ β) ^ k := by
    let t := θ ^ k * s
    have ht : 0 < t := mul_pos (pow_pos hθ _) hs
    have ht_le : t ≤ s :=
      mul_le_of_le_one_left hs.le (pow_le_one₀ hθ.le hθ₁.le)
    have h := hbound y ht ((ball_subset_ball ht_le).trans (hUT y hy))
    have hmeasure : (μ (ball y t)).toReal ≤ (μ univ).toReal :=
      ENNReal.toReal_mono hμtop (measure_mono (subset_univ _))
    have hscale : t ^ β = s ^ β * (θ ^ β) ^ k := by
      dsimp [t]
      rw [Real.mul_rpow (pow_nonneg hθ.le _) hs.le,
        ← Real.rpow_natCast_mul hθ.le, mul_comm (k : ℝ) β, Real.rpow_mul_natCast hθ.le,
        mul_comm]
    have hrew : (t ^ (-((2 : ℝ) - p)) * (μ (ball y t)).toReal) ^ (1 / p) =
        t ^ β * (μ (ball y t)).toReal ^ (1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg,
        ← Real.rpow_mul ht.le]
      congr 2
      dsimp [β]
      ring
    change ballExcess volume G y t ≤ C *
      (t ^ (-((2 : ℝ) - p)) * (μ (ball y t)).toReal) ^ (1 / p) at h
    rw [hrew] at h
    calc
      _ ≤ C * (t ^ β * (μ (ball y t)).toReal ^ (1 / p)) := h
      _ ≤ C * (t ^ β * (μ univ).toReal ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hmeasure (by positivity))
          (Real.rpow_nonneg ht.le _)) hC
      _ = _ := by rw [hscale]; dsimp [E]; ac_rfl
  let : IsFiniteMeasure ((volume : Measure (Euclidean 2)).restrict T) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hG₂ : MemLp G 2 (volume.restrict T) := hG.1.mono_exponent (by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp.le)
  obtain ⟨H, C', hHe, hC', hh⟩ := exists_holderOn_ae_eq_of_ballExcess_power volume
    measurableSet_ball measure_ball_ne_top measurableSet_ball hs hθ hθ₁ hβ hE hUT hG₂ hdecay
  exact ⟨U, H, isOpen_ball, mem_ball_self hs, (ball_subset_ball (by dsimp [s]; linarith)).trans hRΩ,
    hHe, β, C', hβ, hC', hh⟩

/-- In every source dimension of the manuscript, around each regular point a
minimizer's weak gradient has a Hölder representative. -/
theorem IsLocalMinimizer.exists_holder_gradient_of_mem_regularSet {n N : ℕ} (hn : 2 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) {x : Euclidean n} (hx : x ∈ regularSet Ω G) :
    ∃ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ H =ᵐ[volume.restrict U] G ∧
      ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
        ∀ y ∈ U, ∀ z ∈ U, dist (H y) (H z) ≤ C * dist y z ^ β := by
  by_cases hn' : 3 ≤ n
  · exact hmin.exists_holder_gradient_of_mem_regularSet_high hn' hF hΩ hx
  have hn₂ : n = 2 := by omega
  subst n
  obtain ⟨_, _, hxU, hUΩ, _⟩ := hx
  exact hmin.exists_holder_gradient_planar hF hΩ (hUΩ hxU)

end FatSingularSets
