module

public import FatSingularSets.GehringCovering
public import FatSingularSets.CampanatoRepresentative
public import FatSingularSets.Variational

@[expose] public section

/-!
# Level-set bound for a reverse Hölder inequality on Euclidean balls
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

private theorem lintegral_ofReal_lt_top_of_integrableOn {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {S : Set X} (hf : IntegrableOn f S μ) :
    (∫⁻ x in S, ENNReal.ofReal (f x) ∂μ) < ∞ :=
  (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self (f x))).trans_lt
    (by
      have hh := hf.hasFiniteIntegral
      change (∫⁻ x in S, ‖f x‖ₑ ∂μ) < ∞ at hh
      simpa only [← ofReal_norm, Real.norm_eq_abs] using hh)

private theorem integral_ofReal_toReal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {S : Set X} (hf : IntegrableOn f S μ)
    (hnon : ∀ x, 0 ≤ f x) :
    (∫⁻ x in S, ENNReal.ofReal (f x) ∂μ).toReal = ∫ x in S, f x ∂μ :=
  (integral_eq_lintegral_of_nonneg_ae (.of_forall hnon) hf.1).symm

private theorem volume_real_ball_pos {n : ℕ} (x : Euclidean n) {t : ℝ} (ht : 0 < t) :
    0 < (volume : Measure (Euclidean n)).real (ball x t) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ ht).ne' measure_ball_ne_top

private theorem integral_ball_le_of_average_le {n : ℕ} {f : Euclidean n → ℝ}
    {x : Euclidean n} {t a : ℝ} (ht : 0 < t) (h : ballAverage volume f x t ≤ a) :
    (∫ y in ball x t, f y) ≤ a * (volume : Measure (Euclidean n)).real (ball x t) := by
  rw [ballAverage, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ (volume_real_ball_pos x ht)).mp h

private theorem truncated_integral_controls_volume {n : ℕ} {g : Euclidean n → ℝ}
    (hg : Measurable g) {x : Euclidean n} {t β : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (hint : IntegrableOn g (ball x t))
    (havg : 2 * β ≤ ballAverage volume g x t) :
    (volume : Measure (Euclidean n)).real (ball x t) ≤
      β⁻¹ * ∫ z in ball x t, ({z | β < g z} : Set _).indicator g z := by
  let S := ball x t
  let T := {z | β < g z}
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hg
  have hS : MeasurableSet S := isOpen_ball.measurableSet
  have hcut : (∫ z in S, T.indicator g z) = ∫ z in S ∩ T, g z := by
    rw [integral_indicator hTm, Measure.restrict_restrict hTm, inter_comm]
  have : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (S \ T)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hsplit := integral_inter_add_sdiff (μ := volume) hTm hint
  have hle : (∫ z in S \ T, g z) ≤ β * (volume : Measure (Euclidean n)).real S := by
    calc
      _ ≤ ∫ _ in S \ T, β := by
        apply setIntegral_mono_on (hint.mono_set (sdiff_subset (s := S) (t := T)))
          (integrable_const (μ := volume.restrict (S \ T)) β) (hS.diff hTm)
        exact fun z hz => le_of_not_gt hz.2
      _ = β * (volume : Measure (Euclidean n)).real (S \ T) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (measureReal_mono sdiff_subset measure_ball_ne_top) hβ.le
  rw [ballAverage, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at havg
  have havg' := (le_div_iff₀ (volume_real_ball_pos x ht)).mp havg
  change _ ≤ β⁻¹ * ∫ z in S, T.indicator g z
  rw [hcut, ← div_eq_inv_mul]
  apply (le_div_iff₀ hβ).mpr
  linarith

private theorem lintegral_eq_ofReal_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {S : Set X} (hf : IntegrableOn f S μ)
    (hnon : ∀ x, 0 ≤ f x) :
    (∫⁻ x in S, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∫ x in S, f x ∂μ) := by
  rw [← integral_ofReal_toReal hf hnon,
    ENNReal.ofReal_toReal (lintegral_ofReal_lt_top_of_integrableOn hf).ne]

set_option maxHeartbeats 1500000 in
/-- Gehring's level-set inequality for concentric balls with an interior gap. -/
theorem volume_reverseHolder_tail {n : ℕ} {g : Euclidean n → ℝ}
    (hg : Measurable g) (hgn : ∀ z, 0 ≤ g z)
    {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    {c : Euclidean n} {R : ℝ} (hg1 : IntegrableOn g (ball c R))
    (hgp : IntegrableOn (fun z => g z ^ p) (ball c R))
    (hrh : ∀ y : Euclidean n, ∀ {r : ℝ}, 0 < r → ball y (2 * r) ⊆ ball c R →
      (ballAverage volume (fun z => g z ^ p) y r) ^ (1 / p) ≤ K * ballAverage volume g y (2 * r))
    {a b level : ℝ} (_ha : 0 < a) (hab : a < b) (hbR : b ≤ R) (hlevel : 0 < level)
    (hthreshold : (∫ z in ball c R, g z ^ p) ≤
      level ^ p * (volume : Measure (Euclidean n)).real (ball 0 ((b - a) / 10))) :
    (∫ z in ball c a ∩ {z | level < g z}, g z ^ p) ≤
      ((5 : ℝ) ^ n * (2 * K)) * level ^ (p - 1) *
        ∫ z in ball c b ∩ {z | level / (2 * K) < g z}, g z := by
  let μ : Measure (Euclidean n) := volume
  let ρ := (b - a) / 10
  let β := level / (2 * K)
  let f := fun z => g z ^ p
  let V := ball c b
  let T := {z | β < g z}
  let gs := T.indicator g
  let U₀ := ball c a ∩ {z | level < g z}
  let P (x : Euclidean n) (t : ℝ) := level ^ p < ballAverage μ f x t
  let U := U₀ ∩ {x | ∃ t, 0 < t ∧ t < ρ ∧ P x t}
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hfnon (z : Euclidean n) : 0 ≤ f z := Real.rpow_nonneg (hgn _) _
  have hgsnon (z : Euclidean n) : 0 ≤ gs z := Set.indicator_nonneg (fun _ _ => hgn _) _
  have hT : MeasurableSet T := measurableSet_lt measurable_const hg
  have hgs : IntegrableOn gs V μ :=
    (hg1.mono_set (ball_subset_ball hbR)).indicator hT
  have hball (x : Euclidean n) (hx : x ∈ ball c a) {t : ℝ} (ht : t ≤ 10 * ρ) :
      ball x t ⊆ V :=
    ball_subset_ball' (by linarith [mem_ball.mp hx, show 10 * ρ = b - a by dsimp [ρ]; ring])
  have hVR : V ⊆ ball c R := ball_subset_ball hbR
  have hstop (x : Euclidean n) (hx : x ∈ ball c a) (t : ℝ) (ht : ρ ≤ t) (ht' : t ≤ 10 * ρ) :
      ¬P x t := by
    have ht0 : 0 < t := hρ.trans_le ht
    have hfball : ball x t ⊆ ball c R := (hball x hx ht').trans hVR
    have hsmall : (∫ z in ball x t, f z ∂μ) ≤ ∫ z in ball c R, f z ∂μ :=
      setIntegral_mono_set hgp (.of_forall hfnon) hfball.eventuallyLE
    have hvol : μ.real (ball 0 ρ) ≤ μ.real (ball x t) := by
      have heq : μ.real (ball 0 ρ) = μ.real (ball x ρ) :=
        congrArg ENNReal.toReal (Measure.addHaar_ball_center μ x ρ).symm
      rw [heq]
      exact measureReal_mono (ball_subset_ball ht) measure_ball_ne_top
    dsimp [P, ballAverage]
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
    apply not_lt_of_ge
    apply (div_le_iff₀ (volume_real_ball_pos x ht0)).mpr
    exact hsmall.trans (hthreshold.trans (mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hlevel.le _)))
  have hUae : U =ᵐ[μ] U₀ := by
    let F := (ball c R).indicator f
    have hF : Integrable F μ := (integrable_indicator_iff isOpen_ball.measurableSet).mpr hgp
    have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average μ hF.locallyIntegrable (1 : ℝ)
    filter_upwards [hdiff] with x hx
    apply propext
    constructor
    · exact fun hz => hz.1
    · intro hx₀
      have hxR := (ball_subset_ball (hab.le.trans hbR)) hx₀.1
      have hFval : F x = f x := indicator_of_mem hxR _
      have hcenters : ∀ᶠ t : ℝ in 𝓝[>] 0, x ∈ closedBall x (1 * t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact mem_closedBall_self (by simpa only [one_mul] using (show 0 < t from ht).le)
      have htend := hx (fun _ : ℝ => x) (fun t => t) tendsto_id hcenters
      rw [hFval] at htend
      have hlevel : level ^ p < f x := Real.rpow_lt_rpow hlevel.le hx₀.2 hp0
      have hevent := htend.eventually (lt_mem_nhds hlevel)
      have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < ρ ∧ P x t := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hρ), hevent]
          with t ht htρ hgt
        refine ⟨ht, htρ, ?_⟩
        have h_eq : ballAverage μ F x t = ballAverage μ f x t := by
          apply average_congr
          apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
          exact .of_forall fun z hz => indicator_of_mem
            (hVR (hball x hx₀.1 (by linarith) hz)) _
        change level ^ p < ballAverage μ f x t
        rw [← h_eq, ballAverage_eq_closedBallAverage μ F x ht]
        exact hgt
      exact ⟨hx₀, hh.exists⟩
  let A := ENNReal.ofReal (level ^ p)
  let B := ENNReal.ofReal β⁻¹
  have htbound : (∫⁻ x in U, ENNReal.ofReal (f x) ∂μ) ≤
      (A * (5 : ℝ≥0∞) ^ n * B) * ∫⁻ x in V, ENNReal.ofReal (gs x) ∂μ := by
    apply lintegral_le_of_reverseHolderStoppingBalls P
    · exact fun x hx => hx.2
    · exact fun x hx => hstop x hx.1.1
    · exact fun x hx => hball x hx.1.1 (by linarith)
    · intro x hx t ht htρ hP
      have hs := hball x hx.1.1 (t := 2 * t) (by linarith)
      have hh := hrh x ht (hs.trans hVR)
      have hraised := Real.rpow_lt_rpow (Real.rpow_nonneg hlevel.le p) hP (by positivity : 0 < 1 / p)
      rw [← Real.rpow_mul hlevel.le, mul_one_div, div_self hp0.ne', Real.rpow_one] at hraised
      have hβav : 2 * β ≤ ballAverage μ g x (2 * t) := by
        change 2 * (level / (2 * K)) ≤ _
        have hdiv := (div_le_iff₀ hK0).mpr (show level ≤ ballAverage μ g x (2 * t) * K by
          rw [mul_comm]; exact hraised.le.trans hh)
        calc
          _ = level / K := by ring
          _ ≤ _ := hdiv
      have hvc := truncated_integral_controls_volume hg hβ (by positivity) (hg1.mono_set
        (hs.trans hVR)) hβav
      rw [lintegral_eq_ofReal_integral (hgs.mono_set hs) hgsnon, ← ENNReal.ofReal_mul (inv_nonneg.mpr hβ.le)]
      exact (ENNReal.ofReal_toReal measure_ball_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal hvc)
    · intro x hx t ht htρ hP
      have hh := integral_ball_le_of_average_le ht (le_of_not_gt hP)
      rw [lintegral_eq_ofReal_integral (hgp.mono_set ((hball x hx.1.1 htρ).trans hVR)) hfnon]
      exact (ENNReal.ofReal_le_ofReal hh).trans (by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hlevel.le _), measureReal_def,
          ENNReal.ofReal_toReal measure_ball_ne_top])
    · intro x hx t ht
      rw [Measure.addHaar_ball_center μ x t]
      simpa only [finrank_euclideanSpace, Fintype.card_fin,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat] using
        (Measure.addHaar_ball_mul_of_pos μ x (by norm_num : (0 : ℝ) < 5) t).le
  rw [Measure.restrict_congr_set hUae,
    lintegral_eq_ofReal_integral (hgp.mono_set (inter_subset_left.trans (ball_subset_ball
      (hab.le.trans hbR)))) hfnon,
    lintegral_eq_ofReal_integral hgs hgsnon] at htbound
  have hreal := ENNReal.toReal_mono (by finiteness) htbound
  have hscalar : level ^ p * (5 : ℝ) ^ n * β⁻¹ =
      ((5 : ℝ) ^ n * (2 * K)) * level ^ (p - 1) := by
    calc
      _ = ((5 : ℝ) ^ n * (2 * K)) * (level ^ p / level) := by
        rw [show β⁻¹ = (2 * K) / level by dsimp [β]; rw [inv_div]]
        ring
      _ = _ := by rw [Real.rpow_sub_one hlevel.ne']
  dsimp only [A, B] at hreal
  rw [ENNReal.toReal_ofReal (integral_nonneg hfnon), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hlevel.le _),
    ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hβ.le), hscalar,
    ENNReal.toReal_ofReal (integral_nonneg hgsnon)] at hreal
  have hcut : (∫ x in V, gs x ∂μ) = ∫ x in V ∩ T, g x ∂μ := by
    rw [integral_indicator hT, Measure.restrict_restrict hT, inter_comm]
  rw [hcut] at hreal
  exact hreal

end FatSingularSets
