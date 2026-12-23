module

public import FatSingularSets.DimensionSupremum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Density and exceptional Sobolev points

The measure-theoretic step of the strict dimension bound in the introduction.
Oscillation estimates at dyadic scales yield vanishing excess and a convergent
sequence of means outside an exceptional set of controlled Hausdorff dimension.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace FatSingularSets

/-- The dyadic radii used for the estimates of averages at a point. -/
noncomputable def dyadicRadius (k : ℕ) : ℝ := (1 / 2) ^ k

theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k :=
  pow_pos (by norm_num) _

theorem tendsto_dyadicRadius : Tendsto dyadicRadius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The dimension estimate from an oscillation bound by the scaled mass
`r⁻ᵈ μ(B(x,r))`, together with the control of increments of consecutive
averages by the excess. This applies with `d = n - p` when the oscillation
estimate comes from the `Lᵖ` energy measure of a weak derivative. -/
theorem dimH_le_of_dyadic_excess_bound {X Y : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [CompleteSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (d : ℝ≥0) {p : ℝ} (hp : 0 < p)
    (avg : X → ℕ → Y) (excess : X → ℕ → ℝ)
    (hbad : ∀ x ∈ A, ¬ ((∃ a : Y, Tendsto (avg x) atTop (𝓝 a)) ∧
      Tendsto (excess x) atTop (𝓝 0)))
    (hExcess : ∀ x ∈ A, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      0 ≤ excess x k ∧ excess x k ≤ C *
        (dyadicRadius k ^ (-(d : ℝ)) * (μ (ball x (dyadicRadius k))).toReal) ^ (1 / p))
    (hMean : ∀ x ∈ A, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      dist (avg x k) (avg x (k + 1)) ≤ K * excess x k) :
    dimH A ≤ d := by
  apply dimH_le
  intro s hs
  by_contra! hds
  have hds' : (d : ℝ) < s := by exact_mod_cast hds
  let β := (1 / 2 : ℝ) ^ (((s : ℝ) - d) / p)
  have hβ₀ : 0 ≤ β := Real.rpow_nonneg (by norm_num) _
  have hβ₁ : β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (div_pos (sub_pos.mpr hds') hp)
  have hlimβ : Tendsto (fun k : ℕ => β ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁
  have hmass (x : X) (hx : x ∈ A) (δ : ℝ) (hδ : 0 < δ) :
      ∃ r : ℝ, 0 < r ∧ r < δ ∧ ENNReal.ofReal r ^ (s : ℝ) ≤ 1 * μ (ball x r) := by
    by_contra hf
    have hsmall : ∀ᶠ k in atTop,
        (μ (ball x (dyadicRadius k))).toReal ≤ dyadicRadius k ^ (s : ℝ) := by
      filter_upwards [tendsto_dyadicRadius.eventually (gt_mem_nhds hδ)] with k hk
      have hr := dyadicRadius_pos k
      have hμ : μ (ball x (dyadicRadius k)) ≤ ENNReal.ofReal (dyadicRadius k) ^ (s : ℝ) := by
        by_contra! hcontra
        exact hf ⟨_, hr, hk, by simpa using hcontra.le⟩
      have hn : ENNReal.ofReal (dyadicRadius k) ^ (s : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg s.coe_nonneg ENNReal.ofReal_ne_top
      simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr.le] using
        ENNReal.toReal_mono hn hμ
    obtain ⟨C, hC, hE⟩ := hExcess x hx
    have hdecay : ∀ᶠ k in atTop, 0 ≤ excess x k ∧ excess x k ≤ C * β ^ k := by
      filter_upwards [hsmall, hE] with k hk hEk
      refine ⟨hEk.1, hEk.2.trans ?_⟩
      have hr := dyadicRadius_pos k
      calc
        _ ≤ C * (dyadicRadius k ^ (-(d : ℝ)) * dyadicRadius k ^ (s : ℝ)) ^ (1 / p) := by
          gcongr
        _ = C * β ^ k := by
          rw [← Real.rpow_add hr, ← Real.rpow_mul hr.le]
          congr 1
          change ((1 / 2 : ℝ) ^ k) ^ ((-(d : ℝ) + (s : ℝ)) * (1 / p)) = β ^ k
          rw [show (-(d : ℝ) + (s : ℝ)) * (1 / p) = ((s : ℝ) - d) / p by ring,
            ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
            mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have he : Tendsto (excess x) atTop (𝓝 0) :=
      squeeze_zero' (hdecay.mono fun _ hk => hk.1) (hdecay.mono fun _ hk => hk.2)
        (by simpa only [mul_zero] using hlimβ.const_mul C)
    obtain ⟨K, hK, hM⟩ := hMean x hx
    have hsum : Summable (fun k => dist (avg x k) (avg x (k + 1))) := by
      apply ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left (K * C)).of_norm_bounded_eventually_nat
      filter_upwards [hdecay, hM] with k hk hm
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, mul_assoc]
      exact hm.trans (mul_le_mul_of_nonneg_left hk.2 hK)
    exact hbad x hx ⟨cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum), he⟩
  have hfinite := hausdorff_measure_le_of_arbitrarily_small_ball_mass μ A s s.coe_nonneg 1 hmass
  rw [hs] at hfinite
  exact (not_le_of_gt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg s.coe_nonneg (by norm_num)) (by simp))
    (measure_ne_top μ univ)))) hfinite

section Averages

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y]

/-- The change of averages on nested sets is bounded by the (L^2) excess
on the larger set and the ratio of their masses. -/
theorem dist_setAverage_le_sqrt_setAverage_sq {μ : Measure X} {S T : Set X}
    (hST : S ⊆ T) (hS : μ S ≠ 0) (hT : μ T ≠ ⊤)
    {f : X → Y} (hf : MemLp f 2 (μ.restrict T)) :
    dist (⨍ y in T, f y ∂μ) (⨍ y in S, f y ∂μ) ≤
      (μ.real T / μ.real S) * Real.sqrt (⨍ y in T, ‖f y - (⨍ z in T, f z ∂μ)‖ ^ 2 ∂μ) := by
  let m := ⨍ y in T, f y ∂μ
  let g (y : X) := f y - m
  let ν := (μ T)⁻¹ • μ.restrict T
  have hT₀ : μ T ≠ 0 := (zero_lt_iff.mpr hS |>.trans_le (measure_mono hST)).ne'
  have hSt : μ S ≠ ⊤ := ne_top_of_le_ne_top hT (measure_mono hST)
  have hSr : 0 < μ.real S := ENNReal.toReal_pos hS hSt
  have hTr : 0 < μ.real T := ENNReal.toReal_pos hT₀ hT
  have : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr hT
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hT₀ hT]⟩
  have hg : MemLp g 2 (μ.restrict T) := hf.sub (memLp_const m)
  have hgν : MemLp g 2 ν := hg.smul_measure (ENNReal.inv_ne_top.mpr hT₀)
  have hCS : (⨍ y in T, ‖g y‖ ∂μ) ≤ Real.sqrt (⨍ y in T, ‖g y‖ ^ 2 ∂μ) := by
    simp only [setAverage_eq']
    change (∫ y, ‖g y‖ ∂ν) ≤ Real.sqrt (∫ y, ‖g y‖ ^ (2 : ℕ) ∂ν)
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) (f := fun y => ‖g y‖)
      (g := fun _ => (1 : ℝ)) Real.HolderConjugate.two_two
      (by simpa using hgν.norm) (by simpa using (memLp_const (1 : ℝ) : MemLp _ 2 ν))
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.rpow_two, Real.sqrt_eq_rpow]
      using h
  have hfT : IntegrableOn f T μ := hf.integrable (by norm_num)
  have hfS : IntegrableOn f S μ := hfT.mono_set hST
  have hc : IntegrableOn (fun _ : X => m) S μ := integrableOn_const hSt
  have hdiff : (⨍ y in S, f y ∂μ) - m = (μ.real S)⁻¹ • ∫ y in S, g y ∂μ := by
    rw [setAverage_eq]
    change (μ.real S)⁻¹ • (∫ y in S, f y ∂μ) - m =
      (μ.real S)⁻¹ • (∫ y in S, f y - m ∂μ)
    rw [integral_sub hfS hc, setIntegral_const, smul_sub, inv_smul_smul₀ hSr.ne']
  have hmono : (∫ y in S, ‖g y‖ ∂μ) ≤ ∫ y in T, ‖g y‖ ∂μ :=
    setIntegral_mono_set (hg.integrable (by norm_num)).norm
      (.of_forall fun _ => norm_nonneg _) (.of_forall hST)
  rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSr.le)]
  calc
    _ ≤ (μ.real S)⁻¹ * (∫ y in S, ‖g y‖ ∂μ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hSr.le)
    _ ≤ (μ.real S)⁻¹ * (∫ y in T, ‖g y‖ ∂μ) :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hSr.le)
    _ = (μ.real T / μ.real S) * (⨍ y in T, ‖g y‖ ∂μ) := by
      rw [setAverage_eq, smul_eq_mul, div_eq_mul_inv]
      field_simp [hTr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (div_nonneg hTr.le hSr.le)

end Averages

section DyadicBalls

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Average over the ball with the indicated dyadic radius. -/
noncomputable def dyadicBallAverage (ν : Measure X) (f : X → Y) (x : X) (k : ℕ) : Y :=
  ⨍ y in ball x (dyadicRadius k), f y ∂ν

/-- The square root of the mean-square oscillation on a dyadic ball. -/
noncomputable def dyadicBallExcess (ν : Measure X) (f : X → Y) (x : X) (k : ℕ) : ℝ :=
  Real.sqrt (⨍ y in ball x (dyadicRadius k), ‖f y - dyadicBallAverage ν f x k‖ ^ 2 ∂ν)

/-- In Euclidean balls the ratio of the two consecutive volumes is the
fixed constant (2^n), so the change of means is bounded by the excess. -/
theorem dist_dyadicBallAverage_le (ν : Measure X) [Measure.IsAddHaarMeasure ν]
    {f : X → Y} {x : X} {k : ℕ} (hf : MemLp f 2 (ν.restrict (ball x (dyadicRadius k)))) :
    dist (dyadicBallAverage ν f x k) (dyadicBallAverage ν f x (k + 1)) ≤
      (2 : ℝ) ^ Module.finrank ℝ X * dyadicBallExcess ν f x k := by
  have hr : dyadicRadius k = 2 * dyadicRadius (k + 1) := by
    rw [dyadicRadius, dyadicRadius, pow_succ]
    ring
  have hs : dyadicRadius (k + 1) ≤ dyadicRadius k := by
    have hpos := dyadicRadius_pos (k + 1)
    linarith only [hr, hpos]
  have hpos := measure_ball_pos (μ := ν) x (dyadicRadius_pos (k + 1))
  have hT : ν (ball x (dyadicRadius k)) ≠ ⊤ := measure_ball_ne_top
  have hSr : 0 < ν.real (ball x (dyadicRadius (k + 1))) :=
    ENNReal.toReal_pos hpos.ne' measure_ball_ne_top
  have hratio : ν.real (ball x (dyadicRadius k)) / ν.real (ball x (dyadicRadius (k + 1))) =
      (2 : ℝ) ^ Module.finrank ℝ X := by
    apply (div_eq_iff hSr.ne').mpr
    have hball := Measure.addHaar_ball_mul_of_pos ν x (show (0 : ℝ) < 2 by norm_num)
      (dyadicRadius (k + 1))
    rw [← hr, ← Measure.addHaar_ball_center ν x (dyadicRadius (k + 1))] at hball
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Module.finrank ℝ X))] using
      congrArg ENNReal.toReal hball
  have h := dist_setAverage_le_sqrt_setAverage_sq (ball_subset_ball hs) hpos.ne' hT hf
  simpa only [dyadicBallAverage, dyadicBallExcess, hratio] using h

/-- Hausdorff dimension bound for points where the dyadic averages fail to
converge or the mean-square oscillations fail to vanish. The quantitative
oscillation estimate is the input supplied by the Sobolev–Poincaré inequality
when `μ` is the measure of the `p`th power of the weak derivative. -/
theorem dimH_le_of_dyadicBallExcess_bound
    (ν : Measure X) [Measure.IsAddHaarMeasure ν]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (d : ℝ≥0) {p : ℝ} (hp : 0 < p)
    (f : X → Y)
    (hbad : ∀ x ∈ A, ¬ ((∃ a : Y, Tendsto (dyadicBallAverage ν f x) atTop (𝓝 a)) ∧
      Tendsto (dyadicBallExcess ν f x) atTop (𝓝 0)))
    (hLp : ∀ x ∈ A, ∀ᶠ k in atTop, MemLp f 2 (ν.restrict (ball x (dyadicRadius k))))
    (hExcess : ∀ x ∈ A, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, dyadicBallExcess ν f x k ≤ C *
      (dyadicRadius k ^ (-(d : ℝ)) * (μ (ball x (dyadicRadius k))).toReal) ^ (1 / p)) :
    dimH A ≤ d := by
  apply dimH_le_of_dyadic_excess_bound μ A d hp
    (dyadicBallAverage ν f) (dyadicBallExcess ν f) hbad
  · intro x hx
    obtain ⟨C, hC, h⟩ := hExcess x hx
    exact ⟨C, hC, h.mono fun _ hk => ⟨Real.sqrt_nonneg _, hk⟩⟩
  · intro x hx
    exact ⟨_, by positivity, (hLp x hx).mono fun _ hk => dist_dyadicBallAverage_le ν hk⟩

end DyadicBalls

end FatSingularSets
