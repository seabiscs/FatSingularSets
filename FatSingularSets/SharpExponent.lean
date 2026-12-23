module

public import FatSingularSets.DimensionSupremum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# The strict exponent in the second-derivative obstruction

The conclusion of Proposition 8.3 from the lower ball mass estimate (lowerD2)
and the positive Hausdorff measure of the compact null set. The localization
of the Vitali estimate supplies the endpoint contradiction.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

/-- A finite measure that vanishes on a closed set cannot give uniform positive
upper (t)-density to every point of the set if its (t)-dimensional Hausdorff
measure is positive. -/
theorem hausdorff_measure_eq_zero_of_ball_mass_on_closed_null_set {X : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : IsClosed A) (hnull : μ A = 0)
    {t : ℝ} (ht : 0 ≤ t) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmass : ∀ x ∈ A, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ENNReal.ofReal r ^ t ≤ C * μ (ball x r)) :
    μH[t] A = 0 := by
  let K := ((8 : ℝ≥0∞) ^ t * C)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ht (by norm_num)) hC
  have hlim : Tendsto (fun ρ => μ (thickening ρ A)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hnull] using
      (tendsto_measure_thickening_of_isClosed (μ := μ) ⟨1, zero_lt_one, measure_ne_top _ _⟩ hA)
  have hlim' : Tendsto (fun ρ => K * μ (thickening ρ A)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (ENNReal.continuous_const_mul hK).continuousAt.tendsto.comp hlim
  refine le_antisymm (ge_of_tendsto hlim' ?_) bot_le
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : 0 < ρ := hρ
  let U := thickening ρ A
  have hmass' (x : X) (hx : x ∈ A) (δ : ℝ) (hδ : 0 < δ) :
      ∃ r : ℝ, 0 < r ∧ r < δ ∧ ENNReal.ofReal r ^ t ≤ C * μ.restrict U (ball x r) := by
    obtain ⟨r, hr, hsmall, h⟩ := hmass x hx (min δ ρ) (lt_min hδ hρ')
    obtain ⟨hrδ, hrρ⟩ := lt_min_iff.mp hsmall
    have hsub : ball x r ⊆ U :=
      (ball_subset_ball hrρ.le).trans (ball_subset_thickening hx ρ)
    refine ⟨r, hr, hrδ, ?_⟩
    simpa only [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub] using h
  simpa only [Measure.restrict_apply_univ, K, U] using
    hausdorff_measure_le_of_arbitrarily_small_ball_mass (μ.restrict U) A t ht C hmass'

/-- The strict exponent inequality follows from the lower mass estimate at
radii (Lr). Here `L` is the dilation (2M) in (lowerD2). -/
theorem strict_exponent_of_scaled_ball_mass {X : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : IsClosed A) (hnull : μ A = 0)
    {t a R L C : ℝ} (ht : 0 ≤ t) (hpos : 0 < μH[t] A)
    (hR : 0 < R) (hL : 0 < L) (hC : 0 < C)
    (hmass : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r ≤ R →
      ENNReal.ofReal (r ^ a / C) ≤ μ (ball x (L * r))) :
    t < a := by
  by_contra h
  have hat : a ≤ t := le_of_not_gt h
  let K := ENNReal.ofReal (L ^ a * C)
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  suffices hh : μH[t] A = 0 by exact hpos.ne' hh
  apply hausdorff_measure_eq_zero_of_ball_mass_on_closed_null_set μ hA hnull ht hK
  intro x hx δ hδ
  let r := min R (min (δ / L) (1 / L)) / 2
  have hmin : 0 < min R (min (δ / L) (1 / L)) :=
    lt_min hR (lt_min (div_pos hδ hL) (div_pos zero_lt_one hL))
  have hr : 0 < r := half_pos hmin
  have hrsmall : r < min R (min (δ / L) (1 / L)) := half_lt_self hmin
  have hrR : r ≤ R := ((lt_min_iff.mp hrsmall).1).le
  have hrd : r < δ / L := (lt_min_iff.mp (lt_min_iff.mp hrsmall).2).1
  have hr1 : r < 1 / L := (lt_min_iff.mp (lt_min_iff.mp hrsmall).2).2
  have hLr : 0 < L * r := mul_pos hL hr
  have hLrd : L * r < δ := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hrd
  have hLr1 : L * r ≤ 1 := by rw [mul_comm]; exact ((lt_div_iff₀ hL).mp hr1).le
  have hLrOne : ENNReal.ofReal (L * r) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hLr1
  refine ⟨L * r, hLr, hLrd, ?_⟩
  calc
    ENNReal.ofReal (L * r) ^ t ≤ ENNReal.ofReal (L * r) ^ a :=
      ENNReal.rpow_le_rpow_of_exponent_ge hLrOne hat
    _ = K * ENNReal.ofReal (r ^ a / C) := by
      dsimp only [K]
      rw [ENNReal.ofReal_rpow_of_pos hLr,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hL.le _) hC.le),
        Real.mul_rpow hL.le hr.le,
        show L ^ a * C * (r ^ a / C) = L ^ a * r ^ a by field_simp]
    _ ≤ K * μ (ball x (L * r)) := mul_le_mul' le_rfl (hmass x hx r hr hrR)

/-- The exponent asserted in Proposition 8.3, conditional on its lower mass
estimate and the positive Hausdorff measure of the compact null set. -/
theorem sharp_exponent_of_lower_secondDerivative_mass {X : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : IsCompact A) (hnull : μ A = 0)
    {n : ℕ} (hn : 3 ≤ n) {s q α R L C : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hpos : 0 < μH[(n - 3 : ℕ) + s] A) (hR : 0 < R) (hL : 0 < L) (hC : 0 < C)
    (hmass : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r ≤ R →
      ENNReal.ofReal (r ^ ((n : ℝ) - q * (1 + α)) / C) ≤ μ (ball x (L * r))) :
    q < (3 - s) / (1 + α) := by
  have hh := strict_exponent_of_scaled_ball_mass μ hA.isClosed hnull
    (show (0 : ℝ) ≤ (n - 3 : ℕ) + s from by positivity) hpos hR hL hC hmass
  rw [lt_div_iff₀ (by positivity : 0 < 1 + α)]
  rw [Nat.cast_sub hn, Nat.cast_ofNat] at hh
  linarith only [hh]


/-- The integral form of the final step of Proposition 8.3, including its
quadratic-exponent consequence. Apply with the nonnegative (q)-th power of
the norm of the second weak derivative as the density. -/
theorem sharp_exponent_of_lower_secondDerivative_integral {X : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) {A : Set X} (hA : IsCompact A) (hnull : ν A = 0)
    {f : X → ℝ} (hf : Integrable f ν) (hf₀ : 0 ≤ᵐ[ν] f)
    {n : ℕ} (hn : 3 ≤ n) {s q α R L C : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hpos : 0 < μH[(n - 3 : ℕ) + s] A) (hR : 0 < R) (hL : 0 < L) (hC : 0 < C)
    (hmass : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r ≤ R →
      r ^ ((n : ℝ) - q * (1 + α)) / C ≤ ∫ y in ball x (L * r), f y ∂ν) :
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  let μ := ν.withDensity (fun x => ENNReal.ofReal (f x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_ofReal hf₀).mp hf.hasFiniteIntegral).ne
  have hμnull : μ A = 0 := (withDensity_absolutelyContinuous ν _) hnull
  have hμmass (x : X) (hx : x ∈ A) (r : ℝ) (hr : 0 < r) (hr' : r ≤ R) :
      ENNReal.ofReal (r ^ ((n : ℝ) - q * (1 + α)) / C) ≤ μ (ball x (L * r)) := by
    have hf' : 0 ≤ᵐ[ν.restrict (ball x (L * r))] f :=
      hf₀.filter_mono (ae_mono Measure.restrict_le_self)
    dsimp only [μ]
    rw [withDensity_apply _ measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal hf.restrict hf']
    exact ENNReal.ofReal_le_ofReal (hmass x hx r hr hr')
  have h := sharp_exponent_of_lower_secondDerivative_mass μ hA hμnull hn hs hα hpos hR hL hC hμmass
  refine ⟨h, fun hq => ?_⟩
  rw [hq, lt_div_iff₀ (by positivity : 0 < 1 + α)] at h
  linarith only [h]

end FatSingularSets
