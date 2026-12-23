module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!
# A lower bound for Hausdorff measure

The mass distribution estimate of Lemma 2.4 in
*Fat singular sets of minima of uniformly convex integrals*.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

/-- A ball mass estimate implies the manuscript's lower bound for Hausdorff measure.
The assertion holds on any metric space with its Borel measurable structure. -/
theorem hausdorff_measure_lower_bound {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {t c : ℝ} (ht : 0 < t)
    (hc : 1 ≤ c) (hball : ∀ (x : X) (r : ℝ), 0 < r →
      μ (ball x r) ≤ ENNReal.ofReal c * ENNReal.ofReal r ^ t) (A : Set X) :
    μ A / ((2 : ℝ≥0∞) ^ t * ENNReal.ofReal c) ≤ μH[t] A := by
  let C := (2 : ℝ≥0∞) ^ t * ENNReal.ofReal c
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hC₀ : C ≠ 0 := by
    exact (ENNReal.mul_pos
      (ENNReal.rpow_pos_of_nonneg (by norm_num : (0 : ℝ≥0∞) < 2) ht.le).ne'
      (ENNReal.ofReal_pos.mpr hc₀).ne').ne'
  have hCtop : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ht.le (by norm_num))
      ENNReal.ofReal_ne_top
  suffices h : C⁻¹ • μ ≤ μH[t] by
    change μ A / C ≤ μH[t] A
    rw [div_eq_mul_inv, mul_comm]
    exact Measure.le_iff'.mp h A
  apply Measure.le_hausdorffMeasure t _ 1 zero_lt_one
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff' hC₀ hCtop]
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [measure_empty]
    exact bot_le
  have hdiam : ediam S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
  have hd : ENNReal.ofReal (diam S) = ediam S := ENNReal.ofReal_toReal hdiam
  have hcont : Continuous fun r : ℝ => C * ENNReal.ofReal r ^ t :=
    (ENNReal.continuous_const_mul hCtop).comp
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)
  rw [← hd]
  apply ge_of_tendsto
    ((hcont.continuousAt (x := diam S)).tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => C * ENNReal.ofReal r ^ t) (𝓝[>] diam S) _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : diam S < r := hr
  have hr₀ : 0 < r := (diam_nonneg (s := S)).trans_lt hr'
  have hsubset : S ⊆ ball x (2 * r) := by
    intro y hy
    exact (dist_le_diam_of_mem' hdiam hy hx).trans_lt
      (hr'.trans (by linarith only [hr₀]))
  calc
    μ S ≤ μ (ball x (2 * r)) := measure_mono hsubset
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * r) ^ t := hball x _ (by positivity)
    _ = C * ENNReal.ofReal r ^ t := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.mul_rpow_of_nonneg _ _ ht.le]
      simp only [ENNReal.ofReal_ofNat, C, mul_assoc, mul_left_comm]

/-- The covering estimate for the three-dimensional case of the finiteness
assertion in (misura). The cylinder diameters are bounded by `D * r ^ k`. -/
theorem hausdorff_measure_le_of_cylinder_cover {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} {r D : ℝ≥0∞} {s : ℝ}
    (hr : r < 1) (hD : D ≠ ⊤) (hs : 0 ≤ s) (hscale : (m : ℝ≥0∞) * r ^ s = 1)
    (C : Set X) (cylinder : (k : ℕ) → (Fin k → Fin m) → Set X)
    (hcover : ∀ k, C ⊆ ⋃ w, cylinder k w)
    (hdiam : ∀ k w, ediam (cylinder k w) ≤ D * r ^ k) :
    μH[s] C ≤ D ^ s := by
  classical
  have hr' : Tendsto (fun k : ℕ => D * r ^ k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((ENNReal.continuous_const_mul hD).continuousAt
      (x := 0)).tendsto.comp (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
  apply (Measure.hausdorffMeasure_le_liminf_sum s C (fun k : ℕ => D * r ^ k) hr'
    cylinder (Eventually.of_forall hdiam) (Eventually.of_forall hcover)).trans
  refine liminf_le_of_le (h := fun a ha => ?_)
  obtain ⟨k, hk⟩ := ha.exists
  refine hk.trans ?_
  calc
    ∑ w : Fin k → Fin m, ediam (cylinder k w) ^ s ≤
        ∑ _w : Fin k → Fin m, (D * r ^ k) ^ s :=
      Finset.sum_le_sum fun w _ => ENNReal.rpow_le_rpow (hdiam k w) hs
    _ = D ^ s := by
      have hpow : (r ^ k) ^ s = (r ^ s) ^ k := by
        rw [← ENNReal.rpow_natCast r k, ← ENNReal.rpow_mul, mul_comm (k : ℝ) s,
          ENNReal.rpow_mul_natCast]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, ENNReal.mul_rpow_of_nonneg _ _ hs, hpow]
      rw [mul_left_comm, ← mul_pow, hscale, one_pow, mul_one]

end FatSingularSets
