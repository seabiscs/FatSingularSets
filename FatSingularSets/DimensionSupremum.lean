module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The supremum of possible singular-set dimensions

The order-theoretic deduction used in Corollary 1.2 of
*Fat singular sets of minima of uniformly convex integrals*.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace FatSingularSets

/-- If every singular set has dimension strictly below `n - 2` and every dimension
`n - 3 + s` with `0 < s < 1` is realized, then the supremum is `n - 2`, and
no singular set attains it. The two premise families are the strict upper
bound and the examples used in the proof of Corollary 1.2. -/
theorem sSup_dimH_eq_and_not_mem_of_realizations {X : Type*} [EMetricSpace X]
    (n : ℕ) (hn : 3 ≤ n) (singularSets : Set (Set X))
    (hstrict : ∀ S ∈ singularSets, dimH S < ((n - 2 : ℕ) : ℝ≥0∞))
    (hrealize : ∀ s : ℝ, 0 < s → s < 1 →
      ∀ α : ℝ, 0 < α → α < (1 - s) / 2 →
        ∃ S ∈ singularSets, dimH S = ((n - 3 : ℕ) : ℝ≥0∞) + ENNReal.ofReal s) :
    sSup (dimH '' singularSets) = ((n - 2 : ℕ) : ℝ≥0∞) ∧
      ((n - 2 : ℕ) : ℝ≥0∞) ∉ dimH '' singularSets := by
  let lower : ℝ≥0∞ := ((n - 3 : ℕ) : ℝ≥0∞)
  let upper : ℝ≥0∞ := ((n - 2 : ℕ) : ℝ≥0∞)
  let D : Set ℝ≥0∞ := dimH '' singularSets
  have hstrict' : ∀ d ∈ D, d < upper := by
    rintro d ⟨S, hS, rfl⟩
    exact hstrict S hS
  have hspan : lower + 1 = upper := by
    dsimp [lower, upper]
    rw [← Nat.cast_one, ← Nat.cast_add]
    congr 1
    omega
  have hinterval : ∀ t ∈ Ioo (0 : ℝ≥0∞) 1, lower + t ∈ D := by
    intro t ht
    have ht_top : t ≠ ∞ := (ht.2.trans ENNReal.one_lt_top).ne
    have hs : 0 < t.toReal := ENNReal.toReal_pos ht.1.ne' ht_top
    have hs' : t.toReal < 1 := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal ht_top ENNReal.one_ne_top).2 ht.2
    let α : ℝ := (1 - t.toReal) / 4
    have hα : 0 < α := by dsimp [α]; linarith
    have hα' : α < (1 - t.toReal) / 2 := by dsimp [α]; linarith
    obtain ⟨S, hS, hdim⟩ := hrealize t.toReal hs hs' α hα hα'
    exact ⟨S, hS, hdim.trans (congrArg (lower + ·) (ENNReal.ofReal_toReal ht_top))⟩
  have hupper : upper ≤ sSup D := by
    have hI : (Ioo (0 : ℝ≥0∞) 1).Nonempty := nonempty_Ioo.mpr zero_lt_one
    rw [← hspan, ← csSup_Ioo (zero_lt_one : (0 : ℝ≥0∞) < 1), ENNReal.add_sSup hI]
    exact iSup₂_le fun t ht => le_sSup (hinterval t ht)
  exact ⟨le_antisymm (sSup_le fun d hd => (hstrict' d hd).le) hupper,
    fun h => (hstrict' upper h).false⟩

/-- At points where a measure has arbitrarily small balls of mass at least a
fixed multiple of the radius to the power `s`, the (s)-dimensional Hausdorff
measure is controlled by the total mass. -/
theorem hausdorff_measure_le_of_arbitrarily_small_ball_mass {X : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) (s : ℝ) (hs : 0 ≤ s) (C : ℝ≥0∞)
    (hmass : ∀ x ∈ A, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ENNReal.ofReal r ^ s ≤ C * μ (ball x r)) :
    μH[s] A ≤ ((8 : ℝ≥0∞) ^ s * C) * μ univ := by
  classical
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  let balls (n : ℕ) : Set (X × ℝ) :=
    {b | b.1 ∈ A ∧ 0 < b.2 ∧ b.2 < ε n ∧ ENNReal.ofReal b.2 ^ s ≤ C * μ (ball b.1 b.2)}
  have hε n : 0 < ε n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  have hex n : ∃ U ⊆ balls n, (U.PairwiseDisjoint fun b => ball b.1 b.2) ∧
      ∀ a ∈ balls n, ∃ b ∈ U, ball a.1 a.2 ⊆ ball b.1 (4 * b.2) :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball (balls n) Prod.fst Prod.snd
      (ε n) (fun _ ha => ha.2.2.1.le) 4 (by norm_num)
  choose U hU hdisj hcover using hex
  have hcount n : Countable (U n) :=
    ((hdisj n).countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun b hb => ⟨b.1, mem_ball_self (hU n hb).2.1⟩)).to_subtype
  let cover (n : ℕ) (b : U n) : Set X := ball b.val.1 (4 * b.val.2)
  have hdiam n (b : U n) : ediam (cover n b) ≤ ENNReal.ofReal (8 * b.val.2) := by
    refine ediam_le_of_forall_dist_le fun y hy z hz => ?_
    have hy' : dist y b.val.1 < 4 * b.val.2 := mem_ball.1 hy
    have hz' : dist z b.val.1 < 4 * b.val.2 := mem_ball.1 hz
    linarith only [dist_triangle_right y z b.val.1, hy', hz']
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ : Tendsto (fun n => ENNReal.ofReal (8 * ε n)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hε_tendsto.const_mul 8)
  apply (Measure.hausdorffMeasure_le_liminf_tsum s A (fun n => ENNReal.ofReal (8 * ε n))
    hδ cover (Eventually.of_forall fun n b => (hdiam n b).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact (hU n b.property).2.2.1.le)))
    (Eventually.of_forall fun n x hx => ?_)).trans
  · refine liminf_le_of_le (h := fun d hd => ?_)
    obtain ⟨n, hn⟩ := hd.exists
    refine hn.trans ?_
    have hsum : ∑' b : U n, μ (ball b.val.1 b.val.2) ≤ μ univ := by
      rw [← measure_iUnion ((hdisj n).subtype _ _) (fun _ => isOpen_ball.measurableSet)]
      exact measure_mono (subset_univ _)
    calc
      ∑' b : U n, ediam (cover n b) ^ s ≤
          ∑' b : U n, (8 : ℝ≥0∞) ^ s * C * μ (ball b.val.1 b.val.2) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        apply (ENNReal.rpow_le_rpow (hdiam n i) hs).trans
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ hs, mul_assoc]
        gcongr
        exact (hU n i.property).2.2.2
      _ ≤ ((8 : ℝ≥0∞) ^ s * C) * μ univ := by
        rw [ENNReal.tsum_mul_left]
        gcongr
  · obtain ⟨r, hr, hsmall, hμ⟩ := hmass x hx (ε n) (hε n)
    obtain ⟨b, hb, hxb⟩ := hcover n (x, r) ⟨hx, hr, hsmall, hμ⟩
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb (mem_ball_self hr)⟩

/-- The measure estimate for positive upper ball density gives a bound for the
Hausdorff dimension when the measure and the density constant are finite. -/
theorem dimH_le_of_arbitrarily_small_ball_mass {X : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (s : ℝ≥0) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hmass : ∀ x ∈ A, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ENNReal.ofReal r ^ (s : ℝ) ≤ C * μ (ball x r)) :
    dimH A ≤ s := by
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top ?_ (hausdorff_measure_le_of_arbitrarily_small_ball_mass
    μ A s s.coe_nonneg C hmass)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg s.coe_nonneg (by norm_num)) hC) (measure_ne_top μ _)

end FatSingularSets
