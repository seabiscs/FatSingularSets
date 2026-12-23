module

public import FatSingularSets.HausdorffMeasure
public import FatSingularSets.IterationScales
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# Cantor coding and the three-dimensional Hausdorff upper bound

The series in (cantor2), the cylinder radius in (pieces), and the
three-dimensional covering argument in the proof of (misura).
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {m : ℕ} {r : ℝ} {center : Fin m → V}

/-- The series coding a point by its sequence of branch indices. -/
noncomputable def cantorCode (r : ℝ) (center : Fin m → V) (ω : ℕ → Fin m) : V :=
  ∑' j, r ^ j • center (ω j)

/-- The points coded by sequences extending the word `w`. -/
def cantorCylinder (r : ℝ) (center : Fin m → V) {k : ℕ} (w : Fin k → Fin m) : Set V :=
  {x | ∃ ω : ℕ → Fin m, (∀ j : Fin k, ω j = w j) ∧ cantorCode r center ω = x}

omit [CompleteSpace V] in
private theorem norm_code_term_le (hr : 0 ≤ r) {B : ℝ} (hB : ∀ i, ‖center i‖ ≤ B)
    (ω : ℕ → Fin m) (j : ℕ) :
    ‖r ^ j • center (ω j)‖ ≤ r ^ j * B := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr j)]
  exact mul_le_mul_of_nonneg_left (hB (ω j)) (pow_nonneg hr j)

private theorem summable_code (hr : 0 ≤ r) (hr₁ : r < 1)
    {B : ℝ} (hB : ∀ i, ‖center i‖ ≤ B) (ω : ℕ → Fin m) :
    Summable (fun j => r ^ j • center (ω j)) :=
  ((summable_geometric_of_lt_one hr hr₁).mul_right B).of_norm_bounded
    (norm_code_term_le hr hB ω)

/-- The coding map is continuous for the product topology on sequences of indices. -/
theorem continuous_cantor_code (hr : 0 ≤ r) (hr₁ : r < 1)
    {B : ℝ} (hB : ∀ i, ‖center i‖ ≤ B) : Continuous (cantorCode r center) := by
  apply continuous_tsum (u := fun j => r ^ j * B)
  · intro j
    exact continuous_const.smul (continuous_of_discreteTopology.comp (continuous_apply j))
  · exact (summable_geometric_of_lt_one hr hr₁).mul_right B
  · intro j ω
    exact norm_code_term_le hr hB ω j

/-- The range of the coding map is compact. -/
theorem isCompact_range_cantor_code (hr : 0 ≤ r) (hr₁ : r < 1)
    {B : ℝ} (hB : ∀ i, ‖center i‖ ≤ B) : IsCompact (range (cantorCode r center)) :=
  isCompact_range (continuous_cantor_code hr hr₁ hB)

omit [CompleteSpace V] in
private theorem norm_cantor_code_le (hr : 0 ≤ r) (hr₁ : r < 1)
    {B : ℝ} (hB : ∀ i, ‖center i‖ ≤ B) (ω : ℕ → Fin m) :
    ‖cantorCode r center ω‖ ≤ B / (1 - r) := by
  apply le_trans
    (tsum_of_norm_bounded ((summable_geometric_of_lt_one hr hr₁).hasSum.mul_right B)
      (norm_code_term_le hr hB ω))
  rw [tsum_geometric_of_lt_one hr hr₁, div_eq_mul_inv, mul_comm]

/-- Splitting the series at the word length extracts one scaled copy of the tail. -/
theorem cantor_code_eq_prefix_add_tail (hr : 0 ≤ r) (hr₁ : r < 1)
    {B : ℝ} (hB : ∀ i, ‖center i‖ ≤ B) (ω : ℕ → Fin m) (k : ℕ) :
    cantorCode r center ω =
      (∑ j : Fin k, r ^ (j : ℕ) • center (ω j)) +
        r ^ k • cantorCode r center (fun j => ω (j + k)) := by
  rw [cantorCode, ← (summable_code hr hr₁ hB ω).sum_add_tsum_nat_add k,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => r ^ j • center (ω j))]
  congr 1
  calc
    (∑' j : ℕ, r ^ (j + k) • center (ω (j + k))) =
        ∑' j : ℕ, r ^ k • (r ^ j • center (ω (j + k))) := by
      apply tsum_congr
      intro j
      rw [smul_smul, ← pow_add, add_comm k j]
    _ = r ^ k • cantorCode r center (fun j => ω (j + k)) :=
      (summable_code hr hr₁ hB (fun j => ω (j + k))).tsum_const_smul _

/-- The cylinder lies within the geometric tail radius of the partial sum of its word. -/
theorem dist_cantor_cylinder_le (hr : 0 ≤ r) (hr₁ : r < 1)
    {B : ℝ} (hB : ∀ i, ‖center i‖ ≤ B) {k : ℕ} {w : Fin k → Fin m}
    {x : V} (hx : x ∈ cantorCylinder r center w) :
    dist x (∑ j : Fin k, r ^ (j : ℕ) • center (w j)) ≤ r ^ k * (B / (1 - r)) := by
  obtain ⟨ω, hω, rfl⟩ := hx
  rw [cantor_code_eq_prefix_add_tail hr hr₁ hB ω k]
  simp only [hω, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hr k)]
  exact mul_le_mul_of_nonneg_left (norm_cantor_code_le hr hr₁ hB _) (pow_nonneg hr k)

/-- The upper bound from (misura) in dimension three for the series-defined Cantor set. -/
theorem hausdorff_measure_range_cantor_code_le [MeasurableSpace V] [BorelSpace V]
    (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 4) (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2)
    {s : ℝ} (hs : 0 ≤ s)
    (hscale : (m : ℝ≥0∞) * ENNReal.ofReal r ^ s = 1) :
    μH[s] (range (cantorCode r center)) ≤ ENNReal.ofReal (4 / 3) ^ s := by
  have hrlt : r < 1 := by linarith only [hr₁]
  have hrad : (1 / 2 : ℝ) / (1 - r) ≤ 2 / 3 := by
    refine (div_le_iff₀ (by linarith only [hrlt])).mpr ?_
    linarith only [hr₁]
  apply hausdorff_measure_le_of_cylinder_cover
    (r := ENNReal.ofReal r) (D := ENNReal.ofReal (4 / 3))
    (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hrlt)
    ENNReal.ofReal_ne_top hs hscale _ (fun _ w => cantorCylinder r center w)
  · intro k x hx
    obtain ⟨ω, rfl⟩ := hx
    exact mem_iUnion.mpr ⟨fun j => ω j, ω, fun _ => rfl, rfl⟩
  · intro k w
    have hdiam : ediam (cantorCylinder r center w) ≤ ENNReal.ofReal ((4 / 3) * r ^ k) := by
      apply ediam_le_of_forall_dist_le
      intro x hx y hy
      have hx' := dist_cantor_cylinder_le hr hrlt hcenter hx
      have hy' := dist_cantor_cylinder_le hr hrlt hcenter hy
      have h := dist_triangle x (∑ j : Fin k, r ^ (j : ℕ) • center (w j)) y
      rw [dist_comm (∑ j : Fin k, r ^ (j : ℕ) • center (w j)) y] at h
      linarith only [h, hx', hy', mul_le_mul_of_nonneg_left hrad (pow_nonneg hr k)]
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
      ENNReal.ofReal_pow hr] using hdiam

/-- At the manuscript's length scale, the separation condition from (choicem)
implies the finite Hausdorff measure estimate for the coded set. -/
theorem hausdorff_measure_iteration_cantor_le [MeasurableSpace V] [BorelSpace V]
    {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2) :
    μH[s] (range (cantorCode (lengthScale s m) center)) ≤ ENNReal.ofReal (4 / 3) ^ s := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 ≤ lengthScale s m := (Real.rpow_pos_of_pos hm₀ _).le
  have hlarge : 4 ≤ 40 * R * m := by
    have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith only [mul_le_mul hR hm' (by norm_num : (0 : ℝ) ≤ 2)
      (show 0 ≤ R by linarith only [hR])]
  have hsmall : lengthScale s m ≤ 1 / 4 := by
    have h := (mul_le_mul_of_nonneg_right hlarge hr).trans hchoice
    linarith only [h]
  apply hausdorff_measure_range_cantor_code_le hr hsmall hcenter hs.le
  have hscale := (iteration_scales hs hα hm).1
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hr hs.le,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m), hscale, ENNReal.ofReal_one]

end FatSingularSets
