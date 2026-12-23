module

public import FatSingularSets.SecondDifference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter Metric
open scoped Topology

namespace FatSingularSets

/-- A nonzero second difference at scale a^k rules out every pointwise
Hölder estimate with spatial scaling factor r^β strictly smaller than a. -/
theorem not_pointwiseHolder_of_scaled_second_difference
    {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {x : E} {r a K : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (ha : 0 < a) (hK : 0 < K) {b : F} (hb : b ≠ 0)
    (p q z : ℕ → E)
    (hp : ∀ k, dist (p k) x ≤ K * r ^ k)
    (hq : ∀ k, dist (q k) x ≤ K * r ^ k)
    (hz : ∀ k, dist (z k) x ≤ K * r ^ k)
    (hdiff : ∀ k, u (p k) + u (q k) - u (z k) - u (z k) = a ^ k • b)
    {β C : ℝ} (hβ : 0 < β) (hlt : r ^ β < a) (hC : 0 ≤ C) :
    ¬ ∀ᶠ y in 𝓝 x, dist (u y) (u x) ≤ C * dist y x ^ β := by
  intro he
  have hscale : Tendsto (fun k : ℕ => K * r ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul K
  let D := 4 * (C * K ^ β)
  have hl : Tendsto (fun k : ℕ => D * (r ^ β / a) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ r ^ β / a by positivity) ((div_lt_one ha).mpr hlt)).const_mul D
  have htend (f : ℕ → E) (hf : ∀ k, dist (f k) x ≤ K * r ^ k) :
      ∀ᶠ k in atTop, ‖u (f k) - u x‖ ≤ C * (K * r ^ k) ^ β := by
    have ht : Tendsto f atTop (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hf hscale)
    filter_upwards [ht.eventually he] with k hk
    rw [← dist_eq_norm]
    exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hf k) hβ.le) hC)
  obtain ⟨k, hk, hp', hq', hz'⟩ := ((hl.eventually (gt_mem_nhds (norm_pos_iff.mpr hb))).and
    ((htend p hp).and ((htend q hq).and (htend z hz)))).exists
  have hh : a ^ k * ‖b‖ ≤ 4 * (C * (K * r ^ k) ^ β) := by
    have h : a ^ k • b = (u (p k) - u x) + (u (q k) - u x) -
        (u (z k) - u x) - (u (z k) - u x) := by rw [← hdiff]; abel
    rw [← Real.norm_of_nonneg (pow_nonneg ha.le k), ← norm_smul, h]
    generalize u (p k) - u x = P at *
    generalize u (q k) - u x = Q at *
    generalize u (z k) - u x = Z at *
    linarith only [norm_sub_le (P + Q - Z) Z, norm_sub_le (P + Q) Z, norm_add_le P Q,
      hp', hq', hz']
  apply (not_le_of_gt hk)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha k)]
  rw [Real.mul_rpow hK.le (pow_nonneg hr.le _), ← Real.rpow_natCast_mul hr.le,
    mul_comm (k : ℝ), Real.rpow_mul_natCast hr.le] at hh
  dsimp only [D]
  linarith only [hh]

end FatSingularSets
