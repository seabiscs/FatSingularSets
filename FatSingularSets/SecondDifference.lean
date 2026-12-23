module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Non-differentiability from the affine cancellation

The implication from (seconddiff) to (nodiff) in the proof of Theorem 1.1.
-/

open Filter Metric
open scoped Topology

namespace FatSingularSets

/-- A nonzero second difference at the amplitude scale of the iteration
rules out differentiability at the point approached by the triples. -/
theorem not_differentiableAt_of_scaled_second_difference
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {x : E} {r Λ K : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hΛ : 1 ≤ Λ) (hK : 0 < K) {b : F} (hb : b ≠ 0)
    (p q z : ℕ → E)
    (hmid : ∀ k, p k + q k = z k + z k)
    (hp : ∀ k, dist (p k) x ≤ K * r ^ k)
    (hq : ∀ k, dist (q k) x ≤ K * r ^ k)
    (hz : ∀ k, dist (z k) x ≤ K * r ^ k)
    (hdiff : ∀ k, u (p k) + u (q k) - u (z k) - u (z k) = (r * Λ) ^ k • b) :
    ¬ DifferentiableAt ℝ u x := by
  rintro ⟨L, hL⟩
  let err := fun y => u y - u x - L (y - x)
  let ε := ‖b‖ / (8 * K)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hb) (by positivity)
  have he : ∀ᶠ y in 𝓝 x, ‖err y‖ ≤ ε * ‖y - x‖ :=
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hL)) hε
  have hscale : Tendsto (fun k : ℕ => K * r ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul K
  have htend (f : ℕ → E) (hf : ∀ k, dist (f k) x ≤ K * r ^ k) :
      Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hf hscale)
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := (((htend p hp).eventually he).and
    (((htend q hq).eventually he).and ((htend z hz).eventually he))).exists
  have hmid' : (p k - x) + (q k - x) = (z k - x) + (z k - x) := by
    calc
      _ = (p k + q k) - (x + x) := by abel
      _ = (z k + z k) - (x + x) := by rw [hmid k]
      _ = _ := by abel
  have hlin := congrArg L hmid'
  simp only [map_add] at hlin
  have herr : err (p k) + err (q k) - err (z k) - err (z k) = (r * Λ) ^ k • b := by
    rw [← hdiff k]
    calc
      _ = u (p k) + u (q k) - u (z k) - u (z k) -
          (L (p k - x) + L (q k - x) - (L (z k - x) + L (z k - x))) := by
        dsimp only [err]
        abel
      _ = _ := by rw [hlin, sub_self, sub_zero]
  have hbound : ‖(r * Λ) ^ k • b‖ ≤ 4 * (ε * (K * r ^ k)) := by
    rw [← herr]
    have h₁ := norm_sub_le (err (p k) + err (q k) - err (z k)) (err (z k))
    have h₂ := norm_sub_le (err (p k) + err (q k)) (err (z k))
    have h₃ := norm_add_le (err (p k)) (err (q k))
    have hp' : ‖p k - x‖ ≤ K * r ^ k := by simpa only [dist_eq_norm] using hp k
    have hq' : ‖q k - x‖ ≤ K * r ^ k := by simpa only [dist_eq_norm] using hq k
    have hz' : ‖z k - x‖ ≤ K * r ^ k := by simpa only [dist_eq_norm] using hz k
    linarith only [h₁, h₂, h₃, hk₁.trans (mul_le_mul_of_nonneg_left hp' hε.le),
      hk₂.trans (mul_le_mul_of_nonneg_left hq' hε.le),
      hk₃.trans (mul_le_mul_of_nonneg_left hz' hε.le)]
  have hlower : r ^ k * ‖b‖ ≤ ‖(r * Λ) ^ k • b‖ := by
    have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    have hkΛ : 1 ≤ Λ ^ k := one_le_pow₀ hΛ
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hkΛ (pow_nonneg hr.le k))
      (norm_nonneg b)
  have heq : 4 * (ε * (K * r ^ k)) = r ^ k * ‖b‖ / 2 := by
    dsimp only [ε]
    field_simp; ring
  have hpos : 0 < r ^ k * ‖b‖ := mul_pos (pow_pos hr _) (norm_pos_iff.mpr hb)
  linarith only [hlower, hbound, heq, hpos]

end FatSingularSets
