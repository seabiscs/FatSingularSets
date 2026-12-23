module

public import FatSingularSets.IterationScales
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

/-!
# The Sobolev scale ratios in the iteration

The identity and strict bound used in (sob) for the derivatives of orders
zero, one, and two in Proposition 6.3.
-/

namespace FatSingularSets

/-- The exact scale factor in (sob) for any derivative order. -/
theorem iteration_sobolev_scale_eq {s α q : ℝ} (hs : 0 < s) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    (m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ q =
      r ^ (3 - s + q * (1 - (j : ℝ) - α)) := by
  let r := lengthScale s m
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hm₀ _
  have hm_scale : (m : ℝ) = r ^ (-s) := by
    change (m : ℝ) = ((m : ℝ) ^ (-1 / s)) ^ (-s)
    rw [← Real.rpow_mul hm₀.le, show -1 / s * (-s) = 1 by field_simp, Real.rpow_one]
  change (m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * r ^ (-α)) ^ q = _
  rw [← Real.rpow_add hr₀, ← Real.rpow_mul hr₀.le, ← Real.rpow_natCast r 3, hm_scale,
    ← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
  congr 1
  push_cast
  ring

/-- Every factor for the three Sobolev derivative orders is strictly below
one throughout the subcritical range `0 ≤ q < (3-s)/(1+α)`. -/
theorem iteration_sobolev_scale_lt_one {s α q : ℝ} (hs : 0 < s) (hα : 0 < α)
    {m : ℕ} (hm : 2 ≤ m) (hq : 0 ≤ q) (hq' : q < (3 - s) / (1 + α))
    {j : ℕ} (hj : j ≤ 2) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    (m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ q < 1 := by
  let r := lengthScale s m
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hcrit : q * (1 + α) < 3 - s := (lt_div_iff₀ (by positivity)).mp hq'
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  have hsigned := mul_le_mul_of_nonneg_left (show -(1 + α) ≤ 1 - (j : ℝ) - α by linarith only [hj']) hq
  dsimp only
  rw [iteration_sobolev_scale_eq hs hm j]
  exact Real.rpow_lt_one hr₀.le hr₁ (by nlinarith only [hcrit, hsigned])

/-- The factor hypothesis of `memW2p_tsum_iterationCorrection_three` at the
source's exponent `q`, represented in Lean as `ENNReal.ofReal q`. -/
theorem iteration_sobolev_scale_lt_one_ofReal {s α q : ℝ} (hs : 0 < s) (hα : 0 < α)
    {m : ℕ} (hm : 2 ≤ m) (hq : 0 ≤ q) (hq' : q < (3 - s) / (1 + α)) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    ∀ j : ℕ, j ≤ 2 →
      (m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ (ENNReal.ofReal q).toReal < 1 := by
  dsimp only
  intro j hj
  rw [ENNReal.toReal_ofReal hq]
  exact iteration_sobolev_scale_lt_one hs hα hm hq hq' hj

end FatSingularSets
