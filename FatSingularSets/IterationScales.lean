module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scales in the iteration

The two scales in (scales) and the identities in (scales2) of
*Fat singular sets of minima of uniformly convex integrals*.
-/

open Filter
open scoped Topology

namespace FatSingularSets

/-- Ratio of the radii of two successive generations. -/
noncomputable def lengthScale (s : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ (-1 / s)

/-- Ratio of gradient magnitudes at two successive generations. -/
noncomputable def gradientScale (s α : ℝ) (m : ℕ) : ℝ :=
  lengthScale s m ^ (-α)

/-- The three scaling identities in (scales2). -/
theorem iteration_scales {s α : ℝ} (hs : 0 < s)
    (hα : α < (1 - s) / 2) {m : ℕ} (hm : 2 ≤ m) :
    let γ := s / 2 + α
    let β := 1 - γ
    let r := lengthScale s m
    let Λ := gradientScale s α m
    (m : ℝ) * r ^ s = 1 ∧
    Λ = r ^ (-γ) / Real.sqrt m ∧
    r * Λ = r ^ β / Real.sqrt m ∧
    r * Λ = r ^ (1 - α) ∧ r ^ (1 - α) < 1 := by
  dsimp only
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans hm₁
  have hr₀ : 0 < lengthScale s m := Real.rpow_pos_of_pos hm₀ _
  have hr₁ : lengthScale s m < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hpow : lengthScale s m ^ s = (m : ℝ)⁻¹ := by
    rw [lengthScale, ← Real.rpow_mul hm₀.le]
    have hexponent : -1 / s * s = -1 := div_mul_cancel₀ _ hs.ne'
    rw [hexponent, Real.rpow_neg hm₀.le, Real.rpow_one]
  have hsqrt : lengthScale s m ^ (-(s / 2)) = Real.sqrt m := by
    rw [show -(s / 2) = s * (-(1 / 2)) by ring, Real.rpow_mul hr₀.le, hpow,
      Real.rpow_neg (inv_nonneg.mpr hm₀.le), Real.inv_rpow hm₀.le, inv_inv,
      Real.sqrt_eq_rpow]
  have hfactor (t : ℝ) :
      lengthScale s m ^ (t - s / 2) / Real.sqrt m = lengthScale s m ^ t := by
    rw [sub_eq_add_neg, Real.rpow_add hr₀, hsqrt,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hm₀).ne']
  have hprod : lengthScale s m * gradientScale s α m =
      lengthScale s m ^ (1 - α) := by
    rw [gradientScale, sub_eq_add_neg, Real.rpow_add hr₀, Real.rpow_one]
  refine ⟨?_, ?_, ?_, hprod, ?_⟩
  · rw [hpow, mul_inv_cancel₀ hm₀.ne']
  · rw [show -(s / 2 + α) = -α - s / 2 by ring, hfactor, gradientScale]
  · rw [show 1 - (s / 2 + α) = (1 - α) - s / 2 by ring, hfactor, hprod]
  · exact Real.rpow_lt_one hr₀.le hr₁ (by linarith only [hs, hα])

/-- Existence of a generation size satisfying (choicem). The three fixed lower bounds
on the gradient scale are represented by `A₁`, `A₂`, and `A₃`. -/
theorem exists_iteration_size {s α : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hα : 0 < α)
    (R A₁ A₂ A₃ : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ 40 * R * m * lengthScale s m ≤ 1 ∧
      A₁ ≤ gradientScale s α m ∧ A₂ ≤ gradientScale s α m ∧
      A₃ ≤ gradientScale s α m := by
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdecay : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(1 / s - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr ((lt_div_iff₀ hs).mpr
      (by simpa only [one_mul] using hs₁)))).comp hcast
  have hdecay' : Tendsto (fun m : ℕ => (40 * R) * ((m : ℝ) ^ (-(1 / s - 1))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul (40 * R)
  have hgrowth : Tendsto (fun m : ℕ => (m : ℝ) ^ (α / s)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos hα hs)).comp hcast
  have h₀ := (tendsto_order.1 hdecay').2 1 zero_lt_one
  have h₁ := tendsto_atTop.1 hgrowth A₁
  have h₂ := tendsto_atTop.1 hgrowth A₂
  have h₃ := tendsto_atTop.1 hgrowth A₃
  have hev : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ 40 * R * m * lengthScale s m ≤ 1 ∧
      A₁ ≤ gradientScale s α m ∧ A₂ ≤ gradientScale s α m ∧
      A₃ ≤ gradientScale s α m := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), h₀, h₁, h₂, h₃] with m hm hsep ha₁ ha₂ ha₃
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmul : (m : ℝ) * lengthScale s m = (m : ℝ) ^ (-(1 / s - 1)) := by
      rw [lengthScale, show -(1 / s - 1) = 1 + (-1 / s) by ring,
        Real.rpow_add hm₀, Real.rpow_one]
    have hgrad : gradientScale s α m = (m : ℝ) ^ (α / s) := by
      rw [gradientScale, lengthScale, ← Real.rpow_mul hm₀.le]
      congr 1
      ring
    change 40 * R * ((m : ℝ) ^ (-(1 / s - 1))) < 1 at hsep
    rw [← hmul, ← mul_assoc] at hsep
    exact ⟨hm, hsep.le, hgrad ▸ ha₁, hgrad ▸ ha₂, hgrad ▸ ha₃⟩
  exact hev.exists

/-- At derivative order two, the scale factor used in Proposition 6.3 is
strictly below one exactly in the claimed Sobolev range. -/
theorem second_derivative_scale_lt_one_iff {s α q : ℝ} (hs : 0 < s) (hα : 0 < α)
    {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * (lengthScale s m) ^ (3 : ℕ) *
        ((lengthScale s m)⁻¹ * gradientScale s α m) ^ q < 1 ↔
      q < (3 - s) / (1 + α) := by
  let r := lengthScale s m
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans hm₁
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hm₀ _
  have hr₁ : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hm_scale : (m : ℝ) = r ^ (-s) := by
    change (m : ℝ) = ((m : ℝ) ^ (-1 / s)) ^ (-s)
    rw [← Real.rpow_mul hm₀.le,
      show -1 / s * (-s) = 1 by field_simp, Real.rpow_one]
  change (m : ℝ) * r ^ (3 : ℕ) * (r⁻¹ * r ^ (-α)) ^ q < 1 ↔ _
  rw [← Real.rpow_neg_one r, ← Real.rpow_add hr₀, ← Real.rpow_mul hr₀.le,
    ← Real.rpow_natCast r 3, hm_scale, ← Real.rpow_add hr₀, ← Real.rpow_add hr₀,
    Real.rpow_lt_one_iff_of_pos hr₀]
  have hnot : ¬ 1 < r := not_lt_of_ge hr₁.le
  simp only [hnot, false_and, false_or, hr₁, true_and, Nat.cast_ofNat]
  rw [lt_div_iff₀ (by positivity : 0 < 1 + α)]
  constructor <;> intro h <;> linarith only [h]

end FatSingularSets
