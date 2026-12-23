module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stability of the quadratic comparison estimate

The polarization bound and Lemma 2.1 of De Filippis–Kristensen–Mingione,
*Fat singular sets of minima of uniformly convex integrals*.
-/

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem perturbation_arithmetic {a b M d u v z q₀ q₁ cross : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : 0 < M) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hq₀ : d ^ 2 / a ≤ q₀) (hqu : q₀ ≤ M * u ^ 2)
    (hquv : -(M * u * v) ≤ cross) (hqv : -(M * v ^ 2) ≤ q₁)
    (hu' : u ≤ b * d) (hv' : v ≤ d / (6 * a * b * M)) (hz' : z ≤ u + v) :
    d ^ 2 / (2 * a) ≤ q₀ + 2 * cross + q₁ ∧
      z ^ 2 / (8 * a * b ^ 2) ≤ d ^ 2 / (2 * a) ∧ z ≤ 2 * b * d := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hb₀ : 0 < b := by linarith only [hb]
  have hv_bound := (le_div_iff₀ (by positivity : 0 < 6 * a * b * M)).mp hv'
  rcases hd.eq_or_lt with rfl | hd₀
  · have hu₀ : u = 0 := by linarith only [hu, hu']
    have hv₀ : v = 0 := le_antisymm
      (nonpos_of_mul_nonpos_left hv_bound (by positivity)) hv
    have hz₀ : z = 0 := by linarith only [hz, hz', hu₀, hv₀]
    simp only [hu₀, hv₀, hz₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, neg_zero] at *
    exact ⟨by linarith only [hq₀, hquv, hqv], le_rfl, le_rfl⟩
  have hd_sq : 0 < d ^ 2 := by positivity
  have hunit : 1 ≤ a * b ^ 2 * M := by
    have hupper : q₀ ≤ M * (b * d) ^ 2 :=
      hqu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' 2) hM.le)
    apply le_of_mul_le_mul_right _ hd_sq
    have h := (div_le_iff₀ ha₀).mp (hq₀.trans hupper)
    nlinarith only [h]
  have hsmall : v ≤ b * d / 6 := by
    have h₁ : v ≤ a * b ^ 2 * M * v := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hunit hv
    have h₂ : 6 * (a * b ^ 2 * M * v) ≤ b * d := by
      calc
        _ = (v * (6 * a * b * M)) * b := by ring
        _ ≤ _ := by simpa only [mul_comm d b] using mul_le_mul_of_nonneg_right hv_bound hb₀.le
    linarith only [h₁, h₂]
  have hcross : 2 * (M * u * v) ≤ d ^ 2 / (3 * a) := by
    apply (le_div_iff₀ (by positivity : 0 < 3 * a)).mpr
    have h := mul_le_mul_of_nonneg_left hv_bound hd
    have h' := mul_le_mul_of_nonneg_right hu' (show 0 ≤ 6 * a * M * v by positivity)
    nlinarith only [h, h']
  have hv_sq : M * v ^ 2 ≤ d ^ 2 / (36 * a) := by
    apply (le_div_iff₀ (by positivity : 0 < 36 * a)).mpr
    have h := mul_le_mul_of_nonneg_left hv_bound hd
    have h' := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mp hsmall)
      (show 0 ≤ 6 * a * M * v by positivity)
    nlinarith only [h, h']
  have hz_bound : z ≤ 2 * b * d := by
    have : 0 ≤ b * d := by positivity
    linarith only [hz', hu', hsmall, this]
  refine ⟨?_, ?_, hz_bound⟩
  · have h₁ : d ^ 2 / (3 * a) = (d ^ 2 / a) / 3 := by ring
    have h₂ : d ^ 2 / (36 * a) = (d ^ 2 / a) / 36 := by ring
    have h₃ : d ^ 2 / (2 * a) = (d ^ 2 / a) / 2 := by ring
    rw [h₁] at hcross
    rw [h₂] at hv_sq
    rw [h₃]
    linarith only [hq₀, hquv, hqv, hcross, hv_sq,
      show 0 ≤ d ^ 2 / a by positivity]
  · have h := pow_le_pow_left₀ hz hz_bound 2
    apply (div_le_div_iff₀ (by positivity : 0 < 8 * a * b ^ 2)
      (by positivity : 0 < 2 * a)).mpr
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * a by positivity)
    nlinarith only [h']

/-- The diagonal bound on a quadratic form also controls its associated bilinear form. -/
theorem abs_polar_bilin_le (Q : QuadraticForm ℝ V) {M : ℝ}
    (hQ : ∀ x, |Q x| ≤ M * ‖x‖ ^ 2) (x y : V) :
    |Q.polarBilin x y| ≤ 2 * M * ‖x‖ * ‖y‖ := by
  have hadd (u v : V) : Q (u + v) = Q u + Q v + Q.polarBilin u v := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    ring
  have hunit (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      |Q.polarBilin u v| ≤ 2 * M := by
    have hsub : Q (u - v) = Q u + Q v - Q.polarBilin u v := by
      rw [sub_eq_add_neg, hadd]
      simp only [QuadraticMap.map_neg, map_neg, sub_eq_add_neg]
    have hid : Q (u + v) - Q (u - v) = 2 * Q.polarBilin u v := by
      rw [hadd, hsub]
      ring
    have h := (abs_sub (Q (u + v)) (Q (u - v))).trans
      (add_le_add (hQ (u + v)) (hQ (u - v)))
    rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← mul_add,
      parallelogram_law_with_norm ℝ, hu, hv] at h
    linarith only [h]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u := ‖x‖⁻¹ • x
  let v := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx₀),
      inv_mul_cancel₀ hx₀.ne']
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₀),
      inv_mul_cancel₀ hy₀.ne']
  have hxu : ‖x‖ • u = x := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hx₀.ne', one_smul]
  have hyv : ‖y‖ • v = y := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hy₀.ne', one_smul]
  calc
    |Q.polarBilin x y| = ‖x‖ * (‖y‖ * |Q.polarBilin u v|) := by
      conv_lhs => rw [← hxu, ← hyv]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y), mul_left_comm]
    _ ≤ ‖x‖ * (‖y‖ * (2 * M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hunit u v hu hv) hy₀.le) hx₀.le
    _ = 2 * M * ‖x‖ * ‖y‖ := by ring

/-- Lemma 2.1, with the quadratic form norm bound written as a diagonal estimate. -/
theorem quadratic_add_perturbation (Q : QuadraticForm ℝ V) {a b M d : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : 0 < M) (hd : 0 ≤ d)
    (hQ : ∀ x, |Q x| ≤ M * ‖x‖ ^ 2) {Z₀ Z₁ : V}
    (hmain : d ^ 2 / a ≤ Q Z₀) (hZ₀ : ‖Z₀‖ ≤ b * d)
    (hZ₁ : ‖Z₁‖ ≤ d / (6 * a * b * M)) :
    d ^ 2 / (2 * a) ≤ Q (Z₀ + Z₁) ∧
      ‖Z₀ + Z₁‖ ^ 2 / (8 * a * b ^ 2) ≤ d ^ 2 / (2 * a) ∧
      ‖Z₀ + Z₁‖ ≤ 2 * b * d := by
  have hcross := (abs_le.mp (abs_polar_bilin_le Q hQ Z₀ Z₁)).1
  have h := perturbation_arithmetic ha hb hM hd (norm_nonneg Z₀) (norm_nonneg Z₁)
    (norm_nonneg (Z₀ + Z₁)) hmain ((le_abs_self _).trans (hQ Z₀))
    (show -(M * ‖Z₀‖ * ‖Z₁‖) ≤ Q.polarBilin Z₀ Z₁ / 2 by linarith only [hcross])
    (abs_le.mp (hQ Z₁)).1 hZ₀ hZ₁ (norm_add_le Z₀ Z₁)
  have heq : Q Z₀ + 2 * (Q.polarBilin Z₀ Z₁ / 2) + Q Z₁ = Q (Z₀ + Z₁) := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    ring
  rwa [heq] at h

/-- The difference estimate (ratio2) used to compare separate generations. -/
theorem quadratic_sub_perturbation (Q : QuadraticForm ℝ V) {a M : ℝ}
    (ha : 1 ≤ a) (hM : 0 < M) (hQ : ∀ x, |Q x| ≤ M * ‖x‖ ^ 2)
    {X Y : V} (hX : ‖X‖ ^ 2 / a ≤ Q X) (hY : ‖Y‖ ≤ ‖X‖ / (6 * a * M)) :
    ‖X - Y‖ ^ 2 / (8 * a) ≤ Q (X - Y) := by
  obtain ⟨hl, hu, _⟩ :=
    quadratic_add_perturbation Q ha (b := 1) le_rfl hM (norm_nonneg X) hQ
      (Z₁ := -Y) hX
      (by rw [one_mul])
      (by simpa only [norm_neg, mul_one] using hY)
  simpa only [sub_eq_add_neg, one_pow, mul_one] using hu.trans hl

end FatSingularSets
