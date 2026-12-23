module

public import FatSingularSets.ExcessIteration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Geometric excess decay with a scale-dependent error

The change in the mean is controlled by the preceding excess. An initial
radius small enough makes the error from this mean summable across scales.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

private theorem geometric_decay_with_growing_means
    {e m : ℕ → ℝ} {C K q κ B : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hq : 0 ≤ q) (hqκ : q ≤ κ)
    (hκ : (1 / 2 : ℝ) ≤ κ) (hκ₁ : κ < 1)
    (hB : 0 ≤ B) (he₀ : e 0 ≤ B) (hm₀ : m 0 ≤ B)
    (hsmall : K * (1 + C / (1 - κ)) ≤ 1 / 4)
    (hm : ∀ k, m (k + 1) ≤ m k + C * e k)
    (he : ∀ k, e (k + 1) ≤ 1 / 4 * e k + K * q ^ k * m k) :
    ∀ k, e k ≤ B * κ ^ k := by
  let D := C / (1 - κ)
  have hgap : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hD : 0 ≤ D := div_nonneg hC hgap.le
  have hID : 0 ≤ 1 + D := add_nonneg zero_le_one hD
  have hκ₀ : 0 ≤ κ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hκ
  have hDC : C + D * κ = D := by
    have h := div_mul_cancel₀ C hgap.ne'
    change D * (1 - κ) = C at h
    linarith only [h]
  have hbudget (k : ℕ) : e k ≤ B * κ ^ k ∧ m k + D * (B * κ ^ k) ≤ B * (1 + D) := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      refine ⟨he₀, ?_⟩
      linarith only [hm₀]
    | succ k ih =>
      have hBκ : 0 ≤ B * κ ^ k := mul_nonneg hB (pow_nonneg hκ₀ _)
      have hmk : m k ≤ B * (1 + D) :=
        (le_add_of_nonneg_right (mul_nonneg hD hBκ)).trans ih.2
      have hforce : K * q ^ k * m k ≤ (1 / 4 : ℝ) * (B * κ ^ k) := by
        calc
          _ ≤ K * q ^ k * (B * (1 + D)) :=
            mul_le_mul_of_nonneg_left hmk (mul_nonneg hK (pow_nonneg hq _))
          _ ≤ K * κ ^ k * (B * (1 + D)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqκ _) hK) (mul_nonneg hB hID)
          _ = (K * (1 + D)) * (B * κ ^ k) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hBκ
      constructor
      · calc
          e (k + 1) ≤ (1 / 4 : ℝ) * e k + K * q ^ k * m k := he k
          _ ≤ (1 / 4 : ℝ) * (B * κ ^ k) + (1 / 4 : ℝ) * (B * κ ^ k) :=
            add_le_add (mul_le_mul_of_nonneg_left ih.1 (by norm_num)) hforce
          _ = (1 / 2 : ℝ) * (B * κ ^ k) := by ring
          _ ≤ κ * (B * κ ^ k) := mul_le_mul_of_nonneg_right hκ hBκ
          _ = _ := by rw [pow_succ]; ring
      · calc
          m (k + 1) + D * (B * κ ^ (k + 1)) ≤
              m k + C * (B * κ ^ k) + D * (B * κ ^ (k + 1)) :=
            add_le_add ((hm k).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left ih.1 hC))) le_rfl
          _ = m k + (C + D * κ) * (B * κ ^ k) := by rw [pow_succ]; ring
          _ ≤ _ := by rw [hDC]; exact ih.2
  exact fun k => (hbudget k).1

/-- A single-scale excess contraction with a decaying, mean-dependent
error implies geometric excess decay uniformly on a smaller ball. -/
theorem ballExcess_geometric_decay_of_schauder_step {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : EuclideanSpace ℝ (Fin n) → Y} {a : EuclideanSpace ℝ (Fin n)} {R θ β K : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ₁ : θ < 1) (hβ : 0 < β) (hK : 0 ≤ K)
    (hf : MemLp f 2 (volume.restrict (ball a (2 * R))))
    (hstep : ∀ x ∈ ball a R, ∀ s, 0 < s → s ≤ R →
      ballExcess volume f x (θ * s) ≤
        1 / 4 * ballExcess volume f x s + K * s ^ β * (1 + ‖ballAverage volume f x s‖)) :
    ∃ r > 0, r ≤ R ∧ ∃ B ≥ 0, ∃ κ, 0 < κ ∧ κ < 1 ∧
      ∀ x ∈ ball a (R / 2), ∀ k : ℕ, ballExcess volume f x (θ ^ k * r) ≤ B * κ ^ k := by
  let q : ℝ := θ ^ β
  let κ : ℝ := max (1 / 2) q
  let C : ℝ := θ⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  have hq : 0 ≤ q := Real.rpow_nonneg hθ.le _
  have hq₁ : q < 1 := Real.rpow_lt_one hθ.le hθ₁ hβ
  have hκ : 1 / 2 ≤ κ := le_max_left _ _
  have hκ₁ : κ < 1 := max_lt (by norm_num) hq₁
  have hC : 0 ≤ C := pow_nonneg (inv_nonneg.mpr hθ.le) _
  let D := C / (1 - κ)
  have hD : 0 ≤ D := div_nonneg hC (sub_pos.mpr hκ₁).le
  have hID : 0 < 1 + D := by positivity
  let A := 4 * (K + 1) * (1 + D)
  have hA : 0 < A := by dsimp [A]; positivity
  let r₀ : ℝ := A⁻¹ ^ β⁻¹
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (inv_pos.mpr hA) _
  let r := min R r₀
  have hr : 0 < r := lt_min hR hr₀
  have hrR : r ≤ R := min_le_left _ _
  have hrpow : r ^ β ≤ A⁻¹ := by
    calc
      _ ≤ r₀ ^ β := Real.rpow_le_rpow hr.le (min_le_right _ _) hβ.le
      _ = _ := by
        dsimp [r₀]
        rw [← Real.rpow_mul (inv_nonneg.mpr hA.le), inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hsmall : K * r ^ β * (1 + D) ≤ 1 / 4 := by
    calc
      _ ≤ (K + 1) * A⁻¹ * (1 + D) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_add_of_nonneg_right zero_le_one) hrpow
            (Real.rpow_nonneg hr.le _) (by positivity)) hID.le
      _ = _ := by
        dsimp [A]
        field_simp [show K + 1 ≠ 0 by positivity, hID.ne']
  let η := r / (2 * R)
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hrR, hR])
  have hηR : η * (2 * R) = r := div_mul_cancel₀ _ (by positivity)
  let T := η⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let E := ballExcess volume f a (2 * R)
  let B := 1 + ‖ballAverage volume f a (2 * R)‖ + 2 * T * E
  have hT : 0 ≤ T := pow_nonneg (inv_nonneg.mpr hη.le) _
  have hE : 0 ≤ E := ballExcess_nonneg _ _ _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨r, hr, hrR, B, hB, κ, (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ, hκ₁, ?_⟩
  intro x hx
  have hxa : dist x a < R / 2 := hx
  have hxR : x ∈ ball a R := (ball_subset_ball (by linarith only [hR])) hx
  have hsub : ball x r ⊆ ball a (2 * R) := ball_subset_ball' (by linarith only [hxa, hR, hrR])
  have he₀ : ballExcess volume f x r ≤ B := by
    have h := ballExcess_le_of_subset volume (by positivity : 0 < 2 * R) hη hη₁
      (by rwa [hηR]) hf
    rw [hηR] at h
    exact h.trans (le_add_of_nonneg_left (by positivity))
  have hm₀ : 1 + ‖ballAverage volume f x r‖ ≤ B := by
    have h := dist_ballAverage_le_of_subset volume (by positivity : 0 < 2 * R) hη
      (by rwa [hηR]) hf
    rw [hηR, dist_comm] at h
    have hmean := (dist_triangle (ballAverage volume f x r)
      (ballAverage volume f a (2 * R)) 0).trans (add_le_add h le_rfl)
    simp only [dist_zero_right] at hmean
    dsimp only [B]
    linarith only [hmean, mul_nonneg hT hE]
  have hk (k : ℕ) : θ ^ k * r ≤ r :=
    mul_le_of_le_one_left hr.le (pow_le_one₀ hθ.le hθ₁.le)
  have hpos (k : ℕ) : 0 < θ ^ k * r := mul_pos (pow_pos hθ _) hr
  have hnext (k : ℕ) : θ ^ (k + 1) * r = θ * (θ ^ k * r) := by rw [pow_succ]; ring
  refine geometric_decay_with_growing_means
    (e := fun k => ballExcess volume f x (θ ^ k * r))
    (m := fun k => 1 + ‖ballAverage volume f x (θ ^ k * r)‖)
    (C := C) (K := K * r ^ β) (q := q) (κ := κ) (B := B)
    hC (mul_nonneg hK (Real.rpow_nonneg hr.le _)) hq (le_max_right _ _) hκ hκ₁ hB
    (by simpa only [pow_zero, one_mul] using he₀)
    (by simpa only [pow_zero, one_mul] using hm₀) hsmall ?_ ?_
  · intro k
    rw [hnext]
    let s := θ ^ k * r
    have hfs : MemLp f 2 (volume.restrict (ball x s)) :=
      hf.mono_measure (Measure.restrict_mono ((ball_subset_ball (hk k)).trans hsub) le_rfl)
    have h := dist_ballAverage_le_of_subset volume (hpos k) hθ
      (ball_subset_ball (mul_le_of_le_one_left (hpos k).le hθ₁.le)) hfs
    rw [dist_comm] at h
    change dist (ballAverage volume f x (θ * s)) (ballAverage volume f x s) ≤
      C * ballExcess volume f x s at h
    have hmean := (dist_triangle (ballAverage volume f x (θ * s))
      (ballAverage volume f x s) 0).trans (add_le_add h le_rfl)
    simp only [dist_zero_right] at hmean
    linarith only [hmean]
  · intro k
    rw [hnext]
    have h := hstep x hxR (θ ^ k * r) (hpos k) ((hk k).trans hrR)
    rw [Real.mul_rpow (pow_nonneg hθ.le _) hr.le, ← Real.rpow_pow_comm hθ.le] at h
    convert h using 1
    dsimp only [q]
    ring

end FatSingularSets
