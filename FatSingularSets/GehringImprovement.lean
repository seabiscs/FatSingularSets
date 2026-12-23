module

public import FatSingularSets.GehringRadii
public import FatSingularSets.Variational

@[expose] public section

/-!
# From volume-normalized tails to Gehring self-improvement
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

/-- A tail inequality on concentric balls, with threshold determined by
the outer power integral and the volume of a ball at one tenth of the gap. -/
def HasVolumeTail {n : ℕ} (g : Euclidean n → ℝ)
    (x : Euclidean n) (R p C k : ℝ) : Prop :=
  ∀ a b : ℝ, R / 2 ≤ a → a < b → b ≤ R → ∀ t > 0,
    (∫ y in ball x R, g y ^ p) ≤
      t ^ p * (volume : Measure (Euclidean n)).real (ball 0 ((b - a) / 10)) →
    (∫ y in ball x a ∩ {y | t < g y}, g y ^ p) ≤
      C * t ^ (p - 1) * (∫ y in ball x b ∩ {y | t / k < g y}, g y)

/-- The radius-gap threshold needed in the iteration follows from the mass
threshold in the tail bound by exact volume scaling. -/
theorem integrableOn_rpow_add_of_volume_tail {n : ℕ}
    {x : Euclidean n} {R : ℝ} (hR : 0 < R)
    {g : Euclidean n → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {p C k δ : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hk : 1 ≤ k) (hδ : 0 < δ)
    (hθ₁ : C * δ * k ^ (p + δ - 1) / (p + δ - 1) < 1)
    (hθσ : (C * δ * k ^ (p + δ - 1) / (p + δ - 1)) * (2 : ℝ) ^ (((n : ℝ) / p) * δ) < 1)
    (hg₁ : IntegrableOn g (ball x R)) (hgp : IntegrableOn (fun y => g y ^ p) (ball x R))
    (htail : HasVolumeTail g x R p C k) :
    IntegrableOn (fun y => g y ^ (p + δ)) (ball x (R / 2)) := by
  let E := Euclidean n
  let v : Measure E := volume
  let J := ∫ y in ball x R, g y ^ p
  let u := v.real (ball 0 1)
  let m := (n : ℝ) / p
  let B₀ := (J + 1) * (10 : ℝ) ^ n / u
  let B := B₀ ^ (1 / p)
  have hu : 0 < u := ENNReal.toReal_pos (measure_ball_pos v 0 zero_lt_one).ne' measure_ball_ne_top
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hJ : 0 ≤ J := integral_nonneg fun y => Real.rpow_nonneg (hg₀ y) _
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hB : 0 < B := Real.rpow_pos_of_pos hB₀ _
  have hpow : B ^ p = B₀ := by
    dsimp only [B]
    rw [← Real.rpow_mul hB₀.le, show 1 / p * p = 1 by field_simp [hp₀.ne'], Real.rpow_one]
  refine integrableOn_rpow_add_of_ball_tail v hR hg hg₀ hp hC hk hB hδ hθ₁ hθσ hg₁ hgp ?_
  intro a b ha hab hb t ht
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  have hρ : 0 < d / 10 := by positivity
  have hTh : 0 < B * d ^ (-m) := mul_pos hB (Real.rpow_pos_of_pos hd _)
  have ht₀ := hTh.trans_le ht
  have hsmallvol : v.real (ball 0 (d / 10)) = (d / 10) ^ n * u := by
    have h := congrArg ENNReal.toReal (Measure.addHaar_ball_of_pos v 0 hρ)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le _),
      E, Euclidean, finrank_euclideanSpace_fin, u] using h
  have hdp : (d ^ (-m)) ^ p = (d ^ n)⁻¹ := by
    rw [← Real.rpow_mul hd.le, show -m * p = -(n : ℝ) by dsimp [m]; field_simp [hp₀.ne'],
      Real.rpow_neg hd.le, Real.rpow_natCast]
  have hThEq : (B * d ^ (-m)) ^ p * v.real (ball 0 (d / 10)) = J + 1 := by
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hd.le _), hpow, hdp, hsmallvol, div_pow]
    dsimp only [B₀]
    field_simp [hu.ne', pow_ne_zero _ hd.ne', pow_ne_zero n (by norm_num : (10 : ℝ) ≠ 0)]
  have hmass : J ≤ t ^ p * v.real (ball 0 (d / 10)) := calc
    _ ≤ J + 1 := le_add_of_nonneg_right zero_le_one
    _ = _ := hThEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hTh.le ht hp₀.le) measureReal_nonneg
  exact htail a b ha hab hb t ht₀ hmass

/-- For the tail constants supplied by the reverse Hölder covering argument,
one exponent works on every ball and for every function with those constants. -/
theorem exists_integrableOn_rpow_add_of_reverseHolder_volume_tail {n : ℕ}
    {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧
      ∀ {g : Euclidean n → ℝ}
        {x : Euclidean n} {R : ℝ},
        0 < R → Measurable g → (∀ x, 0 ≤ g x) →
        IntegrableOn g (ball x R) → IntegrableOn (fun y => g y ^ p) (ball x R) →
        HasVolumeTail g x R p ((5 : ℝ) ^ n * (2 * K)) (2 * K) →
        IntegrableOn (fun y => g y ^ (p + δ)) (ball x (R / 2)) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hk : 1 ≤ 2 * K := by linarith
  have hC : 0 ≤ (5 : ℝ) ^ n * (2 * K) := by positivity
  have hm : 0 ≤ (n : ℝ) / p := by positivity
  obtain ⟨δ, hδ, hδ₁, _, hθ₁, hθσ⟩ := exists_gehring_exponent_choice hp hC hk hm
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro g x R hR hg hg₀ hg₁ hgp htail
  exact integrableOn_rpow_add_of_volume_tail hR hg hg₀ hp hC hk hδ hθ₁ hθσ hg₁ hgp htail

end FatSingularSets
