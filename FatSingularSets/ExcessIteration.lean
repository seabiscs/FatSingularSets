module

public import FatSingularSets.SingularDensity
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Geometric iteration of mean-square excess
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Average on an open ball. -/
noncomputable def ballAverage (μ : Measure X) (f : X → Y) (x : X) (r : ℝ) : Y :=
  ⨍ y in ball x r, f y ∂μ

/-- Root mean-square oscillation from the mean on an open ball. -/
noncomputable def ballExcess (μ : Measure X) (f : X → Y) (x : X) (r : ℝ) : ℝ :=
  Real.sqrt (⨍ y in ball x r, ‖f y - ballAverage μ f x r‖ ^ 2 ∂μ)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [CompleteSpace Y] in
theorem ballExcess_nonneg (μ : Measure X) (f : X → Y) (x : X) (r : ℝ) :
    0 ≤ ballExcess μ f x r :=
  Real.sqrt_nonneg _

theorem measureReal_ball_div_mul (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (x y : X) {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    μ.real (ball x r) / μ.real (ball y (θ * r)) = θ⁻¹ ^ Module.finrank ℝ X := by
  have hs : 0 < θ * r := mul_pos hθ hr
  have hy : 0 < μ.real (ball y (θ * r)) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := μ) y hs).ne' measure_ball_ne_top
  apply (div_eq_iff hy.ne').mpr
  have h := Measure.addHaar_ball_mul_of_pos μ x (inv_pos.mpr hθ) (θ * r)
  rw [inv_mul_cancel_left₀ hθ.ne', ← Measure.addHaar_ball_center μ y (θ * r)] at h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (pow_nonneg (inv_nonneg.mpr hθ.le) (Module.finrank ℝ X))] using congrArg ENNReal.toReal h

theorem dist_ballAverage_le_of_subset (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {x y : X} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hsub : ball y (θ * r) ⊆ ball x r) (hf : MemLp f 2 (μ.restrict (ball x r))) :
    dist (ballAverage μ f x r) (ballAverage μ f y (θ * r)) ≤
      θ⁻¹ ^ Module.finrank ℝ X * ballExcess μ f x r := by
  have h := dist_setAverage_le_sqrt_setAverage_sq hsub
    (measure_ball_pos (μ := μ) y (mul_pos hθ hr)).ne' measure_ball_ne_top hf
  simpa only [ballAverage, ballExcess, measureReal_ball_div_mul μ x y hr hθ] using h

/-- The excess on a smaller ball is controlled by the excess on any
containing ball, with the factor determined by the volume ratio. -/
theorem ballExcess_le_of_subset (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {x y : X} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hsub : ball y (θ * r) ⊆ ball x r) (hf : MemLp f 2 (μ.restrict (ball x r))) :
    ballExcess μ f y (θ * r) ≤ 2 * θ⁻¹ ^ Module.finrank ℝ X * ballExcess μ f x r := by
  let S := ball y (θ * r)
  let T := ball x r
  let a := ballAverage μ f x r
  let b := ballAverage μ f y (θ * r)
  let K := θ⁻¹ ^ Module.finrank ℝ X
  let E := ballExcess μ f x r
  have hK : 1 ≤ K := one_le_pow₀ (one_le_inv₀ hθ |>.mpr hθ₁)
  have hE : 0 ≤ E := ballExcess_nonneg _ _ _ _
  have hSr : 0 < μ.real S := ENNReal.toReal_pos
    (measure_ball_pos (μ := μ) y (mul_pos hθ hr)).ne' measure_ball_ne_top
  have hTr : 0 < μ.real T := ENNReal.toReal_pos
    (measure_ball_pos (μ := μ) x hr).ne' measure_ball_ne_top
  let : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hfa : IntegrableOn (fun z => ‖f z - a‖ ^ 2) T μ :=
    ((hf.sub (memLp_const a)).norm : MemLp _ 2 (μ.restrict T)).integrable_sq
  have hfb : IntegrableOn (fun z => ‖f z - b‖ ^ 2) S μ :=
    (((hf.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
      (memLp_const b)).norm : MemLp _ 2 (μ.restrict S)).integrable_sq
  have hab : ‖a - b‖ ≤ K * E :=
    (dist_eq_norm a b) ▸ dist_ballAverage_le_of_subset μ hr hθ hsub hf
  have hpoint (z : X) : ‖f z - b‖ ^ 2 ≤ 2 * ‖f z - a‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
    have h := norm_add_le (f z - a) (a - b)
    rw [sub_add_sub_cancel] at h
    calc
      _ ≤ (‖f z - a‖ + ‖a - b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
      _ ≤ _ := by nlinarith only [sq_nonneg (‖f z - a‖ - ‖a - b‖)]
  have hmono : (∫ z in S, ‖f z - a‖ ^ 2 ∂μ) ≤ ∫ z in T, ‖f z - a‖ ^ 2 ∂μ :=
    setIntegral_mono_set hfa (.of_forall fun _ => sq_nonneg _) (.of_forall hsub)
  have hc : IntegrableOn (fun _ : X => 2 * ‖a - b‖ ^ 2) S μ :=
    integrableOn_const measure_ball_ne_top
  have hIt : (∫ z in S, ‖f z - b‖ ^ 2 ∂μ) ≤
      2 * (∫ z in T, ‖f z - a‖ ^ 2 ∂μ) + μ.real S * (2 * ‖a - b‖ ^ 2) := by
    calc
      _ ≤ ∫ z in S, (2 * ‖f z - a‖ ^ 2 + 2 * ‖a - b‖ ^ 2) ∂μ :=
        integral_mono hfb (((hfa.mono_set hsub).const_mul 2).add hc) hpoint
      _ = 2 * (∫ z in S, ‖f z - a‖ ^ 2 ∂μ) + μ.real S * (2 * ‖a - b‖ ^ 2) := by
        rw [integral_add ((hfa.mono_set hsub).const_mul 2) hc,
          integral_const_mul, setIntegral_const, smul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
  have hratio : μ.real T / μ.real S = K := measureReal_ball_div_mul μ x y hr hθ
  have hbig : E ^ 2 = (μ.real T)⁻¹ * (∫ z in T, ‖f z - a‖ ^ 2 ∂μ) := by
    dsimp [E, ballExcess]
    rw [setAverage_eq, smul_eq_mul, Real.sq_sqrt]
    exact mul_nonneg (inv_nonneg.mpr hTr.le)
      (integral_nonneg fun _ => sq_nonneg _)
  have hsmall : ballExcess μ f y (θ * r) ^ 2 =
      (μ.real S)⁻¹ * (∫ z in S, ‖f z - b‖ ^ 2 ∂μ) := by
    rw [ballExcess, setAverage_eq, smul_eq_mul, Real.sq_sqrt]
    exact mul_nonneg (inv_nonneg.mpr hSr.le)
      (integral_nonneg fun _ => sq_nonneg _)
  have habsq := pow_le_pow_left₀ (norm_nonneg _) hab 2
  have hKE : K * E ^ 2 ≤ (K * E) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hK, sq_nonneg (K - 1)]) (sq_nonneg _)
  have hout : ballExcess μ f y (θ * r) ^ 2 ≤ (2 * K * E) ^ 2 := by
    rw [hsmall]
    calc
      _ ≤ (μ.real S)⁻¹ *
          (2 * (∫ z in T, ‖f z - a‖ ^ 2 ∂μ) + μ.real S * (2 * ‖a - b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hIt (inv_nonneg.mpr hSr.le)
      _ = 2 * K * E ^ 2 + 2 * ‖a - b‖ ^ 2 := by
        rw [hbig, ← hratio]
        field_simp [hSr.ne', hTr.ne']
      _ ≤ _ := by nlinarith only [habsq, hKE]
  exact le_of_sq_le_sq hout (by positivity)

/-- The single-scale contraction hypothesis, with explicit radius, mean and excess cutoffs. -/
def HasBallExcessImprovement (μ : Measure X) (f : X → Y) (Ω : Set X)
    (R M ε θ κ : ℝ) : Prop :=
  ∀ x r, 0 < r → r ≤ R → ball x r ⊆ Ω →
    ‖ballAverage μ f x r‖ ≤ M → ballExcess μ f x r ≤ ε →
    ballExcess μ f x (θ * r) ≤ κ * ballExcess μ f x r

/-- Iteration at one center. The initial reserve in the mean bound dominates the
sum of all changes in the means. -/
theorem ballExcess_decay_of_singleScale (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {Ω : Set X} {x : X} {R M ε θ κ r : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hr : 0 < r) (hrR : r ≤ R) (hsub : ball x r ⊆ Ω)
    (hf : MemLp f 2 (μ.restrict (ball x r)))
    (hmean : ‖ballAverage μ f x r‖ +
      θ⁻¹ ^ Module.finrank ℝ X / (1 - κ) * ballExcess μ f x r ≤ M)
    (hexcess : ballExcess μ f x r ≤ ε)
    (himprove : HasBallExcessImprovement μ f Ω R M ε θ κ) :
    ∀ k : ℕ, ballExcess μ f x (θ ^ k * r) ≤ κ ^ k * ballExcess μ f x r ∧
      ‖ballAverage μ f x (θ ^ k * r)‖ +
        θ⁻¹ ^ Module.finrank ℝ X / (1 - κ) * ballExcess μ f x (θ ^ k * r) ≤ M := by
  let K : ℝ := θ⁻¹ ^ Module.finrank ℝ X
  have hK : 0 ≤ K := pow_nonneg (inv_nonneg.mpr hθ.le) _
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  let A := K / (1 - κ)
  have hA : 0 ≤ A := div_nonneg hK h1κ.le
  have hKA : K + A * κ = A := by
    have h := (div_mul_cancel₀ K h1κ.ne' : A * (1 - κ) = K)
    linarith only [h]
  change ∀ k : ℕ, ballExcess μ f x (θ ^ k * r) ≤ κ ^ k * ballExcess μ f x r ∧
      ‖ballAverage μ f x (θ ^ k * r)‖ + A * ballExcess μ f x (θ ^ k * r) ≤ M
  intro k
  induction k with
  | zero =>
      rw [pow_zero, one_mul, pow_zero, one_mul]
      exact ⟨le_rfl, hmean⟩
  | succ k ih =>
      let s := θ ^ k * r
      have hs : 0 < s := mul_pos (pow_pos hθ _) hr
      have hsr : s ≤ r := by
        exact mul_le_of_le_one_left hr.le (pow_le_one₀ hθ.le hθ₁.le)
      have hsΩ : ball x s ⊆ Ω := (ball_subset_ball hsr).trans hsub
      have hE : 0 ≤ ballExcess μ f x s := ballExcess_nonneg _ _ _ _
      have hMs : ‖ballAverage μ f x s‖ ≤ M :=
        (le_add_of_nonneg_right (mul_nonneg hA hE)).trans ih.2
      have hEs : ballExcess μ f x s ≤ ε := ih.1.trans
        ((mul_le_of_le_one_left (ballExcess_nonneg _ _ _ _) (pow_le_one₀ hκ hκ₁.le)).trans
          hexcess)
      have hstep := himprove x s hs (hsr.trans hrR) hsΩ hMs hEs
      have hLp := hf.mono_measure (Measure.restrict_mono (ball_subset_ball hsr) le_rfl)
      have hinc := dist_ballAverage_le_of_subset μ hs hθ
        (ball_subset_ball (mul_le_of_le_one_left hs.le hθ₁.le)) hLp
      have hmeanStep : ‖ballAverage μ f x (θ * s)‖ ≤
          ‖ballAverage μ f x s‖ + K * ballExcess μ f x s := by
        rw [← dist_zero_right (ballAverage μ f x (θ * s)), ←
          dist_zero_right (ballAverage μ f x s)]
        exact (dist_triangle_left _ _ (ballAverage μ f x s)).trans (by
          linarith only [hinc])
      have hrewrite : θ ^ (k + 1) * r = θ * s := by dsimp [s]; rw [pow_succ]; ring
      rw [hrewrite]
      refine ⟨?_, ?_⟩
      · calc
          _ ≤ κ * ballExcess μ f x s := hstep
          _ ≤ κ * (κ ^ k * ballExcess μ f x r) := mul_le_mul_of_nonneg_left ih.1 hκ
          _ = _ := by rw [pow_succ]; ring
      · calc
          _ ≤ ‖ballAverage μ f x s‖ + K * ballExcess μ f x s +
              A * (κ * ballExcess μ f x s) :=
            add_le_add hmeanStep (mul_le_mul_of_nonneg_left hstep hA)
          _ = ‖ballAverage μ f x s‖ + A * ballExcess μ f x s := by
            calc
              _ = ‖ballAverage μ f x s‖ + (K + A * κ) * ballExcess μ f x s := by ring
              _ = _ := by rw [hKA]
          _ ≤ M := ih.2

end FatSingularSets
