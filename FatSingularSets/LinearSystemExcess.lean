module

public import FatSingularSets.ExcessIteration
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-!
# Transferring linear comparison estimates to mean-square excess
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace FatSingularSets

/-- A quadratic triangle estimate for the sum of two square-integrable fields. -/
theorem integral_norm_sq_add_le {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {f g : X → Y} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x + g x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hfi := hf.integrable_norm_pow (p := 2) (by decide)
  have hgi := hg.integrable_norm_pow (p := 2) (by decide)
  have hi := integral_mono ((hf.add hg).integrable_norm_pow (p := 2) (by decide))
    ((hfi.const_mul 2).add (hgi.const_mul 2)) (fun x => by
      change ‖f x + g x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)]))
  change (∫ x, ‖f x + g x‖ ^ 2 ∂μ) ≤ ∫ x, 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2 ∂μ at hi
  rwa [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul, integral_const_mul] at hi

/-- The mean minimizes the squared distance to constant fields. -/
theorem integral_sq_sub_average_le {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : MemLp f 2 μ) (a : Y) :
    (∫ x, ‖f x - (⨍ y, f y ∂μ)‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x - a‖ ^ 2 ∂μ := by
  let m := ⨍ y, f y ∂μ
  let g (x : X) := f x - m
  let K := innerSL ℝ (m - a)
  have hg : MemLp g 2 μ := hf.sub (memLp_const m)
  have hL : (∫ x, K (g x) ∂μ) = 0 := by
    rw [K.integral_comp_comm (hg.integrable (by norm_num))]
    change K (∫ x, f x - m ∂μ) = 0
    rw [integral_sub_average, map_zero]
  have hi := hg.integrable_norm_pow (p := 2) (by decide)
  have hK := K.integrable_comp (hg.integrable (by norm_num))
  have hconst : Integrable (fun _ : X => ‖m - a‖ ^ 2) μ := integrable_const _
  have hid (x : X) : ‖f x - a‖ ^ 2 = ‖g x‖ ^ 2 + 2 * K (g x) + ‖m - a‖ ^ 2 := by
    change ‖f x - a‖ ^ 2 = ‖g x‖ ^ 2 + 2 * ⟪m - a, g x⟫_ℝ + ‖m - a‖ ^ 2
    rw [← real_inner_comm (m - a) (g x), ← norm_add_sq_real]
    simp [g]
  simp_rw [hid]
  have hic : Integrable (fun x => ‖g x‖ ^ 2 + 2 * K (g x)) μ := hi.add (hK.const_mul 2)
  rw [integral_add hic hconst, integral_add hi (hK.const_mul 2),
    integral_const_mul, hL, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

/-- The normalized mean-square excess of a field is bounded by the decay of
a comparison field and the squared L² comparison error on the larger ball. -/
theorem ballExcess_sq_le_of_linearComparison_inner {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {x : X} {R η θ C ε : ℝ} (hR : 0 < R) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C)
    {f l : X → Y} (hf : MemLp f 2 (μ.restrict (ball x R)))
    (hl : MemLp l 2 (μ.restrict (ball x (η * R)))) (c : Y)
    (hlosc : (∫ y in ball x (θ * (η * R)), ‖l y - c‖ ^ 2 ∂μ) ≤
      C * θ ^ (Module.finrank ℝ X + 2) * (∫ y in ball x (η * R), ‖l y‖ ^ 2 ∂μ))
    (herr : (∫ y in ball x (η * R), ‖l y - (f y - ballAverage μ f x R)‖ ^ 2 ∂μ) ≤
      ε ^ 2 * (∫ y in ball x R, ‖f y - ballAverage μ f x R‖ ^ 2 ∂μ)) :
    ballExcess μ f x (θ * (η * R)) ^ 2 ≤
      η⁻¹ ^ Module.finrank ℝ X *
        (4 * C * (1 + ε ^ 2) * θ ^ 2 + 2 * θ⁻¹ ^ Module.finrank ℝ X * ε ^ 2) *
        ballExcess μ f x R ^ 2 := by
  let T := ball x R
  let U := ball x (η * R)
  let S := ball x (θ * (η * R))
  let m := ballAverage μ f x R
  let g (y : X) := f y - m
  let E := ∫ y in T, ‖g y‖ ^ 2 ∂μ
  let d := Module.finrank ℝ X
  have hR₁ : 0 < η * R := mul_pos hη hR
  have hsub : S ⊆ U := ball_subset_ball (mul_le_of_le_one_left hR₁.le hθ₁)
  have hUT : U ⊆ T := ball_subset_ball (mul_le_of_le_one_left hR.le hη₁)
  have hfS := hf.mono_measure (Measure.restrict_mono (hsub.trans hUT) le_rfl)
  have hlS := hl.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hvolT : 0 < μ.real T := ENNReal.toReal_pos (measure_ball_pos (μ := μ) x hR).ne' measure_ball_ne_top
  have hvolS : 0 < μ.real S := ENNReal.toReal_pos
    (measure_ball_pos (μ := μ) x (mul_pos hθ hR₁)).ne' measure_ball_ne_top
  have hg : MemLp g 2 (μ.restrict T) := hf.sub (memLp_const m)
  have hgU := hg.mono_measure (Measure.restrict_mono hUT le_rfl)
  have hdiff : MemLp (l - g) 2 (μ.restrict U) := hl.sub hgU
  have hsum : (∫ y in U, ‖l y‖ ^ 2 ∂μ) ≤ 2 * (1 + ε ^ 2) * E := by
    have hh := integral_norm_sq_add_le hgU hdiff
    change (∫ y in U, ‖g y + (l y - g y)‖ ^ 2 ∂μ) ≤
      2 * (∫ y in U, ‖g y‖ ^ 2 ∂μ) + 2 * (∫ y in U, ‖l y - g y‖ ^ 2 ∂μ) at hh
    simp_rw [add_sub_cancel] at hh
    refine hh.trans ?_
    have hmono : (∫ y in U, ‖g y‖ ^ 2 ∂μ) ≤ E :=
      setIntegral_mono_set (hg.integrable_norm_pow (p := 2) (by decide))
        (.of_forall fun _ => sq_nonneg _) (.of_forall hUT)
    have he := add_le_add (mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ 2 by norm_num))
      (mul_le_mul_of_nonneg_left herr (show (0 : ℝ) ≤ 2 by norm_num))
    exact he.trans_eq (by ring)
  have hmin := integral_sq_sub_average_le hfS (m + c)
  have hnear : (∫ y in S, ‖f y - ballAverage μ f x (θ * (η * R))‖ ^ 2 ∂μ) ≤
      (4 * C * (1 + ε ^ 2) * θ ^ (d + 2) + 2 * ε ^ 2) * E := by
    refine hmin.trans ?_
    have hsmallError : (∫ y in S, ‖g y - l y‖ ^ 2 ∂μ) ≤ ε ^ 2 * E := by
      simp_rw [norm_sub_rev (g _) (l _)]
      refine (setIntegral_mono_set (hdiff.integrable_norm_pow (p := 2) (by decide))
        (.of_forall fun _ => sq_nonneg _) (.of_forall hsub)).trans herr
    have hosc' := hlosc.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have hb := add_le_add (mul_le_mul_of_nonneg_left hsmallError (show (0 : ℝ) ≤ 2 by norm_num))
      (mul_le_mul_of_nonneg_left hosc' (show (0 : ℝ) ≤ 2 by norm_num))
    have hnorm (y : X) : g y - c = f y - (m + c) := by dsimp [g]; abel
    have hh : (∫ y in S, ‖f y - (m + c)‖ ^ 2 ∂μ) ≤
        2 * (ε ^ 2 * E) + 2 * (C * θ ^ (d + 2) * (2 * (1 + ε ^ 2) * E)) := by
      have hh := integral_norm_sq_add_le ((hgU.mono_measure (Measure.restrict_mono hsub le_rfl)).sub hlS)
        (hlS.sub (memLp_const c))
      change (∫ y in S, ‖g y - l y + (l y - c)‖ ^ 2 ∂μ) ≤ _ at hh
      simp_rw [sub_add_sub_cancel, hnorm] at hh
      exact hh.trans hb
    exact hh.trans_eq (by ring)
  have hratio : μ.real T / μ.real S = η⁻¹ ^ d * θ⁻¹ ^ d := by
    have he := measureReal_ball_div_mul μ x x hR (mul_pos hθ hη)
    rw [mul_assoc, mul_inv, mul_pow, mul_comm (θ⁻¹ ^ d)] at he
    exact he
  have hsmallEq : ballExcess μ f x (θ * (η * R)) ^ 2 =
      (μ.real S)⁻¹ * (∫ y in S, ‖f y - ballAverage μ f x (θ * (η * R))‖ ^ 2 ∂μ) := by
    rw [ballExcess, setAverage_eq, smul_eq_mul, Real.sq_sqrt]
    exact mul_nonneg (inv_nonneg.mpr hvolS.le) (integral_nonneg fun _ => sq_nonneg _)
  have hbigEq : ballExcess μ f x R ^ 2 = (μ.real T)⁻¹ * E := by
    rw [ballExcess, setAverage_eq, smul_eq_mul, Real.sq_sqrt]
    exact mul_nonneg (inv_nonneg.mpr hvolT.le) (integral_nonneg fun _ => sq_nonneg _)
  rw [hsmallEq, hbigEq]
  refine (mul_le_mul_of_nonneg_left hnear (inv_nonneg.mpr hvolS.le)).trans_eq ?_
  have hscale : θ⁻¹ ^ d * θ ^ (d + 2) = θ ^ 2 := by
    rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ.ne', one_pow, one_mul]
  have hI : (μ.real S)⁻¹ = (η⁻¹ ^ d * θ⁻¹ ^ d) * (μ.real T)⁻¹ := by
    rw [← hratio]
    field_simp
  rw [hI]
  calc
    _ = η⁻¹ ^ d *
        (4 * C * (1 + ε ^ 2) * (θ⁻¹ ^ d * θ ^ (d + 2)) + 2 * θ⁻¹ ^ d * ε ^ 2) *
        ((μ.real T)⁻¹ * E) := by ring
    _ = _ := by rw [hscale]

/-- The normalized mean-square excess of a field is bounded by the decay of
a comparison field and the squared L² comparison error on the larger ball. -/
theorem ballExcess_sq_le_of_linearComparison {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {x : X} {R θ C ε : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C)
    {f l : X → Y} (hf : MemLp f 2 (μ.restrict (ball x R)))
    (hl : MemLp l 2 (μ.restrict (ball x R))) (c : Y)
    (hlosc : (∫ y in ball x (θ * R), ‖l y - c‖ ^ 2 ∂μ) ≤
      C * θ ^ (Module.finrank ℝ X + 2) * (∫ y in ball x R, ‖l y‖ ^ 2 ∂μ))
    (herr : (∫ y in ball x R, ‖l y - (f y - ballAverage μ f x R)‖ ^ 2 ∂μ) ≤
      ε ^ 2 * (∫ y in ball x R, ‖f y - ballAverage μ f x R‖ ^ 2 ∂μ)) :
    ballExcess μ f x (θ * R) ^ 2 ≤
      (4 * C * (1 + ε ^ 2) * θ ^ 2 + 2 * θ⁻¹ ^ Module.finrank ℝ X * ε ^ 2) *
        ballExcess μ f x R ^ 2 := by
  have h := ballExcess_sq_le_of_linearComparison_inner μ hR one_pos le_rfl hθ hθ₁ hC (ε := ε) (l := l) hf
  simp only [one_mul, inv_one, one_pow] at h
  exact h hl c hlosc herr

end FatSingularSets
