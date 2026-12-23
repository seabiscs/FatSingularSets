module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Shifted quadratic data for the extension construction

The size, invertibility, and secant estimates in Step 1 of Proposition 7.1.
-/

namespace FatSingularSets

/-- The shift parameter from (deftau). -/
noncomputable def extensionTau (a M : ℝ) : ℝ :=
  min (1 / (2 * (1 + M))) (1 / (a * (1 + M) ^ 2))

/-- The two smallness inequalities for the shift parameter. -/
theorem extensionTau_bounds {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    0 < extensionTau a M ∧
      extensionTau a M * M ≤ 1 / 2 ∧ extensionTau a M * M ^ 2 ≤ 1 / a := by
  refine ⟨lt_min (by positivity) (by positivity), ?_, ?_⟩
  · calc
      _ ≤ (1 / (2 * (1 + M))) * M :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hM
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + M))).mpr
        linarith only [hM]
  · calc
      _ ≤ (1 / (a * (1 + M) ^ 2)) * M ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply (div_le_div_iff₀ (by positivity : 0 < a * (1 + M) ^ 2) ha).mpr
        have hsq : M ^ 2 ≤ (1 + M) ^ 2 :=
          pow_le_pow_left₀ hM (by linarith only [hM]) 2
        simpa only [one_mul, mul_comm (M ^ 2) a] using mul_le_mul_of_nonneg_left hsq ha.le

section Shift

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The linear displacement of the contact data. -/
noncomputable def extensionShift (τ : ℝ) (A : V →L[ℝ] V) : V →L[ℝ] V :=
  1 - τ • A

/-- The shift in Step 1 is invertible by the norm bound on its perturbation of the identity. -/
theorem isUnit_extensionShift [CompleteSpace V] {τ : ℝ} (A : V →L[ℝ] V)
    (hτ : 0 ≤ τ) (h : τ * ‖A‖ ≤ 1 / 2) : IsUnit (extensionShift τ A) := by
  change IsUnit (1 - τ • A)
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
  exact h.trans_lt (by norm_num)

/-- The upper and lower distortion bounds for the displacement of the data. -/
theorem norm_extensionShift_bounds {τ : ℝ} (A : V →L[ℝ] V)
    (hτ : 0 ≤ τ) (h : τ * ‖A‖ ≤ 1 / 2) (x : V) :
    ‖x‖ / 2 ≤ ‖extensionShift τ A x‖ ∧
      ‖extensionShift τ A x‖ ≤ 3 / 2 * ‖x‖ := by
  have hsmall : ‖τ • A x‖ ≤ ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
    have hbound := mul_le_mul_of_nonneg_left (A.le_opNorm x) hτ
    have hc := mul_le_mul_of_nonneg_right h (norm_nonneg x)
    linarith only [hbound, hc]
  have hs : extensionShift τ A x = x - τ • A x := rfl
  constructor
  · have hh := norm_add_le (x - τ • A x) (τ • A x)
    rw [sub_add_cancel] at hh
    linarith only [hh, hsmall, congrArg norm hs]
  · have hh := norm_sub_le x (τ • A x)
    linarith only [hh, hsmall, congrArg norm hs]

/-- Coercivity of the shifted quadratic data, evaluated on the image of
a secant satisfying the hypothesis of Proposition 7.1. -/
theorem shifted_secant_coercivity {a τ : ℝ} (A : V →L[ℝ] V)
    (ha : 0 < a) (hτ : 0 ≤ τ) (h₁ : τ * ‖A‖ ≤ 1 / 2) (h₂ : τ * ‖A‖ ^ 2 ≤ 1 / a)
    (x : V) (hx : ‖x‖ ^ 2 / a ≤ inner ℝ (A x) x / 2) :
    ‖extensionShift τ A x‖ ^ 2 / (10 * a) ≤
      (inner ℝ (A x) x - τ * ‖A x‖ ^ 2) / 2 - ‖extensionShift τ A x‖ ^ 2 / (10 * a) := by
  have hA := pow_le_pow_left₀ (norm_nonneg (A x)) (A.le_opNorm x) 2
  rw [mul_pow] at hA
  have hT := pow_le_pow_left₀ (norm_nonneg (extensionShift τ A x))
    (norm_extensionShift_bounds A hτ h₁ x).2 2
  rw [mul_pow] at hT
  have hAx : τ * ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 / a := by
    calc
      _ ≤ τ * (‖A‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hA hτ
      _ = (τ * ‖A‖ ^ 2) * ‖x‖ ^ 2 := by rw [mul_assoc]
      _ ≤ (1 / a) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
      _ = _ := by ring
  have hTx : ‖extensionShift τ A x‖ ^ 2 / (10 * a) ≤ (9 / 40) * (‖x‖ ^ 2 / a) := by
    calc
      _ ≤ ((3 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2) / (10 * a) :=
        div_le_div_of_nonneg_right hT (by positivity)
      _ = _ := by field_simp [ha.ne']; ring
  linarith only [hx, hAx, hTx, show 0 ≤ ‖x‖ ^ 2 / a by positivity]

/-- The shifted quadratic form, in coordinates after the invertible displacement. -/
noncomputable def shiftedQuadratic (A : V →L[ℝ] V) (T : (V →L[ℝ] V)ˣ) (y : V) : ℝ :=
  inner ℝ (A ((↑T⁻¹ : V →L[ℝ] V) y)) y / 2

/-- The transported values in (shift). -/
theorem shiftedQuadratic_apply_shift {τ : ℝ} (A : V →L[ℝ] V)
    (T : (V →L[ℝ] V)ˣ) (hT : (T : V →L[ℝ] V) = extensionShift τ A) (x : V) :
    shiftedQuadratic A T ((T : V →L[ℝ] V) x) =
      (inner ℝ (A x) x - τ * ‖A x‖ ^ 2) / 2 := by
  have hback : (↑T⁻¹ : V →L[ℝ] V) ((T : V →L[ℝ] V) x) = x := by
    change ((↑T⁻¹ : V →L[ℝ] V) * (T : V →L[ℝ] V)) x = x
    rw [Units.inv_mul]
    rfl
  rw [shiftedQuadratic, hback, hT]
  change inner ℝ (A x) (x - τ • A x) / 2 = _
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Subtracting the small quadratic in Step 1 leaves the stated coercivity
on differences of shifted contact points. -/
theorem shiftedQuadratic_coercive_on_image {a τ : ℝ} (A : V →L[ℝ] V)
    (T : (V →L[ℝ] V)ˣ) (hT : (T : V →L[ℝ] V) = extensionShift τ A)
    (ha : 0 < a) (hτ : 0 ≤ τ) (h₁ : τ * ‖A‖ ≤ 1 / 2) (h₂ : τ * ‖A‖ ^ 2 ≤ 1 / a)
    (K : Set V)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ^ 2 / a ≤ inner ℝ (A (x - y)) (x - y) / 2) :
    ∀ x ∈ (T : V →L[ℝ] V) '' K, ∀ y ∈ (T : V →L[ℝ] V) '' K,
      ‖x - y‖ ^ 2 / (10 * a) ≤ shiftedQuadratic A T (x - y) - ‖x - y‖ ^ 2 / (10 * a) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_sub, shiftedQuadratic_apply_shift A T hT, hT]
  exact shifted_secant_coercivity A ha hτ h₁ h₂ (x - y) (hsec x hx y hy)

end Shift

end FatSingularSets
