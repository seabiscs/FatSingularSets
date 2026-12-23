module

public import FatSingularSets.ConeIdentity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison on the model cone

The comparison estimates (cone1) and (cone2) of Proposition 3.3 in
De Filippis–Kristensen–Mingione, *Fat singular sets of minima of uniformly
convex integrals*.
-/

namespace FatSingularSets.ConeComparison

open scoped BigOperators InnerProductSpace
open ModelMap ConePairing ConeIdentity

private theorem exists_unit_scale (p : Vec3) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ x : Vec3, ‖x‖ = 1 ∧ p = r • x := by
  by_cases hp : p = 0
  · exact ⟨0, le_rfl, EuclideanSpace.single 0 1, by simp, by rw [hp, zero_smul]⟩
  · have hn := norm_pos_iff.mpr hp
    refine ⟨‖p‖, hn.le, ‖p‖⁻¹ • p, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

private theorem H_scale_unit (l : ℕ) (β : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {x : Vec3} (hx : ‖x‖ = 1) :
    H l β (r • x) = r • gradient l β x := by
  have hx₀ : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  rw [H_smul l β hr, H, ite_eq_right hx₀, hx, inv_one, one_smul, one_smul]

private theorem Q_radial (l : ℕ) (r s : ℝ) (X Y : GradientSpace l) :
    Q l (r • X - s • Y) =
      r ^ 2 * pairing l X X - 2 * r * s * pairing l X Y + s ^ 2 * pairing l Y Y := by
  change pairing l (r • X - s • Y) (r • X - s • Y) = _
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm l Y X]
  ring

/-- The uniform comparison on the positively homogeneous cone in (cone1). -/
theorem exists_cone_bound {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ p q : Vec3,
      ‖p - q‖ ^ 2 / c ≤ Q l (H l (1 - γ) p - H l (1 - γ) q) := by
  obtain ⟨c, hc, hgap⟩ := ConeKernel.kappa_radial_gap hl he hγ hγ₁ hchoice
  refine ⟨c, hc, ?_⟩
  intro p q
  obtain ⟨r, hr, x, hx, rfl⟩ := exists_unit_scale p
  obtain ⟨s, hs, y, hy, rfl⟩ := exists_unit_scale q
  have hxy : ⟪x, y⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by simpa only [hx, hy, one_mul] using abs_real_inner_le_norm x y)
  have hl' : 3 ≤ l := by omega
  rw [H_scale_unit l _ hr hx, H_scale_unit l _ hs hy, Q_radial,
    pairing_gradient_eq_kappa hl' _ hx hy, pairing_gradient_eq_kappa hl' _ hx hx,
    pairing_gradient_eq_kappa hl' _ hy hy, real_inner_self_eq_norm_sq x,
    real_inner_self_eq_norm_sq y, hx, hy, one_pow]
  have hnorm : ‖r • x - s • y‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * ⟪x, y⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr, abs_of_nonneg hs, hx, hy, mul_one, mul_one, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hnorm]
  exact hgap hr hs ⟪x, y⟫_ℝ hxy

/-- Both inequalities in Proposition 3.3, using the same cone constant and a
Lipschitz constant furnished by Lemma 3.1. -/
theorem exists_cone_and_gradient_bounds {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c₀ cH : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧
      (∀ p q : Vec3, ‖p - q‖ ^ 2 / c₀ ≤ Q l (H l (1 - γ) p - H l (1 - γ) q)) ∧
      (∀ x y : Vec3, x ≠ 0 → y ≠ 0 →
        ‖gradient l (1 - γ) x - gradient l (1 - γ) y‖ ^ 2 / (c₀ * cH ^ 2) ≤
          Q l (gradient l (1 - γ) x - gradient l (1 - γ) y)) := by
  obtain ⟨c₀, hc₀, hcone⟩ := exists_cone_bound hl he hγ hγ₁ hchoice
  obtain ⟨cH, hcH, hlip, _⟩ := H_lipschitz_and_derivative_bound (l := l) (by omega) (1 - γ)
  refine ⟨c₀, cH, hc₀, hcH, hcone, ?_⟩
  intro x y hx hy
  rw [gradient_eq_H_gauge l hγ₁ hx, gradient_eq_H_gauge l hγ₁ hy]
  let p := ‖x‖ ^ (-1 - γ) • x
  let q := ‖y‖ ^ (-1 - γ) • y
  have hs : ‖H l (1 - γ) p - H l (1 - γ) q‖ ^ 2 ≤ cH ^ 2 * ‖p - q‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hlip p q) 2
  have hpos : 0 < cH ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hcH)
  have h' : ‖H l (1 - γ) p - H l (1 - γ) q‖ ^ 2 / cH ^ 2 ≤ ‖p - q‖ ^ 2 := by
    apply (div_le_iff₀ hpos).2
    simpa only [mul_comm (cH ^ 2)] using hs
  change ‖H l (1 - γ) p - H l (1 - γ) q‖ ^ 2 / (c₀ * cH ^ 2) ≤ _
  rw [mul_comm c₀, ← div_div]
  exact (div_le_div_of_nonneg_right h' (zero_le_one.trans hc₀)).trans (hcone p q)

/-- The quadratic-form norm bound (normQl), in its pointwise form. -/
theorem abs_Q_le (l : ℕ) (X : GradientSpace l) :
    |Q l X| ≤ (l : ℝ) * ‖X‖ ^ 2 := by
  have h (i j k : Fin 3) : |⟪Tensor3.crossLift i (X j), X k⟫_ℝ| ≤
      (l : ℝ) * (‖X j‖ * ‖X k‖) := by
    rw [← mul_assoc]
    have hi : ‖Tensor3.crossLift i (X j)‖ ≤ (l : ℝ) * ‖X j‖ := by
      simpa only [Fintype.card_fin] using Tensor3.crossLift_norm_le i (X j)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [Q_apply]
  calc
    _ ≤ |⟪Tensor3.crossLift 0 (X 1), X 2⟫_ℝ| + |⟪Tensor3.crossLift 1 (X 2), X 0⟫_ℝ| +
          |⟪Tensor3.crossLift 2 (X 0), X 1⟫_ℝ| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ (l : ℝ) * (‖X 1‖ * ‖X 2‖ + ‖X 2‖ * ‖X 0‖ + ‖X 0‖ * ‖X 1‖) := by
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add (h 0 1 2) (h 1 2 0)) (h 2 0 1)
    _ ≤ (l : ℝ) * ‖X‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have h12 := sq_nonneg (‖X 1‖ - ‖X 2‖)
      have h20 := sq_nonneg (‖X 2‖ - ‖X 0‖)
      have h01 := sq_nonneg (‖X 0‖ - ‖X 1‖)
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h12, h20, h01]) (Nat.cast_nonneg _)

/-- The order conditions (ellchoice) for the model. -/
def IsModelOrder (γ : ℝ) (l : ℕ) : Prop :=
  Even l ∧ 8 ≤ l ∧ 1 ≤ (1 - 2 * γ) * (l : ℝ)

theorem exists_modelOrder {γ : ℝ} (hγ : γ < 1 / 2) : ∃ l, IsModelOrder γ l := by
  have ha : 0 < 1 - 2 * γ := by linarith only [hγ]
  have hb : 0 < 2 * (1 - 2 * γ) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (max 4 (1 / (2 * (1 - 2 * γ))))
  have h₁ : 4 ≤ (k : ℝ) := (le_max_left _ _).trans hk
  have hk₁ : (4 : ℕ) ≤ k := by exact_mod_cast h₁
  have h₂ : 1 ≤ (k : ℝ) * (2 * (1 - 2 * γ)) :=
    (div_le_iff₀ hb).mp ((le_max_right _ _).trans hk)
  refine ⟨k + k, ⟨k, rfl⟩, by omega, ?_⟩
  rw [Nat.cast_add]
  linarith only [h₂]

/-- The smallest even order specified in (ellchoice). -/
noncomputable def modelOrder (γ : ℝ) (hγ : γ < 1 / 2) : ℕ := by
  classical
  exact Nat.find (exists_modelOrder hγ)

theorem modelOrder_spec (γ : ℝ) (hγ : γ < 1 / 2) :
    IsModelOrder γ (modelOrder γ hγ) := by
  classical
  exact Nat.find_spec (exists_modelOrder hγ)

theorem modelOrder_minimal (γ : ℝ) (hγ : γ < 1 / 2) {l : ℕ}
    (hl : IsModelOrder γ l) : modelOrder γ hγ ≤ l := by
  classical
  exact Nat.find_min' (exists_modelOrder hγ) hl

/-- Proposition 3.3 with the manuscript's choice of homogeneity exponent and order. -/
theorem modelOrder_cone_and_gradient_bounds {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    let l := modelOrder γ hγ₁
    ∃ c₀ cH : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧
      (∀ p q : Vec3, ‖p - q‖ ^ 2 / c₀ ≤ Q l (H l (1 - γ) p - H l (1 - γ) q)) ∧
      (∀ x y : Vec3, x ≠ 0 → y ≠ 0 →
        ‖gradient l (1 - γ) x - gradient l (1 - γ) y‖ ^ 2 / (c₀ * cH ^ 2) ≤
          Q l (gradient l (1 - γ) x - gradient l (1 - γ) y)) := by
  obtain ⟨he, hsize, hcoef⟩ := modelOrder_spec γ hγ₁
  exact exists_cone_and_gradient_bounds hsize he hγ hγ₁ hcoef

end FatSingularSets.ConeComparison
