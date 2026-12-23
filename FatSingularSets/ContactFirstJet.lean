module

public import FatSingularSets.ContactChart
public import FatSingularSets.ProximalSmooth
public import FatSingularSets.SmoothCurvature
public import FatSingularSets.QuadraticShift

@[expose] public section

/-!
# Continuously differentiable convex extension of the contact data

This implements the transported first jet and the Moreau extension of
Proposition 7.1, with quantitative strong convexity and a Lipschitz gradient.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The shifted quadratic form with the small positive quadratic subtracted. -/
noncomputable def shiftedContactForm (A : V →L[ℝ] V) (T : (V →L[ℝ] V)ˣ) (σ : ℝ) :
    QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap
    ((1 / 2 : ℝ) • (innerₗ V).comp (A.comp (↑T⁻¹ : V →L[ℝ] V)).toLinearMap -
      σ • innerₗ V)

theorem shiftedContactForm_apply (A : V →L[ℝ] V) (T : (V →L[ℝ] V)ˣ) (σ : ℝ) (y : V) :
    shiftedContactForm A T σ y = shiftedQuadratic A T y - σ * ‖y‖ ^ 2 := by
  change (1 / 2 : ℝ) * ⟪A ((↑T⁻¹ : V →L[ℝ] V) y), y⟫ - σ * ⟪y, y⟫ =
    ⟪A ((↑T⁻¹ : V →L[ℝ] V) y), y⟫ / 2 - σ * ‖y‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  ring

private theorem shiftedContactForm_polar_at_shift {τ : ℝ}
    (A : V →L[ℝ] V) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (T : (V →L[ℝ] V)ˣ) (hT : (T : V →L[ℝ] V) = extensionShift τ A)
    (σ : ℝ) (x z : V) :
    (shiftedContactForm A T σ).polarBilin ((T : V →L[ℝ] V) x) z +
      2 * σ * ⟪(T : V →L[ℝ] V) x, z⟫ = ⟪A x, z⟫ := by
  let e := ContinuousLinearEquiv.ofUnit T
  have hleft : (↑T⁻¹ : V →L[ℝ] V) ((T : V →L[ℝ] V) x) = x := e.symm_apply_apply x
  have hright : (T : V →L[ℝ] V) ((↑T⁻¹ : V →L[ℝ] V) z) = z := e.apply_symm_apply z
  have hAT (y : V) : ⟪A y, (T : V →L[ℝ] V) x⟫ = ⟪A x, (T : V →L[ℝ] V) y⟫ := by
    rw [hT]
    change ⟪A y, x - τ • A x⟫ = ⟪A x, y - τ • A y⟫
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hA y x]
    rw [real_inner_comm y (A x), real_inner_comm (A y) (A x)]
  rw [shiftedContactForm, QuadraticMap.polarBilin_apply_apply,
    LinearMap.BilinMap.polar_toQuadraticMap]
  change ((1 / 2 : ℝ) * ⟪A ((↑T⁻¹ : V →L[ℝ] V) ((T : V →L[ℝ] V) x)), z⟫ -
      σ * ⟪(T : V →L[ℝ] V) x, z⟫) +
    ((1 / 2 : ℝ) * ⟪A ((↑T⁻¹ : V →L[ℝ] V) z), (T : V →L[ℝ] V) x⟫ -
      σ * ⟪z, (T : V →L[ℝ] V) x⟫) +
      2 * σ * ⟪(T : V →L[ℝ] V) x, z⟫ = ⟪A x, z⟫
  rw [hleft, hAT, hright, real_inner_comm z ((T : V →L[ℝ] V) x)]
  ring

/-- The intermediate extension on an arbitrary closed nonempty contact set,
with the exact transported first jet and uniform quantitative bounds. -/
theorem exists_contactExtension_smooth_near_charts [FiniteDimensional ℝ V]
    (A : V →L[ℝ] V) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    {a : ℝ} (ha : 0 < a) {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ^ 2 / a ≤ ⟪A (x - y), x - y⟫ / 2) :
    let τ := extensionTau a ‖A‖
    let σ := 1 / (10 * a)
    ∃ G : V → ℝ, ContDiff ℝ 1 G ∧
      (∀ x y, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ ‖x - y‖ / τ) ∧
      ConvexOn ℝ univ (fun x => G x - (σ / (1 + 2 * τ * σ)) * ‖x‖ ^ 2) ∧
      ∀ x ∈ K, G x = ⟪A x, x⟫ / 2 ∧ HasFDerivAt G (innerSL ℝ (A x)) x ∧
        (HasSmoothContactChart K x →
          ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (↑(⊤ : ℕ∞)) G y) := by
  classical
  dsimp only
  let τ := extensionTau a ‖A‖
  let σ : ℝ := 1 / (10 * a)
  obtain ⟨hτ, hτ₁, hτ₂⟩ := extensionTau_bounds ha (norm_nonneg A)
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  obtain ⟨T, hT⟩ := isUnit_extensionShift A hτ.le hτ₁
  let E := ContinuousLinearEquiv.ofUnit T
  let K' := (T : V →L[ℝ] V) '' K
  have hK' : IsClosed K' := E.toHomeomorph.isClosedMap K hK
  have hK'₀ : K'.Nonempty := hK₀.image _
  let B := A.comp (↑T⁻¹ : V →L[ℝ] V)
  let P := shiftedContactForm A T σ
  have hPval (y : V) : P y = ⟪B y, y⟫ / 2 - σ * ‖y‖ ^ 2 :=
    shiftedContactForm_apply A T σ y
  have hcont : Continuous P := by
    change Continuous (fun y => P y)
    simp_rw [hPval]
    exact ((B.continuous.inner continuous_id).div_const 2).sub
      (continuous_const.mul (continuous_norm.pow 2))
  let M := ‖B‖ / 2 + σ
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hP (y : V) : |P y| ≤ M * ‖y‖ ^ 2 := by
    rw [hPval]
    have hinner : |⟪B y, y⟫| ≤ ‖B‖ * ‖y‖ ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg y))
    calc
      _ ≤ |⟪B y, y⟫ / 2| + |σ * ‖y‖ ^ 2| := abs_sub _ _
      _ ≤ M * ‖y‖ ^ 2 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (mul_nonneg hσ.le (sq_nonneg ‖y‖))]
        dsimp only [M]
        linarith only [hinner]
  have hsec' : ∀ x ∈ K', ∀ y ∈ K', σ * ‖x - y‖ ^ 2 ≤ P (x - y) := by
    intro x hx y hy
    rw [shiftedContactForm_apply, show σ * ‖x - y‖ ^ 2 = ‖x - y‖ ^ 2 / (10 * a) by
      dsimp only [σ]; ring]
    exact shiftedQuadratic_coercive_on_image A T hT ha hτ.le hτ₁ hτ₂ K hsec x hx y hy
  let f := contactEnvelope P K' σ
  have hfσ : ConvexOn ℝ univ (fun y => f y - σ * ‖y‖ ^ 2) :=
    contactEnvelope_strong_convex P hcont hM hσ hP hK' hK'₀ hsec'
  have hf : ConvexOn ℝ univ f := contactEnvelope_convex P hcont hM hσ hP hK' hK'₀ hsec'
  have hbdd := bddBelow_range_contactEnvelope P hσ hP hK'₀ hsec'
  have hp₀ (x : V) := existsUnique_proximalPoint
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hf hbdd hτ x
  choose p hp hu using hp₀
  let G := fun z => proximalCost f τ z (p z)
  have hG := proximal_value_contDiff_and_fderiv_bound hf hτ hp
  refine ⟨G, hG.1, hG.2, proximal_value_strong_convex hτ hσ.le hfσ hp, ?_⟩
  intro x hx
  let w := (T : V →L[ℝ] V) x
  have hw : w ∈ K' := ⟨x, hx, rfl⟩
  have hrel : x - w = τ • A x := by
    change x - (T : V →L[ℝ] V) x = τ • A x
    rw [hT]
    change x - (x - τ • A x) = τ • A x
    abel
  have hrel' : w + τ • A x = x := by rw [← hrel]; abel
  have hm := contactEnvelope_proximal_minimizer P hσ hτ hP hsec' hf hw (A x)
    (shiftedContactForm_polar_at_shift A hA T hT σ x)
  rw [hrel'] at hm
  have hpw : p x = w := (hu x w hm).symm
  have hzero := (translatedQuadraticInf_at_contact P hM hσ hP hsec' hw).1
  refine ⟨?_, ?_, ?_⟩
  · have hfval : f w = shiftedQuadratic A T w := by
      dsimp only [f, contactEnvelope]
      rw [hzero, sub_zero, shiftedContactForm_apply]
      ring
    change f (p x) + ‖x - p x‖ ^ 2 / (2 * τ) = _
    rw [hpw, hfval, hrel, norm_smul, Real.norm_eq_abs, abs_of_pos hτ,
      shiftedQuadratic_apply_shift A T hT x]
    change (⟪A x, x⟫ - τ * ‖A x‖ ^ 2) / 2 + (τ * ‖A x‖) ^ 2 / (2 * τ) = _
    field_simp [hτ.ne']; ring
  · have hd := proximal_value_hasFDerivAt hf hτ hp x
    rw [hpw, hrel, map_smul, smul_smul, one_div, inv_mul_cancel₀ hτ.ne', one_smul] at hd
    exact hd

  · intro hchart
    have hc : HasSmoothContactChart K' w := hchart.image E
    have hfs := eventually_contDiffAt_contactEnvelope P hM hσ hP hK' hsec' hc
    have hpL : LipschitzWith 1 p := by
      apply LipschitzWith.of_dist_le_mul
      intro z w'
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        (proximal_point_and_residual_nonexpansive hf hτ (hp z) (hp w')).1
    have htp : Tendsto p (𝓝 x) (𝓝 w) := by
      simpa only [hpw] using (hpL.continuous.continuousAt (x := x)).tendsto
    filter_upwards [htp.eventually hfs] with z hz
    have hs : ContDiffAt ℝ 2 f (p z) := hz.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    refine (proximal_contDiffAt_of_nonnegative_hessian hf hτ hp z hz ?_).2
    intro v
    let R := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hh := (R.hasFDerivAt.comp (p z)
      ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv
    change 0 ≤ ⟪fderiv ℝ (R ∘ fderiv ℝ f) (p z) v, v⟫
    rw [hh]
    change 0 ≤ ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fderiv ℝ f) (p z) v), v⟫
    rw [InnerProductSpace.toDual_symm_apply]
    exact hessian_nonneg_of_convex hf (p z) v hs

/-- The intermediate extension on an arbitrary closed nonempty contact set,
with the exact transported first jet and uniform quantitative bounds. -/
theorem exists_contDiffOne_contactExtension [FiniteDimensional ℝ V]
    (A : V →L[ℝ] V) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    {a : ℝ} (ha : 0 < a) {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ^ 2 / a ≤ ⟪A (x - y), x - y⟫ / 2) :
    let τ := extensionTau a ‖A‖
    let σ := 1 / (10 * a)
    ∃ G : V → ℝ, ContDiff ℝ 1 G ∧
      (∀ x y, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ ‖x - y‖ / τ) ∧
      ConvexOn ℝ univ (fun x => G x - (σ / (1 + 2 * τ * σ)) * ‖x‖ ^ 2) ∧
      ∀ x ∈ K, G x = ⟪A x, x⟫ / 2 ∧ HasFDerivAt G (innerSL ℝ (A x)) x := by
  obtain ⟨G, hs, hL, hconv, hjet⟩ := exists_contactExtension_smooth_near_charts A hA ha hK hK₀ hsec
  exact ⟨G, hs, hL, hconv, fun x hx => ⟨(hjet x hx).1, (hjet x hx).2.1⟩⟩

end FatSingularSets
