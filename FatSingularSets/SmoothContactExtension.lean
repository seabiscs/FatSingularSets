module

public import FatSingularSets.ContactFirstJet
public import FatSingularSets.ConvexSmoothing

@[expose] public section

/-!
# Smooth strongly convex extension of a quadratic first jet

The constants are the explicit ones from Proposition 7.1.
-/

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Proposition 7.1 in the symmetric-operator representation of the quadratic
form. The parametrizations encode the smooth embedded contact set. -/
theorem exists_smooth_contactExtension
    (μ : Measure V) [μ.IsAddHaarMeasure] (A : V →L[ℝ] V)
    (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {a : ℝ} (ha : 0 < a)
    {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hchart : ∀ x ∈ K, HasSmoothContactChart K x)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ^ 2 / a ≤ ⟪A (x - y), x - y⟫ / 2) :
    let τ := extensionTau a ‖A‖
    let σ := 1 / (10 * a)
    let ν := σ / (1 + 2 * τ * σ)
    let L := 1 / τ + ν
    0 < ν ∧ ν ≤ L ∧ ∃ G : V → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
      (∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
        fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2) ∧
      ∀ x ∈ K, G x = ⟪A x, x⟫ / 2 ∧ HasFDerivAt G (innerSL ℝ (A x)) x := by
  dsimp only
  let τ := extensionTau a ‖A‖
  let σ : ℝ := 1 / (10 * a)
  let ν := σ / (1 + 2 * τ * σ)
  obtain ⟨hτ, _, _⟩ := extensionTau_bounds ha (norm_nonneg A)
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hL : 0 ≤ (1 : ℝ) / τ := by positivity
  obtain ⟨G₀, hg₀, hlip₀, hconv, hjet⟩ :=
    exists_contactExtension_smooth_near_charts A hA ha hK hK₀ hsec
  have hlip (x y : V) :
      ‖fderiv ℝ G₀ x - fderiv ℝ G₀ y‖ ≤ (1 / τ) * ‖x - y‖ := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hlip₀ x y
  obtain ⟨G, hG, heq, hb⟩ := exists_smooth_eq_near_closed_of_uniform_hessian
    μ hg₀ hν hL hconv hlip hK (fun x hx => (hjet x hx).2.2 (hchart x hx))
  refine ⟨hν, le_add_of_nonneg_left hL, G, hG, hb, ?_⟩
  intro x hx
  exact ⟨(heq x hx).self_of_nhds.trans (hjet x hx).1,
    (hjet x hx).2.1.congr_of_eventuallyEq (heq x hx)⟩

/-- The symmetric operator representing twice a real quadratic form. -/
noncomputable def quadraticOperator (P : QuadraticForm ℝ V) : V →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (continuousPolar P)

omit [MeasurableSpace V] [BorelSpace V] in
theorem inner_quadraticOperator (P : QuadraticForm ℝ V) (x v : V) :
    ⟪quadraticOperator P x, v⟫ = continuousPolar P x v :=
  InnerProductSpace.toDual_symm_apply

omit [MeasurableSpace V] [BorelSpace V] in
theorem inner_quadraticOperator_symm (P : QuadraticForm ℝ V) (x v : V) :
    ⟪quadraticOperator P x, v⟫ = ⟪x, quadraticOperator P v⟫ := by
  calc
    _ = continuousPolar P x v := inner_quadraticOperator P x v
    _ = continuousPolar P v x := by
      rw [continuousPolar_apply, continuousPolar_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    _ = ⟪quadraticOperator P v, x⟫ := (inner_quadraticOperator P v x).symm
    _ = _ := real_inner_comm _ _

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_quadraticOperator_le (P : QuadraticForm ℝ V) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) : ‖quadraticOperator P‖ ≤ 2 * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hnorm : ‖quadraticOperator P x‖ = ‖continuousPolar P x‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map _
  rw [hnorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [Real.norm_eq_abs, continuousPolar_apply]
  simpa only [mul_assoc] using abs_polar_bilin_le P hP x y

/-- Smooth contact extension for a quadratic form on a closed smooth embedded set. -/
theorem exists_smooth_contactExtension_of_quadraticForm
    (μ : Measure V) [μ.IsAddHaarMeasure] (P : QuadraticForm ℝ V)
    {a : ℝ} (ha : 0 < a) {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hchart : ∀ x ∈ K, HasSmoothContactChart K x)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ^ 2 / a ≤ P (x - y)) :
    let τ := extensionTau a ‖quadraticOperator P‖
    let σ := 1 / (10 * a)
    let ν := σ / (1 + 2 * τ * σ)
    let L := 1 / τ + ν
    0 < ν ∧ ν ≤ L ∧ ∃ G : V → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
      (∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
        fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2) ∧
      ∀ x ∈ K, G x = P x ∧ fderiv ℝ G x = fderiv ℝ P x := by
  have hval (x : V) : ⟪quadraticOperator P x, x⟫ / 2 = P x := by
    rw [inner_quadraticOperator, continuousPolar_diag]
    ring
  obtain ⟨hν, hL, G, hGs, hb, hj⟩ :=
    exists_smooth_contactExtension μ (quadraticOperator P) (inner_quadraticOperator_symm P)
      ha hK hK₀ hchart (fun x hx y hy => (hval (x - y)).symm ▸ hsec x hx y hy)
  refine ⟨hν, hL, G, hGs, hb, fun x hx => ⟨(hj x hx).1.trans (hval x), ?_⟩⟩
  rw [(hj x hx).2.fderiv, (hasFDerivAt_quadraticForm P x).fderiv]
  ext v
  exact inner_quadraticOperator P x v

end FatSingularSets
