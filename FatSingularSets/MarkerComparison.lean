module

public import FatSingularSets.CellCutoff
public import FatSingularSets.CellQuadratic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marker matrices and comparison across different centers

The marker matrix (defM), its principal-minor and norm bounds (goodmark),
and the contribution from its two separate slots in Proposition 4.6.
-/

open scoped BigOperators InnerProductSpace

namespace FatSingularSets.MarkerComparison

open ModelMap (Vec3)
open CellQuadratic
open CellCutoff

/-- The matrix of the rank-one map `v ↦ ⟪u,v⟫ • u`. -/
noncomputable def directionSquare (u : Vec3) : MarkerMatrix :=
  WithLp.toLp 2 fun ij => u ij.1 * u ij.2

@[simp] theorem directionSquare_apply (u : Vec3) (i j : Fin 3) :
    directionSquare u (i, j) = u i * u j :=
  rfl

/-- The marker matrix in (defM), with the saturation scale `S = T̃`. -/
noncomputable def markerMatrix (S γ : ℝ) (p : Vec3) : MarkerMatrix :=
  if p = 0 then 0 else
    scalarMatrix (eta S ‖p‖) -
      (γ * ‖p‖ * deriv (eta S) ‖p‖) • directionSquare (‖p‖⁻¹ • p)

@[simp] theorem markerMatrix_zero (S γ : ℝ) : markerMatrix S γ 0 = 0 := by
  rw [markerMatrix, ite_eq_left rfl]

/-- The principal-minor value for a scalar matrix perturbed along one direction. -/
theorem E₂_scalar_sub_directionSquare (a b : ℝ) (u : Vec3) :
    E₂ (scalarMatrix a - b • directionSquare u) = a * (3 * a - 2 * b * ‖u‖ ^ 2) := by
  rw [E₂_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, scalarMatrix_apply, directionSquare_apply,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

/-- The exact Frobenius norm of the scalar matrix minus the rank-one matrix. -/
theorem norm_scalar_sub_directionSquare_sq (a b : ℝ) (u : Vec3) :
    ‖scalarMatrix a - b • directionSquare u‖ ^ 2 =
      3 * a ^ 2 - 2 * a * b * ‖u‖ ^ 2 + b ^ 2 * (‖u‖ ^ 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, scalarMatrix_apply,
    directionSquare_apply, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

private theorem norm_unit_direction {p : Vec3} (hp : p ≠ 0) : ‖‖p‖⁻¹ • p‖ = 1 := by
  have hn := norm_pos_iff.mpr hp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

/-- The principal-minor identity for a nonzero marker gauge. -/
theorem E₂_markerMatrix (S γ : ℝ) {p : Vec3} (hp : p ≠ 0) :
    E₂ (markerMatrix S γ p) =
      eta S ‖p‖ * (3 * eta S ‖p‖ - 2 * γ * ‖p‖ * deriv (eta S) ‖p‖) := by
  rw [markerMatrix, ite_eq_right hp, E₂_scalar_sub_directionSquare, norm_unit_direction hp, one_pow, mul_one]
  ring

/-- The lower bound and Frobenius norm estimate in (goodmark). -/
theorem markerMatrix_bounds {S γ : ℝ} (hS : 1 ≤ S) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    {p : Vec3} (hp : 1 ≤ ‖p‖) :
    2 * eta S ‖p‖ ^ 2 ≤ E₂ (markerMatrix S γ p) ∧
      ‖markerMatrix S γ p‖ ≤ Real.sqrt 3 * eta S ‖p‖ := by
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hp])
  let a := eta S ‖p‖
  let b := γ * ‖p‖ * deriv (eta S) ‖p‖
  obtain ⟨hb₀, hb₁, ha⟩ := eta_growth hS hp
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hb₀' : 0 ≤ b := by
    dsimp only [b]
    rw [mul_assoc]
    exact mul_nonneg hγ hb₀
  have hb₁' : b ≤ a / 2 := by
    dsimp only [b]
    rw [mul_assoc]
    have h := mul_le_mul hγ' hb₁ hb₀ (by linarith only [ha] : 0 ≤ (1 : ℝ) / 2)
    linarith only [h]
  constructor
  · rw [markerMatrix, ite_eq_right hp₀, E₂_scalar_sub_directionSquare,
      norm_unit_direction hp₀, one_pow, mul_one]
    change 2 * a ^ 2 ≤ a * (3 * a - 2 * b)
    have h : 2 * a ≤ 3 * a - 2 * b := by linarith only [hb₁']
    have h' := mul_le_mul_of_nonneg_left h ha₀
    nlinarith only [h']
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ha₀)).mp ?_
    rw [markerMatrix, ite_eq_right hp₀, norm_scalar_sub_directionSquare_sq, norm_unit_direction hp₀,
      one_pow, mul_one, one_pow, mul_one]
    rw [show (Real.sqrt 3 * a) ^ 2 = 3 * a ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
    change 3 * a ^ 2 - 2 * a * b + b ^ 2 ≤ 3 * a ^ 2
    have h := mul_nonneg hb₀' (show 0 ≤ 2 * a - b by linarith only [ha₀, hb₁'])
    nlinarith only [h]

/-- When the clock is saturated, the marker matrix is the scalar matrix in (defI). -/
theorem markerMatrix_of_saturation {S : ℝ} (hS : 1 ≤ S) (γ : ℝ)
    {p : Vec3} (hp : 2 * S ≤ ‖p‖) :
    markerMatrix S γ p = scalarMatrix (etaFrozen S) := by
  have hp₁ : 1 ≤ ‖p‖ := by linarith only [hS, hp]
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hp₁])
  have hdiv : 2 ≤ ‖p‖ / S :=
    (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hS)).2 hp
  rw [markerMatrix, ite_eq_right hp₀, eta_eq_frozen hS hp, deriv_eta_of_one_le hp₁,
    chi_eq_zero hdiv, mul_zero, zero_smul, sub_zero]

/-- On the unsaturated radius interval where the clock equals the radius. -/
theorem markerMatrix_of_one_le_le {S : ℝ} (γ : ℝ) {p : Vec3}
    (hp₁ : 1 ≤ ‖p‖) (hp₂ : ‖p‖ ≤ S) :
    markerMatrix S γ p = scalarMatrix ‖p‖ - (γ * ‖p‖) • directionSquare (‖p‖⁻¹ • p) := by
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (hp₁.trans hp₂)
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hp₁])
  have hdiv : ‖p‖ / S ≤ 1 := (div_le_iff₀ hS).2 (by simpa only [one_mul] using hp₂)
  rw [markerMatrix, ite_eq_right hp₀, eta_eq_self hp₁ hp₂, deriv_eta_of_one_le hp₁,
    chi_eq_one hdiv, mul_one]

/-- The marker contribution in Step 4, with one marker in each of two slots. -/
noncomputable def slotSecant {m : ℕ} (μ : ℝ) (i j : Fin m) (A B : MarkerMatrix) :
    MarkerBlocks m :=
  μ • (PiLp.single 2 i A - PiLp.single 2 j B)

theorem scalarBlocks_branchBasis_eq_single {m : ℕ} (i : Fin m) (A : MarkerMatrix) :
    scalarBlocks (branchBasis i) A = PiLp.single 2 i A := by
  apply PiLp.ext
  intro k
  change branchBasis i k • A = (PiLp.single 2 i A : MarkerBlocks m) k
  rw [branchBasis_apply, PiLp.single_apply]
  by_cases hk : k = i
  · rw [ite_eq_left hk, ite_eq_left hk, one_smul]
  · rw [ite_eq_right hk, ite_eq_right hk, zero_smul]

theorem slotSecant_apply {m : ℕ} {i j : Fin m} (hij : i ≠ j) (μ : ℝ) (A B : MarkerMatrix)
    (k : Fin m) :
    slotSecant μ i j A B k =
      if k = i then μ • A else if k = j then (-μ) • B else 0 := by
  rw [slotSecant, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply]
  by_cases hi : k = i
  · have hj : k ≠ j := by simpa only [hi] using hij
    rw [ite_eq_left hi, ite_eq_right hj, ite_eq_left hi, sub_zero]
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hj : k = j
    · rw [ite_eq_left hj, ite_eq_left hj, zero_sub, smul_neg, neg_smul]
    · rw [ite_eq_right hj, ite_eq_right hj, sub_zero, smul_zero]

/-- On distinct slots the marker quadratic form has no mixed term. -/
theorem Q₂_slotSecant {m : ℕ} {i j : Fin m} (hij : i ≠ j) (μ : ℝ) (A B : MarkerMatrix) :
    Q₂ m (slotSecant μ i j A B) = μ ^ 2 * (E₂ A + E₂ B) := by
  have h (k : Fin m) : E₂ (slotSecant μ i j A B k) =
      (if k = i then μ ^ 2 * E₂ A else 0) + (if k = j then μ ^ 2 * E₂ B else 0) := by
    rw [slotSecant_apply hij]
    by_cases hi : k = i
    · have hj : k ≠ j := by simpa only [hi] using hij
      simp only [ite_eq_left hi, ite_eq_right hj, add_zero, QuadraticMap.map_smul, smul_eq_mul, sq]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add]
      by_cases hj : k = j
      · simp only [ite_eq_left hj, QuadraticMap.map_smul, smul_eq_mul, neg_mul_neg, sq]
      · rw [ite_eq_right hj, ite_eq_right hj, map_zero]
  rw [Q₂_apply]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_add]

/-- Orthogonality of the different marker slots for the Euclidean product norm. -/
theorem norm_slotSecant_sq {m : ℕ} {i j : Fin m} (hij : i ≠ j) (μ : ℝ) (A B : MarkerMatrix) :
    ‖slotSecant μ i j A B‖ ^ 2 = μ ^ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  have h (k : Fin m) : ‖slotSecant μ i j A B k‖ ^ 2 =
      (if k = i then μ ^ 2 * ‖A‖ ^ 2 else 0) + (if k = j then μ ^ 2 * ‖B‖ ^ 2 else 0) := by
    rw [slotSecant_apply hij]
    by_cases hi : k = i
    · have hj : k ≠ j := by simpa only [hi] using hij
      simp only [ite_eq_left hi, ite_eq_right hj, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add]
      by_cases hj : k = j
      · simp only [ite_eq_left hj, norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
      · simp only [ite_eq_right hj, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_add]

/-- The marker part of `Z₀` in the distinct-center case of Proposition 4.6. -/
theorem marker_secant_bounds {m : ℕ} {i j : Fin m} (hij : i ≠ j) {S γ : ℝ}
    (hS : 1 ≤ S) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (μ : ℝ) {p q : Vec3}
    (hp : 1 ≤ ‖p‖) (hq : 1 ≤ ‖q‖) :
    let M := slotSecant μ i j (markerMatrix S γ p) (markerMatrix S γ q)
    let D₂ := eta S ‖p‖ ^ 2 + eta S ‖q‖ ^ 2
    2 * μ ^ 2 * D₂ ≤ Q₂ m M ∧ ‖M‖ ^ 2 ≤ 3 * μ ^ 2 * D₂ := by
  dsimp only
  obtain ⟨hpQ, hpN⟩ := markerMatrix_bounds hS hγ hγ' hp
  obtain ⟨hqQ, hqN⟩ := markerMatrix_bounds hS hγ hγ' hq
  have hpN' : ‖markerMatrix S γ p‖ ^ 2 ≤ 3 * eta S ‖p‖ ^ 2 := by
    calc
      _ ≤ (Real.sqrt 3 * eta S ‖p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpN 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hqN' : ‖markerMatrix S γ q‖ ^ 2 ≤ 3 * eta S ‖q‖ ^ 2 := by
    calc
      _ ≤ (Real.sqrt 3 * eta S ‖q‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqN 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · rw [Q₂_slotSecant hij]
    have h := mul_le_mul_of_nonneg_left (add_le_add hpQ hqQ) (sq_nonneg μ)
    linarith only [h]
  · rw [norm_slotSecant_sq hij]
    have h := mul_le_mul_of_nonneg_left (add_le_add hpN' hqN') (sq_nonneg μ)
    linarith only [h]

private theorem inner_scalarBlocks {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) (p q : Vec3) :
    ⟪scalarBlocks a p, scalarBlocks b q⟫_ℝ = ⟪a, b⟫_ℝ * ⟪p, q⟫_ℝ := by
  rw [PiLp.inner_apply (scalarBlocks a p) (scalarBlocks b q), PiLp.inner_apply a b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪a k • p, b k • q⟫_ℝ = ⟪a k, b k⟫_ℝ * ⟪p, q⟫_ℝ
  simp only [real_inner_smul_left, real_inner_smul_right, RCLike.inner_apply', conj_trivial]
  ring

private theorem norm_scalarBlocks_sq {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (p : Vec3) :
    ‖scalarBlocks a p‖ ^ 2 = ‖a‖ ^ 2 * ‖p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_scalarBlocks, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- The weighted secant identity (weights), for two unit branch vectors. -/
theorem norm_scalarBlocks_sub_sq_eq {m : ℕ} {a b : EuclideanSpace ℝ (Fin m)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (p q : Vec3) :
    ‖scalarBlocks a p - scalarBlocks b q‖ ^ 2 =
      ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * ⟪a, b⟫_ℝ * ⟪p, q⟫_ℝ := by
  rw [norm_sub_sq_real, norm_scalarBlocks_sq, norm_scalarBlocks_sq, ha, hb, one_pow, one_mul,
    one_mul, inner_scalarBlocks]
  ring

/-- The lower bound in (weights). The branch directions in §4 have nonnegative entries. -/
theorem norm_scalarBlocks_sub_sq_ge {m : ℕ} {a b : EuclideanSpace ℝ (Fin m)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i)
    (p q : Vec3) :
    ‖p - q‖ ^ 2 / 2 ≤ ‖scalarBlocks a p - scalarBlocks b q‖ ^ 2 := by
  have hc : 0 ≤ ⟪a, b⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha₀ i) (hb₀ i)
  have hc' : ⟪a, b⟫_ℝ ≤ 1 := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm a b)
    simpa only [ha, hb, one_mul] using h
  rw [norm_scalarBlocks_sub_sq_eq ha hb, norm_sub_sq_real]
  by_cases hp : 0 ≤ ⟪p, q⟫_ℝ
  · have h := mul_le_mul_of_nonneg_right hc' hp
    have hsub := sq_nonneg ‖p - q‖
    rw [norm_sub_sq_real] at hsub
    linarith only [h, hsub]
  · have hprod := mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hp)
    have hsum : 0 ≤ ‖p‖ ^ 2 + 2 * ⟪p, q⟫_ℝ + ‖q‖ ^ 2 := by
      rw [← norm_add_pow_two_real]
      positivity
    linarith only [hprod, hsum]

/-- The two principal estimates for the main term in the distinct-center case
of Proposition 4.6. The cone input bounds are the preceding (propHH) estimates. -/
theorem distinct_marker_main_term {l m : ℕ} {i j : Fin m} (hij : i ≠ j) {S γ : ℝ}
    (hS : 1 ≤ S) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) (μ : ℝ) {p q : Vec3}
    (hp : 1 ≤ ‖p‖) (hq : 1 ≤ ‖q‖) (P U : MarkerTarget m)
    {c₀ cH : ℝ} (hc₀ : 1 ≤ c₀) (hcH' : 3 ≤ cH ^ 2)
    (hcone : ‖P - U‖ ^ 2 / c₀ ≤ Q₁ l m (blockH l m (1 - γ) P - blockH l m (1 - γ) U))
    (hlip : ‖blockH l m (1 - γ) P - blockH l m (1 - γ) U‖ ≤ cH * ‖P - U‖) :
    let Z₀ : GradientBlocks l m := WithLp.toLp 2
      (blockH l m (1 - γ) P - blockH l m (1 - γ) U,
        slotSecant μ i j (markerMatrix S γ p) (markerMatrix S γ q))
    let d₂ := ‖P - U‖ ^ 2 + μ ^ 2 * (eta S ‖p‖ ^ 2 + eta S ‖q‖ ^ 2)
    d₂ / c₀ ≤ Q l m Z₀ ∧ ‖Z₀‖ ^ 2 ≤ cH ^ 2 * d₂ := by
  dsimp only
  obtain ⟨hQ, hN⟩ := marker_secant_bounds hij hS hγ hγ' μ hp hq
  have hd : 0 ≤ μ ^ 2 * (eta S ‖p‖ ^ 2 + eta S ‖q‖ ^ 2) := by positivity
  have hdiv : μ ^ 2 * (eta S ‖p‖ ^ 2 + eta S ‖q‖ ^ 2) / c₀ ≤
      2 * μ ^ 2 * (eta S ‖p‖ ^ 2 + eta S ‖q‖ ^ 2) := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc₀)]
    have hmul := mul_le_mul_of_nonneg_left hc₀ hd
    nlinarith only [hmul, hd]
  refine ⟨?_, ?_⟩
  · rw [Q_apply, add_div]
    exact add_le_add hcone (hdiv.trans hQ)
  · rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
    · have h := mul_le_mul_of_nonneg_right hcH' hd
      exact hN.trans (by linarith only [h])

end FatSingularSets.MarkerComparison
