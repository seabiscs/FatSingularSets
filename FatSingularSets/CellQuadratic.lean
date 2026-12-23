module

public import FatSingularSets.ConeComparison
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Target and quadratic forms for the replacement cell

The Euclidean block carriers and forms of §4.1 of
De Filippis–Kristensen–Mingione, *Fat singular sets of minima of uniformly
convex integrals*.
-/

namespace FatSingularSets.CellQuadratic

open scoped BigOperators Matrix InnerProductSpace
open ModelMap

/-- A real three-by-three matrix with the Frobenius norm. -/
abbrev MarkerMatrix := EuclideanSpace ℝ (Fin 3 × Fin 3)

abbrev ConeTarget (l m : ℕ) := PiLp 2 (fun _ : Fin m => Sym3 l)
abbrev MarkerTarget (m : ℕ) := PiLp 2 (fun _ : Fin m => Vec3)

/-- The target `𝕐` of the replacement cell. -/
abbrev Target (l m : ℕ) := WithLp 2 (ConeTarget l m × MarkerTarget m)

abbrev ConeBlocks (l m : ℕ) := PiLp 2 (fun _ : Fin m => ConePairing.GradientSpace l)
abbrev MarkerBlocks (m : ℕ) := PiLp 2 (fun _ : Fin m => MarkerMatrix)

/-- The gradient carrier `𝕏` of the replacement cell. -/
abbrev GradientBlocks (l m : ℕ) := WithLp 2 (ConeBlocks l m × MarkerBlocks m)

def entry (i j : Fin 3) : MarkerMatrix →ₗ[ℝ] ℝ :=
  PiLp.projₗ 2 (fun _ : Fin 3 × Fin 3 => ℝ) (i, j)

noncomputable def principalMinor (i j : Fin 3) : QuadraticForm ℝ MarkerMatrix :=
  QuadraticMap.linMulLin (entry i i) (entry j j) -
    QuadraticMap.linMulLin (entry i j) (entry j i)

/-- The sum of the three principal two-by-two minors, (defE2). -/
noncomputable def E₂ : QuadraticForm ℝ MarkerMatrix :=
  principalMinor 0 1 + principalMinor 0 2 + principalMinor 1 2

theorem E₂_apply (M : MarkerMatrix) :
    E₂ M = (M (0, 0) * M (1, 1) - M (0, 1) * M (1, 0)) +
      (M (0, 0) * M (2, 2) - M (0, 2) * M (2, 0)) +
      (M (1, 1) * M (2, 2) - M (1, 2) * M (2, 1)) := by
  simp only [E₂, principalMinor, add_apply, sub_apply, QuadraticMap.linMulLin_apply,
    entry, PiLp.projₗ_apply]

/-- The matrix with the same entries as the Euclidean array. -/
def asMatrix (M : MarkerMatrix) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => M (i, j)

/-- The trace expression for the sum of the principal minors. -/
theorem E₂_eq_trace (M : MarkerMatrix) :
    E₂ M = ((Matrix.trace (asMatrix M)) ^ 2 - Matrix.trace (asMatrix M * asMatrix M)) / 2 := by
  rw [E₂_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, asMatrix, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

private theorem abs_mul_le_sq_half (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  have h := sq_nonneg (|a| - |b|)
  nlinarith only [h, sq_abs a, sq_abs b]

/-- The diagonal quadratic form norm bound in (propE2), in pointwise form. -/
theorem abs_E₂_le (M : MarkerMatrix) : |E₂ M| ≤ 2 * ‖M‖ ^ 2 := by
  rw [E₂_apply]
  let a := M (0, 0) * M (1, 1) - M (0, 1) * M (1, 0)
  let b := M (0, 0) * M (2, 2) - M (0, 2) * M (2, 0)
  let c := M (1, 1) * M (2, 2) - M (1, 2) * M (2, 1)
  have h₁ : |a| ≤ (M (0, 0) ^ 2 + M (1, 1) ^ 2) / 2 +
      (M (0, 1) ^ 2 + M (1, 0) ^ 2) / 2 := by
    exact (abs_sub _ _).trans (add_le_add (abs_mul_le_sq_half _ _) (abs_mul_le_sq_half _ _))
  have h₂ : |b| ≤ (M (0, 0) ^ 2 + M (2, 2) ^ 2) / 2 +
      (M (0, 2) ^ 2 + M (2, 0) ^ 2) / 2 := by
    exact (abs_sub _ _).trans (add_le_add (abs_mul_le_sq_half _ _) (abs_mul_le_sq_half _ _))
  have h₃ : |c| ≤ (M (1, 1) ^ 2 + M (2, 2) ^ 2) / 2 +
      (M (1, 2) ^ 2 + M (2, 1) ^ 2) / 2 := by
    exact (abs_sub _ _).trans (add_le_add (abs_mul_le_sq_half _ _) (abs_mul_le_sq_half _ _))
  change |a + b + c| ≤ _
  apply ((abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)).trans
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  nlinarith only [h₁, h₂, h₃, sq_nonneg (M (0, 0)), sq_nonneg (M (0, 1)), sq_nonneg (M (0, 2)),
    sq_nonneg (M (1, 0)), sq_nonneg (M (1, 1)), sq_nonneg (M (1, 2)),
    sq_nonneg (M (2, 0)), sq_nonneg (M (2, 1)), sq_nonneg (M (2, 2))]

/-- The scalar matrix `t Id` as a linear function of `t`. -/
noncomputable def scalarMatrix : ℝ →ₗ[ℝ] MarkerMatrix where
  toFun t := WithLp.toLp 2 fun ij => if ij.1 = ij.2 then t else 0
  map_add' s t := by
    apply PiLp.ext
    intro ij
    simp only [PiLp.add_apply]
    by_cases h : ij.1 = ij.2 <;> simp only [ite_eq_left, ite_eq_right, h, not_false_eq_true, add_zero]
  map_smul' c t := by
    apply PiLp.ext
    intro ij
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : ij.1 = ij.2 <;> simp only [ite_eq_left, ite_eq_right, h, not_false_eq_true, mul_zero]

@[simp] theorem scalarMatrix_apply (t : ℝ) (i j : Fin 3) :
    scalarMatrix t (i, j) = if i = j then t else 0 :=
  rfl

theorem E₂_scalarMatrix (t : ℝ) : E₂ (scalarMatrix t) = 3 * t ^ 2 := by
  rw [E₂_apply]
  norm_num [scalarMatrix_apply, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem norm_scalarMatrix_sq (t : ℝ) : ‖scalarMatrix t‖ ^ 2 = 3 * t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [scalarMatrix_apply, Fin.sum_univ_three,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

/-- The value and Frobenius norm on scalar matrices, as in (propE2). -/
theorem E₂_eq_norm_scalarMatrix_sq (t : ℝ) : E₂ (scalarMatrix t) = ‖scalarMatrix t‖ ^ 2 := by
  rw [E₂_scalarMatrix, norm_scalarMatrix_sq]

/-- The sum of the model quadratic forms on the cone blocks, as in (defQ). -/
noncomputable def Q₁ (l m : ℕ) : QuadraticForm ℝ (ConeBlocks l m) :=
  ∑ i : Fin m, (ConePairing.Q l).comp
    (PiLp.projₗ 2 (fun _ : Fin m => ConePairing.GradientSpace l) i)

/-- The sum of the minor quadratic forms on the marker blocks, as in (defQ). -/
noncomputable def Q₂ (m : ℕ) : QuadraticForm ℝ (MarkerBlocks m) :=
  ∑ i : Fin m, E₂.comp (PiLp.projₗ 2 (fun _ : Fin m => MarkerMatrix) i)

/-- The direct sum of the cone and marker forms, as in (defQ). -/
noncomputable def Q (l m : ℕ) : QuadraticForm ℝ (GradientBlocks l m) :=
  let e := (WithLp.linearEquiv 2 ℝ (ConeBlocks l m × MarkerBlocks m)).toLinearMap
  (Q₁ l m).comp ((LinearMap.fst ℝ (ConeBlocks l m) (MarkerBlocks m)).comp e) +
    (Q₂ m).comp ((LinearMap.snd ℝ (ConeBlocks l m) (MarkerBlocks m)).comp e)

theorem Q₁_apply (l m : ℕ) (Z : ConeBlocks l m) :
    Q₁ l m Z = ∑ i, ConePairing.Q l (Z i) := by
  simp only [Q₁, sum_apply, QuadraticMap.comp_apply, PiLp.projₗ_apply]

theorem Q₂_apply (m : ℕ) (M : MarkerBlocks m) :
    Q₂ m M = ∑ i, E₂ (M i) := by
  simp only [Q₂, sum_apply, QuadraticMap.comp_apply, PiLp.projₗ_apply]

theorem Q_apply (l m : ℕ) (X : GradientBlocks l m) :
    Q l m X = Q₁ l m X.fst + Q₂ m X.snd :=
  rfl

/-- The cone-block norm estimate of (normQ). -/
theorem abs_Q₁_le (l m : ℕ) (Z : ConeBlocks l m) :
    |Q₁ l m Z| ≤ (l : ℝ) * ‖Z‖ ^ 2 := by
  rw [Q₁_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun i _ => ConeComparison.abs_Q_le l (Z i))

/-- The marker-block norm estimate of (normQ). -/
theorem abs_Q₂_le (m : ℕ) (M : MarkerBlocks m) :
    |Q₂ m M| ≤ 2 * ‖M‖ ^ 2 := by
  rw [Q₂_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => abs_E₂_le (M i))

/-- The combined norm estimate of (normQ), with a bound independent of `m`. -/
theorem abs_Q_le {l : ℕ} (hl : 2 ≤ l) (m : ℕ) (X : GradientBlocks l m) :
    |Q l m X| ≤ (l : ℝ) * ‖X‖ ^ 2 := by
  rw [Q_apply, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  have hl' : 2 ≤ (l : ℝ) := by exact_mod_cast hl
  exact (abs_add_le ..).trans (add_le_add (abs_Q₁_le l m X.fst)
    ((abs_Q₂_le m X.snd).trans (mul_le_mul_of_nonneg_right hl' (sq_nonneg _))))

/-- The block-scalar marker map of (defI). -/
noncomputable def I (m : ℕ) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] MarkerBlocks m where
  toFun ξ := WithLp.toLp 2 fun i => scalarMatrix (ξ i)
  map_add' ξ ζ := by
    apply PiLp.ext
    intro i
    change scalarMatrix (ξ i + ζ i) = scalarMatrix (ξ i) + scalarMatrix (ζ i)
    rw [map_add]
  map_smul' c ξ := by
    apply PiLp.ext
    intro i
    change scalarMatrix (c • ξ i) = c • scalarMatrix (ξ i)
    rw [map_smul]

@[simp] theorem I_apply (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    I m ξ i = scalarMatrix (ξ i) :=
  rfl

theorem Q₂_I (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    Q₂ m (I m ξ) = 3 * ‖ξ‖ ^ 2 := by
  rw [Q₂_apply, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  simp only [I_apply, E₂_scalarMatrix]

theorem norm_I_sq (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖I m ξ‖ ^ 2 = 3 * ‖ξ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  simp only [I_apply, norm_scalarMatrix_sq]

/-- The quadratic form equals the squared norm on the image of the marker map, (defI). -/
theorem Q₂_I_eq_norm_sq (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    Q₂ m (I m ξ) = ‖I m ξ‖ ^ 2 := by
  rw [Q₂_I, norm_I_sq]

/-- The componentwise gauge map on the cone blocks. -/
noncomputable def blockH (l m : ℕ) (β : ℝ) (P : MarkerTarget m) : ConeBlocks l m :=
  WithLp.toLp 2 fun i => H l β (P i)

@[simp] theorem blockH_apply (l m : ℕ) (β : ℝ) (P : MarkerTarget m) (i : Fin m) :
    blockH l m β P i = H l β (P i) :=
  rfl

/-- The tuple with components `aᵢ • p`, denoted `a ⊗ p` in the source. -/
noncomputable def scalarBlocks {V : Type*} [SMul ℝ V]
    {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (p : V) : PiLp 2 (fun _ : Fin m => V) :=
  WithLp.toLp 2 fun i => a i • p

/-- The nonnegative factor rule of (propHH). -/
theorem blockH_scalarBlocks (l m : ℕ) (β : ℝ) (a : EuclideanSpace ℝ (Fin m))
    (ha : ∀ i, 0 ≤ a i) (p : Vec3) :
    blockH l m β (scalarBlocks a p) = scalarBlocks a (H l β p) := by
  apply PiLp.ext
  intro i
  exact H_smul l β (ha i) p

/-- The componentwise norm identity of (propHH). -/
theorem norm_blockH {l : ℕ} (hl : 1 ≤ l) (m : ℕ) (β : ℝ) (P : MarkerTarget m) :
    ‖blockH l m β P‖ = Real.sqrt (β ^ 2 + 2 * (l : ℝ)) * ‖P‖ := by
  have hn : 0 ≤ Real.sqrt (β ^ 2 + 2 * (l : ℝ)) * ‖P‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  simp only [blockH_apply, norm_H hl, mul_pow]

private theorem blockH_lipschitz (l m : ℕ) (β : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p q : Vec3, ‖H l β p - H l β q‖ ≤ c * ‖p - q‖) (P S : MarkerTarget m) :
    ‖blockH l m β P - blockH l m β S‖ ≤ c * ‖P - S‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [PiLp.sub_apply, blockH_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h (P i) (S i)) 2

private theorem Q₁_blockH_ge (l m : ℕ) (β c : ℝ)
    (h : ∀ p q : Vec3, ‖p - q‖ ^ 2 / c ≤ ConePairing.Q l (H l β p - H l β q))
    (P S : MarkerTarget m) :
    ‖P - S‖ ^ 2 / c ≤ Q₁ l m (blockH l m β P - blockH l m β S) := by
  rw [PiLp.norm_sq_eq_of_L2, div_eq_mul_inv, Finset.sum_mul, Q₁_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [PiLp.sub_apply, blockH_apply, div_eq_mul_inv] using h (P i) (S i)

/-- The cone comparison and Lipschitz bound of (propHH), with constants
independent of the number of blocks. -/
theorem exists_blockH_bounds {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c₀ cH : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧
      ∀ m : ℕ, ∀ P S : MarkerTarget m,
        ‖P - S‖ ^ 2 / c₀ ≤ Q₁ l m (blockH l m (1 - γ) P - blockH l m (1 - γ) S) ∧
        ‖blockH l m (1 - γ) P - blockH l m (1 - γ) S‖ ≤ cH * ‖P - S‖ := by
  obtain ⟨c₀, hc₀, hcone⟩ := ConeComparison.exists_cone_bound hl he hγ hγ₁ hchoice
  obtain ⟨cH, hcH, hLip, _⟩ := H_lipschitz_and_derivative_bound (l := l) (by omega) (1 - γ)
  refine ⟨c₀, cH, hc₀, hcH, ?_⟩
  intro m P S
  exact ⟨Q₁_blockH_ge l m (1 - γ) c₀ hcone P S,
    blockH_lipschitz l m (1 - γ) (zero_le_one.trans hcH) hLip P S⟩

end FatSingularSets.CellQuadratic
