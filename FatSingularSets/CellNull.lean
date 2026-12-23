module

public import FatSingularSets.CellQuadratic
public import FatSingularSets.NullLagrangian
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-!
# The cell quadratic form as a null Lagrangian

The block form (defQ) expressed in target columns and, in an orthonormal basis,
as a sum of two-by-two minors. This connects the comparison form of §4.1 to
the first-variation cancellation used in §8.
-/

namespace FatSingularSets.CellNull

open scoped BigOperators InnerProductSpace
open ModelMap CellQuadratic
open MeasureTheory Set

/-- The gradient considered as three columns in the cell target. -/
abbrev TargetColumns (l m : ℕ) := PiLp 2 (fun _ : Fin 3 => Target l m)

/-- Rearrange the three columns into the cone and marker blocks of (defQ). -/
noncomputable def pack {l m : ℕ} (X : TargetColumns l m) : GradientBlocks l m :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun k => WithLp.toLp 2 (fun i => (X i).fst k)),
      WithLp.toLp 2 (fun k => WithLp.toLp 2 (fun ij => ((X ij.2).snd k) ij.1)))

@[simp] theorem pack_cone_apply {l m : ℕ} (X : TargetColumns l m) (k : Fin m) (i : Fin 3) :
    (pack X).fst k i = (X i).fst k :=
  rfl

@[simp] theorem pack_marker_apply {l m : ℕ} (X : TargetColumns l m) (k : Fin m) (a i : Fin 3) :
    (pack X).snd k (a, i) = ((X i).snd k) a :=
  rfl

/-- Read the target-valued columns of the cone and marker blocks. -/
noncomputable def unpack {l m : ℕ} (Y : GradientBlocks l m) : TargetColumns l m :=
  WithLp.toLp 2 fun i =>
    WithLp.toLp 2
      (WithLp.toLp 2 (fun k => Y.fst k i),
        WithLp.toLp 2 (fun k => WithLp.toLp 2 (fun a => Y.snd k (a, i))))

@[simp] theorem pack_unpack {l m : ℕ} (Y : GradientBlocks l m) : pack (unpack Y) = Y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro k
    apply PiLp.ext
    intro i
    rfl
  · apply PiLp.ext
    intro k
    apply PiLp.ext
    intro ij
    rfl

@[simp] theorem unpack_pack {l m : ℕ} (X : TargetColumns l m) : unpack (pack X) = X := by
  apply PiLp.ext
  intro i
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro k
    rfl
  · apply PiLp.ext
    intro k
    apply PiLp.ext
    intro a
    rfl

/-- The block rearrangement preserves the squared Euclidean norm. -/
theorem norm_pack_sq {l m : ℕ} (X : TargetColumns l m) : ‖pack X‖ ^ 2 = ‖X‖ ^ 2 := by
  have hc (k : Fin m) : ‖(pack X).fst k‖ ^ 2 = ∑ j : Fin 3, ‖(X j).fst k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [pack_cone_apply]
  have hm (k : Fin m) : ‖(pack X).snd k‖ ^ 2 =
      ∑ j : Fin 3, ∑ a : Fin 3, (((X j).snd k) a) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp only [pack_marker_apply]
    exact Finset.sum_comm
  have hx (j : Fin 3) : ‖X j‖ ^ 2 =
      (∑ k : Fin m, ‖(X j).fst k‖ ^ 2) +
      (∑ k : Fin m, ∑ a : Fin 3, (((X j).snd k) a) ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [EuclideanSpace.real_norm_sq_eq]
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ (pack X).fst,
    PiLp.norm_sq_eq_of_L2 _ (pack X).snd, PiLp.norm_sq_eq_of_L2 _ X]
  simp only [hc, hm, hx, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun (k : Fin m) (j : Fin 3) => ‖(X j).fst k‖ ^ 2),
    Finset.sum_comm (f := fun (k : Fin m) (j : Fin 3) => ∑ a : Fin 3, (((X j).snd k) a) ^ 2)]

/-- The identification of the three target columns with the cell gradient blocks
is a linear isometry. -/
noncomputable def packEquiv (l m : ℕ) : TargetColumns l m ≃ₗᵢ[ℝ] GradientBlocks l m where
  toLinearEquiv :=
    { toFun := pack
      invFun := unpack
      left_inv := unpack_pack
      right_inv := pack_unpack
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' X := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_pack_sq X)

/-- The axial skew map realizing the principal minor in columns `i,j`. -/
noncomputable def markerSkew (i j : Fin 3) : Vec3 →ₗ[ℝ] Vec3 :=
  (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i).smulRight (EuclideanSpace.single j 1) -
    (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) j).smulRight (EuclideanSpace.single i 1)

theorem inner_markerSkew (i j : Fin 3) (u v : Vec3) :
    ⟪markerSkew i j u, v⟫_ℝ = u i * v j - u j * v i := by
  simp only [markerSkew, LinearMap.sub_apply, LinearMap.smulRight_apply, PiLp.projₗ_apply,
    inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

theorem markerSkew_skew (i j : Fin 3) (u v : Vec3) :
    ⟪markerSkew i j u, v⟫_ℝ = -⟪u, markerSkew i j v⟫_ℝ := by
  rw [real_inner_comm (markerSkew i j v) u, inner_markerSkew, inner_markerSkew]
  ring

/-- A cone map and a marker map acting componentwise on the cell target. -/
noncomputable def blockAction {l m : ℕ} (A : Sym3 l →ₗ[ℝ] Sym3 l) (B : Vec3 →ₗ[ℝ] Vec3) :
    Target l m →ₗ[ℝ] Target l m where
  toFun X := WithLp.toLp 2
    (WithLp.toLp 2 (fun k => A (X.fst k)), WithLp.toLp 2 (fun k => B (X.snd k)))
  map_add' X Y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro k
      exact map_add A _ _
    · apply PiLp.ext
      intro k
      exact map_add B _ _
  map_smul' c X := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro k
      exact map_smul A _ _
    · apply PiLp.ext
      intro k
      exact map_smul B _ _

theorem inner_blockAction {l m : ℕ} (A : Sym3 l →ₗ[ℝ] Sym3 l) (B : Vec3 →ₗ[ℝ] Vec3)
    (u v : Target l m) :
    ⟪blockAction A B u, v⟫_ℝ =
      (∑ k, ⟪A (u.fst k), v.fst k⟫_ℝ) + ∑ k, ⟪B (u.snd k), v.snd k⟫_ℝ :=
  rfl

theorem blockAction_skew {l m : ℕ} (A : Sym3 l →ₗ[ℝ] Sym3 l) (B : Vec3 →ₗ[ℝ] Vec3)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ) (hB : ∀ u v, ⟪B u, v⟫_ℝ = -⟪u, B v⟫_ℝ)
    (u v : Target l m) :
    ⟪blockAction A B u, v⟫_ℝ = -⟪u, blockAction A B v⟫_ℝ := by
  have hA' (k : Fin m) : ⟪A (u.fst k), v.fst k⟫_ℝ = -⟪A (v.fst k), u.fst k⟫_ℝ := by
    rw [hA, real_inner_comm]
  have hB' (k : Fin m) : ⟪B (u.snd k), v.snd k⟫_ℝ = -⟪B (v.snd k), u.snd k⟫_ℝ := by
    rw [hB, real_inner_comm]
  rw [real_inner_comm (blockAction A B v) u, inner_blockAction, inner_blockAction]
  simp only [hA', hB', Finset.sum_neg_distrib]
  ring

/-- The skew map associated to columns zero and one of the cell gradient. -/
noncomputable def J01 (l m : ℕ) : Target l m →ₗ[ℝ] Target l m :=
  blockAction (Tensor3.crossLift 2) (markerSkew 0 1)

/-- The skew map associated to columns zero and two of the cell gradient. -/
noncomputable def J02 (l m : ℕ) : Target l m →ₗ[ℝ] Target l m :=
  blockAction (-Tensor3.crossLift 1) (markerSkew 0 2)

/-- The skew map associated to columns one and two of the cell gradient. -/
noncomputable def J12 (l m : ℕ) : Target l m →ₗ[ℝ] Target l m :=
  blockAction (Tensor3.crossLift 0) (markerSkew 1 2)

theorem J01_skew (l m : ℕ) (u v : Target l m) :
    ⟪J01 l m u, v⟫_ℝ = -⟪u, J01 l m v⟫_ℝ :=
  blockAction_skew _ _ (Tensor3.crossLift_skew 2) (markerSkew_skew 0 1) u v

theorem J02_skew (l m : ℕ) (u v : Target l m) :
    ⟪J02 l m u, v⟫_ℝ = -⟪u, J02 l m v⟫_ℝ := by
  apply blockAction_skew _ _ _ (markerSkew_skew 0 2)
  intro x y
  simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, Tensor3.crossLift_skew, neg_neg]

theorem J12_skew (l m : ℕ) (u v : Target l m) :
    ⟪J12 l m u, v⟫_ℝ = -⟪u, J12 l m v⟫_ℝ :=
  blockAction_skew _ _ (Tensor3.crossLift_skew 0) (markerSkew_skew 1 2) u v

/-- The combined cell form is a quadratic null Lagrangian in the sense of (nullform). -/
theorem Q_pack_eq (l m : ℕ) (X : TargetColumns l m) :
    CellQuadratic.Q l m (pack X) =
      ⟪J01 l m (X 0), X 1⟫_ℝ + ⟪J02 l m (X 0), X 2⟫_ℝ + ⟪J12 l m (X 1), X 2⟫_ℝ := by
  rw [CellQuadratic.Q_apply, Q₁_apply, Q₂_apply]
  have h (k : Fin m) :
      -⟪Tensor3.crossLift 1 ((X 0).fst k), (X 2).fst k⟫_ℝ =
        ⟪Tensor3.crossLift 1 ((X 2).fst k), (X 0).fst k⟫_ℝ := by
    rw [Tensor3.crossLift_skew, neg_neg, real_inner_comm]
  have hm (i j : Fin 3) : (∑ k : Fin m, ((X j).snd k) i * ((X i).snd k) j) =
      ∑ k : Fin m, ((X i).snd k) j * ((X j).snd k) i :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp only [J01, J02, J12, inner_blockAction, inner_markerSkew, LinearMap.neg_apply, inner_neg_left,
    h, ConePairing.Q_apply, E₂_apply, pack_cone_apply, pack_marker_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hm 0 1, hm 0 2, hm 1 2]
  ring

/-- The Euclidean coordinate vector of a single matrix column. -/
noncomputable def matrixColumn {N : ℕ} (Z : GradientMatrix N 3) (i : Fin 3) : Euclidean N :=
  WithLp.toLp 2 fun a => Z (a, i)

/-- The target columns of a gradient matrix in an orthonormal basis. -/
noncomputable def coordinateColumns {l m N : ℕ} (B : OrthonormalBasis (Fin N) ℝ (Target l m))
    (Z : GradientMatrix N 3) : TargetColumns l m :=
  WithLp.toLp 2 fun i => B.repr.symm (matrixColumn Z i)

theorem norm_coordinateColumns_sq {l m N : ℕ} (B : OrthonormalBasis (Fin N) ℝ (Target l m))
    (Z : GradientMatrix N 3) : ‖coordinateColumns B Z‖ ^ 2 = ‖Z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [coordinateColumns, PiLp.toLp_apply, LinearIsometryEquiv.norm_map,
    EuclideanSpace.real_norm_sq_eq, matrixColumn]
  rw [Finset.sum_comm (f := fun (i : Fin 3) (a : Fin N) => Z (a, i) ^ 2),
    ← Fintype.sum_prod_type']

/-- The basis change for a linear gradient produces its actual target-valued columns. -/
theorem coordinateColumns_gradientMatrix {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (Target l m)) (D : Vec3 →L[ℝ] Target l m) :
    coordinateColumns B (gradientMatrix (B.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp D)) =
      WithLp.toLp 2 (fun i : Fin 3 => D (EuclideanSpace.single i (1 : ℝ))) := by
  apply PiLp.ext
  intro i
  have hc : matrixColumn
      (gradientMatrix (B.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp D)) i =
        B.repr (D (EuclideanSpace.single i (1 : ℝ))) := by
    apply PiLp.ext
    intro a
    rfl
  change B.repr.symm (matrixColumn _ i) = _
  rw [hc, LinearIsometryEquiv.symm_apply_apply]

/-- Dimension of the replacement target before adding the final three readout components. -/
theorem finrank_target (l m : ℕ) :
    Module.finrank ℝ (Target l m) = m * ((l + 2).choose 2 + 3) := by
  have hcone : Module.finrank ℝ (ConeTarget l m) = m * (l + 2).choose 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin m → Sym3 l)).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Tensor3.finrank_symmetric]
    simp only [Nat.cast_id]
  have hmarker : Module.finrank ℝ (MarkerTarget m) = m * 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin m → Vec3)).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      finrank_euclideanSpace_fin]
    simp only [Nat.cast_id]
  rw [(WithLp.linearEquiv 2 ℝ (ConeTarget l m × MarkerTarget m)).finrank_eq,
    Module.finrank_prod, hcone, hmarker, mul_add]

/-- The cell form transported to the matrix carrier by an orthonormal basis. -/
noncomputable def coordinateQ {l m N : ℕ} (B : OrthonormalBasis (Fin N) ℝ (Target l m))
    (Z : GradientMatrix N 3) : ℝ :=
  CellQuadratic.Q l m (pack (coordinateColumns B Z))

/-- The cell comparison form has the same bound after identifying the target
with Euclidean space by an orthonormal basis. -/
theorem abs_coordinateQ_le {l m N : ℕ} (hl : 2 ≤ l)
    (B : OrthonormalBasis (Fin N) ℝ (Target l m)) (Z : GradientMatrix N 3) :
    |coordinateQ B Z| ≤ (l : ℝ) * ‖Z‖ ^ 2 := by
  have h := CellQuadratic.abs_Q_le hl m (pack (coordinateColumns B Z))
  rw [norm_pack_sq, norm_coordinateColumns_sq] at h
  exact h

private theorem inner_skew_minor_sum {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {N : ℕ} (B : OrthonormalBasis (Fin N) ℝ T) (A : T →ₗ[ℝ] T)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ) (Z : GradientMatrix N 3) (i j : Fin 3) :
    ⟪A (B.repr.symm (matrixColumn Z i)), B.repr.symm (matrixColumn Z j)⟫_ℝ =
      ∑ a, ∑ b, (⟪A (B a), B b⟫_ℝ / 2) * twoByTwoMinor a b i j Z := by
  let d := fun a b => ⟪A (B a), B b⟫_ℝ
  have hd (a b) : d b a = -d a b := by
    dsimp only [d]
    rw [hA, real_inner_comm]
  have hswap :
      (∑ a, ∑ b, Z (a, j) * (Z (b, i) * d a b)) =
        -(∑ a, ∑ b, Z (a, i) * (Z (b, j) * d a b)) := by
    rw [Finset.sum_comm (f := fun a b => Z (a, j) * (Z (b, i) * d a b))]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hd]
    ring
  rw [← B.sum_repr_symm (matrixColumn Z i), ← B.sum_repr_symm (matrixColumn Z j)]
  simp only [matrixColumn, map_sum, sum_inner, inner_sum, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  change ∑ b, ∑ a, Z (b, j) * (Z (a, i) * d a b) = _
  rw [Finset.sum_comm (f := fun b a => Z (b, j) * (Z (a, i) * d a b))]
  calc
    _ = ∑ a, ∑ b, Z (a, i) * (Z (b, j) * d a b) := by
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
    _ = ((∑ a, ∑ b, Z (a, i) * (Z (b, j) * d a b)) -
        (∑ a, ∑ b, Z (a, j) * (Z (b, i) * d a b))) / 2 := by
      rw [hswap]
      ring
    _ = _ := by
      simp only [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [d, twoByTwoMinor]
      ring

/-- The three pairs of columns in upper-triangular order. -/
def minorColumns : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 2)]

/-- The skew maps in upper-triangular column-pair order. -/
noncomputable def skewMap (l m : ℕ) : Fin 3 → (Target l m →ₗ[ℝ] Target l m) :=
  ![J01 l m, J02 l m, J12 l m]

/-- Matrix coefficient of the skew map attached to the indicated pair of columns.
The factor one half permits summation over all ordered row pairs. -/
noncomputable def minorCoefficient {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (Target l m))
    (t : Fin 3 × (Fin N × Fin N)) : ℝ :=
  ⟪skewMap l m t.1 (B t.2.1), B t.2.2⟫_ℝ / 2

/-- In orthonormal coordinates the cell form is a finite linear combination of minors. -/
theorem coordinateQ_eq_minor_sum {l m N : ℕ} (B : OrthonormalBasis (Fin N) ℝ (Target l m))
    (Z : GradientMatrix N 3) :
    coordinateQ B Z = ∑ t : Fin 3 × (Fin N × Fin N),
      minorCoefficient B t * twoByTwoMinor t.2.1 t.2.2 (minorColumns t.1).1 (minorColumns t.1).2 Z := by
  rw [coordinateQ, Q_pack_eq, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [coordinateColumns, minorCoefficient, minorColumns, skewMap, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fintype.sum_prod_type]
  rw [inner_skew_minor_sum B (J01 l m) (J01_skew l m),
    inner_skew_minor_sum B (J02 l m) (J02_skew l m),
    inner_skew_minor_sum B (J12 l m) (J12_skew l m)]

/-- The first variation of the cell quadratic form along a weak gradient
is integrable and cancels against every smooth compactly supported test. -/
theorem integral_fderiv_coordinateQ_eq_zero {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (Target l m)) {Ω : Set (Euclidean 3)}
    {u φ : Euclidean 3 → Euclidean N} {G : Euclidean 3 → Euclidean 3 →L[ℝ] Euclidean N}
    (hu : HasWeakFDerivOn Ω u G) (hφ : SmoothCompactlySupportedIn Ω φ) :
    let v := fun x => fderiv ℝ (coordinateQ B) (gradientMatrix (G x))
      (gradientMatrix (fderiv ℝ φ x))
    IntegrableOn v Ω ∧ (∫ x in Ω, v x) = 0 := by
  have hq : coordinateQ B = fun Z => ∑ t : Fin 3 × (Fin N × Fin N),
      minorCoefficient B t * twoByTwoMinor t.2.1 t.2.2 (minorColumns t.1).1 (minorColumns t.1).2 Z :=
    funext (coordinateQ_eq_minor_sum B)
  rw [hq]
  exact integral_fderiv_minor_sum_eq_zero (n := 3) (N := N) (ι := Fin 3 × (Fin N × Fin N))
    (fun t => t.2.1) (fun t => t.2.2) (fun t => (minorColumns t.1).1)
    (fun t => (minorColumns t.1).2) (minorCoefficient B) hu hφ

end FatSingularSets.CellNull
