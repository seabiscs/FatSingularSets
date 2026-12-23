module

public import FatSingularSets.LiftedGradient
public import FatSingularSets.LocalStationarity
public import FatSingularSets.NullStationarity

@[expose] public section

/-!
# Orthonormal coordinates of the lifted gradient

The lifted gradient blocks are a rearrangement of the three target-valued
columns. An orthonormal basis of the lifted target gives their ordinary
matrix coordinates and writes the lifted quadratic form as a sum of minors.
-/

open scoped BigOperators ENNReal InnerProductSpace Topology
open Filter MeasureTheory Metric Set

namespace FatSingularSets

open CellQuadratic (Target GradientBlocks MarkerMatrix E₂)
open CellNull (TargetColumns pack unpack matrixColumn)
open ModelMap (Vec3)

/-- The three columns in the lifted target. -/
abbrev LiftedTargetColumns (l m : ℕ) := PiLp 2 (fun _ : Fin 3 => LiftedTarget l m)

noncomputable def cellColumns {l m : ℕ} (X : LiftedTargetColumns l m) : TargetColumns l m :=
  WithLp.toLp 2 fun j => (X j).fst

noncomputable def readoutColumns {l m : ℕ} (X : LiftedTargetColumns l m) : MarkerMatrix :=
  WithLp.toLp 2 fun ij => (X ij.2).snd ij.1

/-- The lifted gradient blocks formed from the target-valued columns. -/
noncomputable def packLifted {l m : ℕ} (X : LiftedTargetColumns l m) :
    LiftedGradientSpace (GradientBlocks l m) :=
  WithLp.toLp 2 (pack (cellColumns X), readoutColumns X)

/-- Recover the three lifted target-valued columns from the gradient blocks. -/
noncomputable def unpackLifted {l m : ℕ} (X : LiftedGradientSpace (GradientBlocks l m)) :
    LiftedTargetColumns l m :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 ((unpack X.fst) j, matrixColumn X.snd j)

@[simp] theorem packLifted_unpackLifted {l m : ℕ} (X : LiftedGradientSpace (GradientBlocks l m)) :
    packLifted (unpackLifted X) = X := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change pack (cellColumns (unpackLifted X)) = X.fst
    have h : cellColumns (unpackLifted X) = unpack X.fst := PiLp.ext fun _ => rfl
    rw [h, CellNull.pack_unpack]
  · apply PiLp.ext
    intro ij
    rfl

@[simp] theorem unpackLifted_packLifted {l m : ℕ} (X : LiftedTargetColumns l m) :
    unpackLifted (packLifted X) = X := by
  apply PiLp.ext
  intro j
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (unpack (pack (cellColumns X))) j = (X j).fst
    rw [CellNull.unpack_pack]
    rfl
  · apply PiLp.ext
    intro i
    rfl

private theorem norm_readoutColumns_sq {l m : ℕ} (X : LiftedTargetColumns l m) :
    ‖readoutColumns X‖ ^ 2 = ∑ j : Fin 3, ‖(X j).snd‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [readoutColumns, PiLp.toLp_apply, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

/-- The packing is a Euclidean isometry. -/
theorem norm_packLifted_sq {l m : ℕ} (X : LiftedTargetColumns l m) :
    ‖packLifted X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖pack (cellColumns X)‖ ^ 2 + ‖readoutColumns X‖ ^ 2 = ‖X‖ ^ 2
  rw [CellNull.norm_pack_sq, norm_readoutColumns_sq, PiLp.norm_sq_eq_of_L2 _ (cellColumns X),
    PiLp.norm_sq_eq_of_L2 _ X]
  simp only [cellColumns, PiLp.toLp_apply, WithLp.prod_norm_sq_eq_of_L2, Finset.sum_add_distrib]

/-- Rearranging the three lifted columns is a linear isometric equivalence. -/
noncomputable def packLiftedEquiv (l m : ℕ) :
    LiftedTargetColumns l m ≃ₗᵢ[ℝ] LiftedGradientSpace (GradientBlocks l m) where
  toLinearEquiv :=
    { toFun := packLifted
      invFun := unpackLifted
      left_inv := unpackLifted_packLifted
      right_inv := packLifted_unpackLifted
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' X := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_packLifted_sq X)

/-- Read the three lifted target columns of an ordinary gradient matrix in
an orthonormal basis of the lifted target. -/
noncomputable def coordinateLiftedColumns {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) :
    GradientMatrix N 3 ≃ₗᵢ[ℝ] LiftedTargetColumns l m where
  toLinearEquiv :=
    { toFun := fun Z => WithLp.toLp 2 (fun j => B.repr.symm (matrixColumn Z j))
      invFun := fun X => WithLp.toLp 2 (fun ij => B.repr (X ij.2) ij.1)
      left_inv := by
        intro Z
        apply PiLp.ext
        rintro ⟨i, j⟩
        change B.repr (B.repr.symm (matrixColumn Z j)) i = Z (i, j)
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      right_inv := by
        intro X
        apply PiLp.ext
        intro j
        change B.repr.symm (B.repr (X j)) = X j
        exact LinearIsometryEquiv.symm_apply_apply B.repr (X j)
      map_add' := by
        intro X Y
        apply PiLp.ext
        intro j
        change B.repr.symm (matrixColumn X j + matrixColumn Y j) = _
        exact map_add B.repr.symm (matrixColumn X j) (matrixColumn Y j)
      map_smul' := by
        intro c X
        apply PiLp.ext
        intro j
        change B.repr.symm (c • matrixColumn X j) = _
        exact map_smul B.repr.symm c (matrixColumn X j) }
  norm_map' Z := by
    change ‖(WithLp.toLp 2 (fun j => B.repr.symm (matrixColumn Z j)) : LiftedTargetColumns l m)‖ = ‖Z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq,
      matrixColumn]
    rw [Finset.sum_comm (f := fun (i : Fin 3) (a : Fin N) => Z (a, i) ^ 2), ← Fintype.sum_prod_type']

/-- The isometry between the lifted blocks and the Frobenius matrix carrier. -/
noncomputable def liftedGradientCoordinates {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) :
    LiftedGradientSpace (GradientBlocks l m) ≃ₗᵢ[ℝ] GradientMatrix N 3 :=
  (packLiftedEquiv l m).symm.trans (coordinateLiftedColumns B).symm

/-- A canonical choice of orthonormal basis with the target dimension in
(laenne). -/
noncomputable def liftedOrthonormalBasis (l m : ℕ) :
    OrthonormalBasis (Fin (m * ((l + 2).choose 2 + 3) + 3)) ℝ (LiftedTarget l m) :=
  (stdOrthonormalBasis ℝ (LiftedTarget l m)).reindex (finCongr (finrank_liftedTarget l m))

/-- The coordinate isometry sends a packed differential to the ordinary
matrix of its derivative in the orthonormal target basis. -/
theorem liftedGradientCoordinates_liftedGradientBlocks {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) (D : Vec3 →L[ℝ] LiftedTarget l m) :
    liftedGradientCoordinates B (liftedGradientBlocks D) =
      gradientMatrix (B.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp D) := by
  let cols : LiftedTargetColumns l m := WithLp.toLp 2 fun j => D (EuclideanSpace.single j 1)
  have hD : liftedGradientBlocks D = packLifted cols := rfl
  have hcols : coordinateLiftedColumns B
      (gradientMatrix (B.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp D)) = cols := by
    apply PiLp.ext
    intro j
    change B.repr.symm (B.repr (D (EuclideanSpace.single j 1))) = _
    exact LinearIsometryEquiv.symm_apply_apply B.repr _
  rw [hD, ← hcols]
  change (coordinateLiftedColumns B).symm
    ((packLiftedEquiv l m).symm ((packLiftedEquiv l m) _)) = _
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]


open CellNull (J01 J02 J12 markerSkew minorColumns)

noncomputable def liftedSkewAction {l m : ℕ}
    (A : Target l m →ₗ[ℝ] Target l m) (B : Vec3 →ₗ[ℝ] Vec3) :
    LiftedTarget l m →ₗ[ℝ] LiftedTarget l m :=
  let e := WithLp.linearEquiv 2 ℝ (Target l m × Vec3)
  e.symm.toLinearMap.comp ((A.prodMap B).comp e.toLinearMap)

private theorem inner_liftedSkewAction {l m : ℕ}
    (A : Target l m →ₗ[ℝ] Target l m) (B : Vec3 →ₗ[ℝ] Vec3) (x y : LiftedTarget l m) :
    ⟪liftedSkewAction A B x, y⟫_ℝ = ⟪A x.fst, y.fst⟫_ℝ + ⟪B x.snd, y.snd⟫_ℝ := rfl

private theorem liftedSkewAction_skew {l m : ℕ}
    (A : Target l m →ₗ[ℝ] Target l m) (B : Vec3 →ₗ[ℝ] Vec3)
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ)
    (hB : ∀ x y, ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ) (x y : LiftedTarget l m) :
    ⟪liftedSkewAction A B x, y⟫_ℝ = -⟪x, liftedSkewAction A B y⟫_ℝ := by
  rw [real_inner_comm (liftedSkewAction A B y) x, inner_liftedSkewAction, inner_liftedSkewAction,
    hA x.fst y.fst, hB x.snd y.snd, real_inner_comm (A y.fst) x.fst,
    real_inner_comm (B y.snd) x.snd, neg_add]

noncomputable def liftedSkewMap (l m : ℕ) (j : Fin 3) :
    LiftedTarget l m →ₗ[ℝ] LiftedTarget l m :=
  liftedSkewAction (![J01 l m, J02 l m, J12 l m] j)
    (-markerSkew (minorColumns j).1 (minorColumns j).2)

private theorem liftedSkewMap_skew (l m : ℕ) (j : Fin 3) (x y : LiftedTarget l m) :
    ⟪liftedSkewMap l m j x, y⟫_ℝ = -⟪x, liftedSkewMap l m j y⟫_ℝ := by
  apply liftedSkewAction_skew
  · intro u v
    fin_cases j
    · exact CellNull.J01_skew l m u v
    · exact CellNull.J02_skew l m u v
    · exact CellNull.J12_skew l m u v
  · intro u v
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, neg_neg,
      CellNull.markerSkew_skew]

/-- The lifted quadratic form in target columns, including the negative
principal minors of the three readout components. -/
theorem liftedQ_packLifted_eq (l m : ℕ) (X : LiftedTargetColumns l m) :
    liftedQ l m (packLifted X) = ∑ j : Fin 3,
      ⟪liftedSkewMap l m j (X (minorColumns j).1), X (minorColumns j).2⟫_ℝ := by
  rw [liftedQ_apply]
  change CellQuadratic.Q l m (pack (cellColumns X)) - E₂ (readoutColumns X) = _
  rw [CellNull.Q_pack_eq, CellQuadratic.E₂_apply, Fin.sum_univ_three]
  simp only [liftedSkewMap, minorColumns, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inner_liftedSkewAction,
    LinearMap.neg_apply, inner_neg_left, CellNull.inner_markerSkew, cellColumns,
    readoutColumns, PiLp.toLp_apply]
  ring

/-- The lifted null Lagrangian transported to the Frobenius carrier. -/
noncomputable def coordinateLiftedQ {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) : QuadraticForm ℝ (GradientMatrix N 3) :=
  (liftedQ l m).comp (liftedGradientCoordinates B).symm.toLinearEquiv.toLinearMap

/-- The lifted quadratic form has the same norm bound in matrix coordinates. -/
theorem abs_coordinateLiftedQ_le {l m N : ℕ} (hl : 2 ≤ l)
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) (Z : GradientMatrix N 3) :
    |coordinateLiftedQ B Z| ≤ (l : ℝ) * ‖Z‖ ^ 2 := by
  simpa only [coordinateLiftedQ, QuadraticMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.norm_map] using
    abs_liftedQ_le hl ((liftedGradientCoordinates B).symm Z)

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

/-- The coefficient of a two-by-two minor of the lifted quadratic form.
The row pairs are ordered, so the coefficient includes a factor `1/2`. -/
noncomputable def liftedMinorCoefficient {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) (t : Fin 3 × (Fin N × Fin N)) : ℝ :=
  ⟪liftedSkewMap l m t.1 (B t.2.1), B t.2.2⟫_ℝ / 2

/-- In any orthonormal basis the complete lifted quadratic form is a finite
linear combination of two-by-two minors. -/
theorem coordinateLiftedQ_eq_minor_sum {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) (Z : GradientMatrix N 3) :
    coordinateLiftedQ B Z = ∑ t : Fin 3 × (Fin N × Fin N),
      liftedMinorCoefficient B t * twoByTwoMinor t.2.1 t.2.2 (minorColumns t.1).1 (minorColumns t.1).2 Z := by
  change liftedQ l m (packLifted (coordinateLiftedColumns B Z)) = _
  rw [liftedQ_packLifted_eq]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  exact inner_skew_minor_sum B (liftedSkewMap l m j) (liftedSkewMap_skew l m j) Z
    (minorColumns j).1 (minorColumns j).2

/-- The first variation of the lifted quadratic form cancels against every
smooth compactly supported test along a weak gradient. -/
theorem integral_fderiv_coordinateLiftedQ_eq_zero {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) {Ω : Set (Euclidean 3)}
    {u φ : Euclidean 3 → Euclidean N} {G : Euclidean 3 → Euclidean 3 →L[ℝ] Euclidean N}
    (hu : HasWeakFDerivOn Ω u G) (hφ : SmoothCompactlySupportedIn Ω φ) :
    let v := fun x => fderiv ℝ (coordinateLiftedQ B) (gradientMatrix (G x))
      (gradientMatrix (fderiv ℝ φ x))
    IntegrableOn v Ω ∧ (∫ x in Ω, v x) = 0 := by
  have hq : (coordinateLiftedQ B : GradientMatrix N 3 → ℝ) = fun Z => ∑ t : Fin 3 × (Fin N × Fin N),
      liftedMinorCoefficient B t * twoByTwoMinor t.2.1 t.2.2 (minorColumns t.1).1 (minorColumns t.1).2 Z :=
    funext (coordinateLiftedQ_eq_minor_sum B)
  rw [hq]
  exact integral_fderiv_minor_sum_eq_zero (n := 3) (N := N) (ι := Fin 3 × (Fin N × Fin N))
    (fun t => t.2.1) (fun t => t.2.2) (fun t => (minorColumns t.1).1)
    (fun t => (minorColumns t.1).2) (liftedMinorCoefficient B) hu hφ


/-- The extension integrand pulled back to ordinary matrix coordinates. -/
noncomputable def coordinateContactIntegrand {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m))
    (G : LiftedGradientSpace (GradientBlocks l m) → ℝ) : GradientMatrix N 3 → ℝ :=
  G ∘ (liftedGradientCoordinates B).symm

/-- The coordinate contact integrand retains the exact Hessian constants and
the value and derivative of the contact quadratic form. -/
theorem coordinateContactIntegrand_spec {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) {ν L : ℝ}
    {G : LiftedGradientSpace (GradientBlocks l m) → ℝ} (hν : 0 < ν) (hνL : ν ≤ L)
    (hG : ContDiff ℝ (↑(⊤ : ℕ∞)) G)
    (hess : ∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
      fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2)
    {J : Set (LiftedGradientSpace (GradientBlocks l m))}
    (hcontact : ∀ x ∈ J, G x = liftedQ l m x ∧ fderiv ℝ G x = fderiv ℝ (liftedQ l m) x) :
    IsUniformlyConvexIntegrand ν L (coordinateContactIntegrand B G) ∧
      ∀ X ∈ liftedGradientCoordinates B '' J,
        coordinateContactIntegrand B G X = coordinateLiftedQ B X ∧
        fderiv ℝ (coordinateContactIntegrand B G) X = fderiv ℝ (coordinateLiftedQ B) X := by
  let E := LiftedGradientSpace (GradientBlocks l m)
  let _ : InnerProductSpace ℝ (GradientBlocks l m) := inferInstance
  let _ : InnerProductSpace ℝ E := WithLp.instProdInnerProductSpace
  let _ : NormedSpace ℝ E := inferInstance
  let e := liftedGradientCoordinates B
  let A := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P := liftedQ l m
  have hP : ContDiff ℝ (↑(⊤ : ℕ∞)) P := contDiff_quadraticForm (V := E) P
  have hG₂ : ContDiff ℝ 2 G := hG.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  constructor
  · change IsUniformlyConvexIntegrand ν L (G ∘ A)
    refine ⟨hν, hνL, hG.comp A.contDiff, ?_⟩
    intro x v
    rw [A.iteratedFDeriv_comp_right hG₂ x le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
    have hb := hess (A x) (A v)
    change ν * ‖e.symm v‖ ^ 2 ≤ _ ∧ _ ≤ L * ‖e.symm v‖ ^ 2 at hb
    simpa only [LinearIsometryEquiv.norm_map] using hb
  · rintro _ ⟨x, hx, rfl⟩
    change (G ∘ A) (e x) = (P ∘ A) (e x) ∧
      fderiv ℝ (G ∘ A) (e x) = fderiv ℝ (P ∘ A) (e x)
    have he : A (e x) = x := e.symm_apply_apply x
    have hDG := ((hG.differentiable (by simp) (A (e x))).hasFDerivAt.comp
      (e x) A.hasFDerivAt).fderiv
    have hDP := ((hP.differentiable (by simp) (A (e x))).hasFDerivAt.comp
      (e x) A.hasFDerivAt).fderiv
    constructor
    · change G (A (e x)) = P (A (e x))
      rw [he]
      exact (hcontact x hx).1
    · rw [hDG, hDP, he]
      exact congrArg (fun D : E →L[ℝ] ℝ => D.comp A) (hcontact x hx).2

/-- The lifted map in an orthonormal basis of its target. -/
noncomputable def coordinateLiftedMap {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) (U : Vec3 → Target l m) :
    Vec3 → Euclidean N := B.repr ∘ liftedMap U

/-- The weak gradient of the coordinate lifted map belongs almost everywhere
to the matrix contact set, provided the excluded set is null. -/
theorem ae_gradientMatrix_mem_coordinateLiftedImage {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m))
    {U : Vec3 → Target l m} {C Ω : Set Vec3} (hC : IsClosed C) (hCnull : volume C = 0)
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ)
    {H : Vec3 → Vec3 →L[ℝ] Euclidean N} (hH : HasWeakFDerivOn Ω (coordinateLiftedMap B U) H) :
    ∀ᵐ x ∂volume.restrict Ω,
      gradientMatrix (H x) ∈ liftedGradientCoordinates B '' liftedGradientImage U C := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (LiftedTarget l m) := inferInstance
  let A := B.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hLift : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (liftedMap U) Cᶜ :=
    WithLp.contDiff_toLp.comp_contDiffOn (hU.prodMk (contDiff_readoutPolynomial.contDiffOn))
  have huv : ContDiffOn ℝ 1 (coordinateLiftedMap B U) (Ω ∩ Cᶜ) :=
    (A.contDiff.comp_contDiffOn hLift).of_le (by simp) |>.mono inter_subset_right
  have hopen := hΩ.inter hC.isOpen_compl
  have hAE := hH.ae_eq_fderiv_on hopen inter_subset_left huv
  have hnot : ∀ᵐ x ∂(volume : Measure Vec3), x ∈ Cᶜ := by
    apply (mem_ae_iff (s := Cᶜ)).mpr
    rw [compl_compl]
    exact hCnull
  have hΩdiff : (Ω ∩ Cᶜ : Set Vec3) =ᵐ[volume] Ω := by
    change ∀ᵐ x ∂(volume : Measure Vec3), (x ∈ Ω ∩ Cᶜ) = (x ∈ Ω)
    filter_upwards [hnot] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  rw [← Measure.restrict_congr_set hΩdiff]
  filter_upwards [hAE, ae_restrict_mem hopen.measurableSet] with x hx hxΩ
  have hxD := ((hLift.contDiffAt (hC.isOpen_compl.mem_nhds hxΩ.2)).differentiableAt
    (by simp)).hasFDerivAt
  have hD : fderiv ℝ (coordinateLiftedMap B U) x = A.comp (fderiv ℝ (liftedMap U) x) :=
    (A.hasFDerivAt.comp x hxD).fderiv
  rw [hx, hD, ← liftedGradientCoordinates_liftedGradientBlocks B]
  exact mem_image_of_mem _ (mem_image_of_mem _ hxΩ.2)

/-- Stationarity of the coordinate contact integrand for smooth compactly
supported tests along the weak gradient of the actual lifted map. -/
theorem integral_fderiv_coordinateContactIntegrand_eq_zero {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m))
    {U : Vec3 → Target l m} {C Ω : Set Vec3} (hC : IsClosed C) (hCnull : volume C = 0)
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ)
    {H : Vec3 → Vec3 →L[ℝ] Euclidean N} (hH : HasWeakFDerivOn Ω (coordinateLiftedMap B U) H)
    {F : GradientMatrix N 3 → ℝ}
    (hcontact : ∀ Z ∈ liftedGradientCoordinates B '' liftedGradientImage U C,
      fderiv ℝ F Z = fderiv ℝ (coordinateLiftedQ B) Z)
    {φ : Vec3 → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ) :
    let v := fun x => fderiv ℝ F (gradientMatrix (H x)) (gradientMatrix (fderiv ℝ φ x))
    IntegrableOn v Ω ∧ (∫ x in Ω, v x) = 0 := by
  let q := fun x => fderiv ℝ (coordinateLiftedQ B) (gradientMatrix (H x))
    (gradientMatrix (fderiv ℝ φ x))
  let v := fun x => fderiv ℝ F (gradientMatrix (H x)) (gradientMatrix (fderiv ℝ φ x))
  have heq : v =ᵐ[volume.restrict Ω] q := by
    filter_upwards [ae_gradientMatrix_mem_coordinateLiftedImage B hC hCnull hΩ hU hH] with x hx
    dsimp only [v, q]
    rw [hcontact _ hx]
  obtain ⟨hint, hzero⟩ := integral_fderiv_coordinateLiftedQ_eq_zero B hH hφ
  exact ⟨hint.congr heq.symm, (integral_congr_ae heq).trans hzero⟩


/-- The normalized contact integrand makes the coordinate lift the unique
Dirichlet minimizer in three dimensions. -/
theorem unique_dirichlet_minimizer_normalized_coordinateContact {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m))
    {U : Vec3 → Target l m} {C Ω : Set Vec3} (hC : IsClosed C) (hCnull : volume C = 0)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ)
    {H : Vec3 → Vec3 →L[ℝ] Euclidean N}
    (hH : HasW1pGradient 2 Ω (coordinateLiftedMap B U) H)
    {F : GradientMatrix N 3 → ℝ} {ν L : ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hcontact : ∀ Z ∈ liftedGradientCoordinates B '' liftedGradientImage U C,
      fderiv ℝ F Z = fderiv ℝ (coordinateLiftedQ B) Z) :
    let F₀ := recenterIntegrand F 0
    IsUniformlyConvexIntegrand ν L F₀ ∧ F₀ 0 = 0 ∧ fderiv ℝ F₀ 0 = 0 ∧
      IsUniqueDirichletMinimizer F₀ Ω (coordinateLiftedMap B U) H := by
  obtain ⟨hF₀, hzero, hder⟩ := hF.recenter 0
  refine ⟨hF₀, hzero, hder, ?_⟩
  refine unique_dirichlet_minimizer_of_minor_contact (n := 3) (N := N) (ι := Fin 3 × (Fin N × Fin N))
    le_rfl (fun t => t.2.1) (fun t => t.2.2) (fun t => (minorColumns t.1).1)
    (fun t => (minorColumns t.1).2) (liftedMinorCoefficient B) hΩb hF₀ hzero hder hH (fderiv ℝ F 0) ?_
  have heq : (coordinateLiftedQ B : GradientMatrix N 3 → ℝ) = fun Z => ∑ t : Fin 3 × (Fin N × Fin N),
      liftedMinorCoefficient B t * twoByTwoMinor t.2.1 t.2.2 (minorColumns t.1).1 (minorColumns t.1).2 Z :=
    funext (coordinateLiftedQ_eq_minor_sum B)
  filter_upwards [ae_gradientMatrix_mem_coordinateLiftedImage B hC hCnull hΩ hU hH.2.2] with x hx
  rw [fderiv_recenterIntegrand (hF.2.2.1.differentiable (by simp)), zero_add,
    hcontact _ hx, heq]

private theorem memLp_continuous_restrict_ball_two {Y : Type*} [NormedAddCommGroup Y]
    {p : ℝ≥0∞} {u : Vec3 → Y} (hu : Continuous u) : MemLp u p (volume.restrict (ball (0 : Vec3) 2)) := by
  let Ω := ball (0 : Vec3) 2
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono ball_subset_closedBall))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec3) (2 : ℝ)).exists_bound_of_continuousOn
    hu.continuousOn
  apply MemLp.of_bound hu.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  exact hC x (ball_subset_closedBall hx)


private theorem hasW1pGradient_mono_comp {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {p : ℝ≥0∞} {Ω : Set Vec3} {v : Vec3 → Y} {D : Vec3 → Vec3 →L[ℝ] Y}
    (hv : HasW1pGradient p univ v D) (A : Y →L[ℝ] Z) :
    HasW1pGradient p Ω (A ∘ v) (fun x => A.comp (D x)) := by
  have hm : volume.restrict Ω ≤ volume.restrict (univ : Set Vec3) :=
    Measure.restrict_mono (subset_univ Ω) le_rfl
  exact ⟨(hv.1.mono_measure hm).continuousLinearMap_comp A,
    (hv.2.1.mono_measure hm).continuousLinearMap_comp (ContinuousLinearMap.compL ℝ Vec3 Y Z A),
    (hv.2.2.mono (subset_univ Ω)).clm_comp A⟩

private theorem memW2p_mono_comp {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {p : ℝ≥0∞} {Ω : Set Vec3} {v : Vec3 → Y} (hv : MemW2p p univ v) (A : Y →L[ℝ] Z) :
    MemW2p p Ω (A ∘ v) := by
  obtain ⟨D, D₂, hD, hD₂⟩ := hv
  let L := ContinuousLinearMap.compL ℝ Vec3 Y Z A
  exact ⟨fun x => A.comp (D x), fun x => L.comp (D₂ x),
    hasW1pGradient_mono_comp hD A, hasW1pGradient_mono_comp hD₂ L⟩

private theorem memW2p_ball_two_of_contDiff {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : ℝ≥0∞} {u : Vec3 → Y} (hu : ContDiff ℝ 2 u) : MemW2p p (ball (0 : Vec3) 2) u := by
  have h₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right le_rfl
  have hD := h₂.continuous
  exact ⟨fderiv ℝ u, fderiv ℝ (fderiv ℝ u),
    ⟨memLp_continuous_restrict_ball_two hu.continuous, memLp_continuous_restrict_ball_two hD,
      HasWeakFDerivOn.of_contDiffOn isOpen_ball h₁.contDiffOn⟩,
    ⟨memLp_continuous_restrict_ball_two hD,
      memLp_continuous_restrict_ball_two (h₂.continuous_fderiv (by simp)),
      HasWeakFDerivOn.of_contDiffOn isOpen_ball h₂.contDiffOn⟩⟩

private theorem memW2p_add_on_ball {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : ℝ≥0∞} {u v : Vec3 → Y} (hu : MemW2p p (ball (0 : Vec3) 2) u)
    (hv : MemW2p p (ball (0 : Vec3) 2) v) : MemW2p p (ball (0 : Vec3) 2) (u + v) := by
  obtain ⟨Du, Du₂, hDu, hDu₂⟩ := hu
  obtain ⟨Dv, Dv₂, hDv, hDv₂⟩ := hv
  exact ⟨Du + Dv, Du₂ + Dv₂, hDu.add hDv, hDu₂.add hDv₂⟩

/-- The actual coordinate lifted iteration is in `W^{2,q}` on the
three-dimensional construction ball for the full sufficient range. -/
theorem memW2p_coordinateCellIteration (l m : ℕ) {N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) {s α R K T ε μ q : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ CellCutoff.transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (CellMap.phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * CellCutoff.transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    (hq : 1 ≤ q) (hq' : q < (3 - s) / (1 + α)) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := CellMap.initialProfile l m R K γ
    let U₁ := CellMap.firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (CellCutoff.center m) U₀ U₁
    MemW2p (ENNReal.ofReal q) (ball (0 : Vec3) 2) (coordinateLiftedMap B U) := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (LiftedTarget l m) := inferInstance
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := CellMap.initialProfile l m R K γ
  let U₁ := CellMap.firstReplacement l m R K γ T ε μ r Λ
  let v := fun x => ∑' k, iterationCorrection r (r * Λ) (CellCutoff.center m) (U₁ - U₀) k x
  have hv : MemW2p (ENNReal.ofReal q) univ v :=
    CellMap.memW2p_cell_corrections l m (μ := μ) hs hα hα' hm hR hK hT hε hτ hφ
      hchoice₁ hchoice₂ hq hq'
  let A := B.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let I := ((WithLp.prodContinuousLinearEquiv 2 ℝ (Target l m) Vec3).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.inl ℝ (Target l m) Vec3)
  let W := A.comp I
  let S := coordinateLiftedMap B U₀
  have hv' : MemW2p (ENNReal.ofReal q) (ball (0 : Vec3) 2) (W ∘ v) :=
    memW2p_mono_comp hv W
  have hS : ContDiff ℝ 2 S := A.contDiff.comp (WithLp.contDiff_toLp.comp
    (((CellMap.contDiff_initialProfile l m (by linarith only [hR]) K γ).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).prodMk contDiff_readoutPolynomial))
  have hs' : MemW2p (ENNReal.ofReal q) (ball (0 : Vec3) 2) S := memW2p_ball_two_of_contDiff hS
  have heq : S + W ∘ v = coordinateLiftedMap B (iterationLimit r (r * Λ) (CellCutoff.center m) U₀ U₁) := by
    funext x
    change A (WithLp.toLp 2 (U₀ x, readoutPolynomial x)) + A (WithLp.toLp 2 (v x, 0)) =
      A (WithLp.toLp 2 (U₀ x + v x, readoutPolynomial x))
    rw [← map_add]
    congr 1
    apply WithLp.ofLp_injective (p := 2)
    apply Prod.ext
    · rfl
    · change readoutPolynomial x + 0 = readoutPolynomial x
      exact add_zero _
  exact heq ▸ memW2p_add_on_ball hs' hv'

/-- The coordinate lifted map of the actual iteration has a weak gradient
in `L²` on the construction ball. -/
theorem hasW12Gradient_coordinateCellIteration (l m : ℕ) {N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ CellCutoff.transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (CellMap.phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * CellCutoff.transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := CellMap.initialProfile l m R K γ
    let U₁ := CellMap.firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (CellCutoff.center m) U₀ U₁
    ∃ H, HasW1pGradient 2 (ball (0 : Vec3) 2) (coordinateLiftedMap B U) H := by
  dsimp only
  have hq : (2 : ℝ) < (3 - s) / (1 + α) := by
    apply (lt_div_iff₀ (by positivity)).2
    linarith only [hα']
  have h := memW2p_coordinateCellIteration l m B (μ := μ) hs hα hα' hm hR hK hT hε hτ hφ
    hchoice₁ hchoice₂ (by norm_num) hq
  obtain ⟨H, _, hH, _⟩ := h
  exact ⟨H, by simpa only [ENNReal.ofReal_ofNat] using hH⟩

end FatSingularSets
