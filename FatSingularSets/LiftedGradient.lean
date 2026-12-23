module

public import FatSingularSets.CellNull
public import FatSingularSets.StoppingRegions
public import FatSingularSets.ClosedGradientImage
public import FatSingularSets.ContactChart

@[expose] public section

/-!
# The lifted gradient image

The three polynomial components in (defp) store the position in three
entries of their derivative matrix. This provides embedded coordinates for
the lifted image in (defK).
-/

open Filter Metric Set
open scoped BigOperators Topology

namespace FatSingularSets

open ModelMap (Vec3)
open CellQuadratic (MarkerMatrix)

def readoutFirst : Fin 3 → Fin 3 := ![1, 0, 0]
def readoutSecond : Fin 3 → Fin 3 := ![2, 2, 1]

/-- The extra components `(x₂x₃, x₁x₃, x₁x₂)` in (defp). -/
noncomputable def readoutPolynomial (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i => x (readoutFirst i) * x (readoutSecond i))

def vecCoordinate (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (β := fun _ : Fin 3 => ℝ) i

noncomputable def readoutDifferentialRow (x : Vec3) (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  x (readoutFirst i) • vecCoordinate (readoutSecond i) +
    x (readoutSecond i) • vecCoordinate (readoutFirst i)

noncomputable def readoutDifferential (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (readoutDifferentialRow x))

/-- The derivative of the readout polynomial. -/
theorem hasFDerivAt_readoutPolynomial (x : Vec3) :
    HasFDerivAt readoutPolynomial (readoutDifferential x) x := by
  have h : HasFDerivAt (fun y i => y (readoutFirst i) * y (readoutSecond i))
      (ContinuousLinearMap.pi (readoutDifferentialRow x)) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact ((vecCoordinate (readoutFirst i)).hasFDerivAt (x := x)).mul
      ((vecCoordinate (readoutSecond i)).hasFDerivAt (x := x))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x h

theorem contDiff_readoutPolynomial {n : WithTop ℕ∞} : ContDiff ℝ n readoutPolynomial := by
  apply contDiff_piLp' 2
  intro i
  exact ((vecCoordinate (readoutFirst i)).contDiff).mul ((vecCoordinate (readoutSecond i)).contDiff)

def readoutEntries (x : Vec3) : Fin 3 → Fin 3 → ℝ :=
  ![![0, x 2, x 1], ![x 2, 0, x 0], ![x 1, x 0, 0]]

/-- The symmetric zero-diagonal matrix in (defp), linear in position. -/
noncomputable def readoutMatrix : Vec3 →ₗ[ℝ] MarkerMatrix where
  toFun x := WithLp.toLp 2 fun ij => readoutEntries x ij.1 ij.2
  map_add' x y := by
    apply PiLp.ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [readoutEntries]
  map_smul' c x := by
    apply PiLp.ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [readoutEntries]

theorem readoutMatrix_eq_gradientMatrix (x : Vec3) :
    readoutMatrix x = gradientMatrix (fderiv ℝ readoutPolynomial x) := by
  rw [(hasFDerivAt_readoutPolynomial x).fderiv]
  apply PiLp.ext
  rintro ⟨i, j⟩
  change readoutEntries x i j = readoutDifferentialRow x i (EuclideanSpace.single j 1)
  fin_cases i <;> fin_cases j <;>
    simp [readoutEntries, readoutDifferentialRow, readoutFirst, readoutSecond, vecCoordinate,
      EuclideanSpace.single]

/-- The exact identity (propQ3) for the readout block. -/
theorem readoutMatrix_norm_and_E₂ (x : Vec3) :
    ‖readoutMatrix x‖ ^ 2 = 2 * ‖x‖ ^ 2 ∧
      -CellQuadratic.E₂ (readoutMatrix x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq (readoutMatrix x), EuclideanSpace.real_norm_sq_eq x,
    CellQuadratic.E₂_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, readoutMatrix, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, readoutEntries]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor <;> ring

def readbackIndex : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (0, 1)]

/-- The position readback `(Y₂₃,Y₁₃,Y₁₂)` from the readout matrix. -/
noncomputable def readbackMatrix : MarkerMatrix →L[ℝ] Vec3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => PiLp.proj (p := 2) (β := fun _ : Fin 3 × Fin 3 => ℝ)
      (readbackIndex i)))

@[simp] theorem readbackMatrix_readoutMatrix (x : Vec3) : readbackMatrix (readoutMatrix x) = x := by
  apply PiLp.ext
  intro i
  change readoutEntries x (readbackIndex i).1 (readbackIndex i).2 = x i
  fin_cases i <;> rfl

/-- Selecting three entries from the readout block is nonexpansive in the
Frobenius norm. -/
theorem norm_readbackMatrix_le (Y : MarkerMatrix) : ‖readbackMatrix Y‖ ≤ ‖Y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq (readbackMatrix Y), EuclideanSpace.real_norm_sq_eq Y,
    Fintype.sum_prod_type]
  have he (i : Fin 3) : readbackMatrix Y i = Y (readbackIndex i) := rfl
  simp only [Fin.sum_univ_three, he]
  simp only [readbackIndex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith only [sq_nonneg (Y (0, 0)), sq_nonneg (Y (1, 0)), sq_nonneg (Y (1, 1)),
    sq_nonneg (Y (2, 0)), sq_nonneg (Y (2, 1)), sq_nonneg (Y (2, 2))]

/-- The embedded chart criterion of Lemma 6.7 with the source dimension fixed. -/
def HasThreeDimensionalChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set V) (x : V) : Prop :=
  ∃ (w : Vec3 → V) (c : V → Vec3),
    w 0 = x ∧ c x = 0 ∧
    (∀ᶠ z in 𝓝 (0 : Vec3), ContDiffAt ℝ (↑(⊤ : ℕ∞)) w z) ∧
    (∀ᶠ z in 𝓝 (0 : Vec3), w z ∈ K) ∧
    Function.Injective (fderiv ℝ w 0) ∧ ContinuousWithinAt c K x ∧
    ∀ᶠ y in 𝓝[K] x, w (c y) = y

theorem HasThreeDimensionalChart.toContact {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {K : Set V} {x : V} (h : HasThreeDimensionalChart K x) :
    HasSmoothContactChart K x := ⟨3, h⟩

section Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean ambient space obtained by adjoining the readout block. -/
abbrev LiftedGradientSpace (E : Type*) := WithLp 2 (E × MarkerMatrix)

/-- The map of position into the lifted gradient space, with `g` the cell
gradient in its Euclidean coordinates. -/
noncomputable def liftedGradient (g : Vec3 → E) (x : Vec3) : LiftedGradientSpace E :=
  WithLp.toLp 2 (g x, readoutMatrix x)

/-- The continuous linear left inverse on the lifted gradient space. -/
noncomputable def liftedReadback (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    LiftedGradientSpace E →L[ℝ] Vec3 :=
  readbackMatrix.comp (WithLp.sndL 2 ℝ E MarkerMatrix)

@[simp] theorem liftedReadback_liftedGradient (g : Vec3 → E) (x : Vec3) :
    liftedReadback E (liftedGradient g x) = x := readbackMatrix_readoutMatrix x

theorem norm_liftedReadback_sub_le (x y : LiftedGradientSpace E) :
    ‖liftedReadback E x - liftedReadback E y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]
  exact (norm_readbackMatrix_le (x - y).snd).trans (WithLp.norm_snd_le E (x - y))

omit [InnerProductSpace ℝ E] in
/-- The readout separates any pair of points quantitatively. -/
theorem liftedGradient_dist_lower (g : Vec3 → E) (x y : Vec3) :
    Real.sqrt 2 * dist x y ≤ dist (liftedGradient g x) (liftedGradient g y) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
  change 2 * ‖x - y‖ ^ 2 ≤ ‖g x - g y‖ ^ 2 + ‖readoutMatrix x - readoutMatrix y‖ ^ 2
  rw [← map_sub, (readoutMatrix_norm_and_E₂ (x - y)).1]
  linarith only [sq_nonneg ‖g x - g y‖]

private theorem contDiffAt_liftedGradient {g : Vec3 → E} {x : Vec3} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g x) : ContDiffAt ℝ n (liftedGradient g) x :=
  WithLp.contDiff_toLp.contDiffAt.comp x
    (hg.prodMk readoutMatrix.toContinuousLinearMap.contDiff.contDiffAt)

/-- The lifted image has a three-dimensional smooth contact chart at each
point from an open regularity region. -/
theorem hasThreeDimensionalChart_liftedGradient {g : Vec3 → E} {S : Set Vec3}
    (hS : IsOpen S) (hg : ContDiffOn ℝ (↑(⊤ : ℕ∞)) g S)
    {p : LiftedGradientSpace E} (hp : p ∈ liftedGradient g '' S) :
    HasThreeDimensionalChart (liftedGradient g '' S) p := by
  obtain ⟨x, hx, rfl⟩ := hp
  let w := fun z : Vec3 => liftedGradient g (x + z)
  let c := fun p : LiftedGradientSpace E => liftedReadback E p - x
  have hshift : Continuous (fun z : Vec3 => x + z) := continuous_const.add continuous_id
  have hxs : ∀ᶠ z : Vec3 in 𝓝 0, x + z ∈ S := by
    apply hshift.continuousAt.tendsto.eventually
    simpa only [add_zero] using hS.eventually_mem hx
  have hw : ∀ᶠ z : Vec3 in 𝓝 0, ContDiffAt ℝ (↑(⊤ : ℕ∞)) w z := by
    filter_upwards [hxs] with z hz
    exact (contDiffAt_liftedGradient (hg.contDiffAt (hS.mem_nhds hz))).comp z
      (contDiffAt_const.add contDiffAt_id)
  have hl : ∀ z, liftedReadback E (w z) = x + z :=
    fun z => liftedReadback_liftedGradient g (x + z)
  have hdiff := (hw.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hD₁ := ((liftedReadback E).hasFDerivAt.comp (0 : Vec3) hdiff)
  have hD₂ : HasFDerivAt ((liftedReadback E) ∘ w) (ContinuousLinearMap.id ℝ Vec3) 0 := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : Vec3)).const_add x).congr_of_eventuallyEq
      (.of_forall hl)
  have hD := hD₁.unique hD₂
  refine ⟨w, c, by simp only [w, add_zero], by simp only [c, liftedReadback_liftedGradient,
    sub_self], hw, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hxs] with z hz
    exact mem_image_of_mem _ hz
  · intro y z hyz
    have hl' (u : Vec3) : liftedReadback E (fderiv ℝ w 0 u) = u :=
      congrArg (fun D : Vec3 →L[ℝ] Vec3 => D u) hD
    exact (hl' y).symm.trans ((congrArg (liftedReadback E) hyz).trans (hl' z))
  · exact ((liftedReadback E).continuous.sub continuous_const).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with q hq
    obtain ⟨y, _, rfl⟩ := hq
    simp only [w, c, liftedReadback_liftedGradient, add_sub_cancel]

theorem hasSmoothContactChart_liftedGradient {g : Vec3 → E} {S : Set Vec3}
    (hS : IsOpen S) (hg : ContDiffOn ℝ (↑(⊤ : ℕ∞)) g S)
    {p : LiftedGradientSpace E} (hp : p ∈ liftedGradient g '' S) :
    HasSmoothContactChart (liftedGradient g '' S) p := by
  exact (hasThreeDimensionalChart_liftedGradient hS hg hp).toContact

/-- The parametrization is a homeomorphism onto its image. -/
theorem isEmbedding_liftedGradient {g : Vec3 → E} {S : Set Vec3} (hg : ContinuousOn g S) :
    Topology.IsEmbedding (fun x : S => liftedGradient g x) := by
  have hD : ContinuousOn (liftedGradient g) S :=
    (WithLp.prod_continuous_toLp 2 E MarkerMatrix).comp_continuousOn
      (hg.prodMk readoutMatrix.toContinuousLinearMap.continuous.continuousOn)
  have hcomp : (liftedReadback E) ∘ (fun x : S => liftedGradient g x) = Subtype.val := by
    funext x
    exact liftedReadback_liftedGradient g x
  exact Topology.IsEmbedding.of_comp hD.domRestrict (liftedReadback E).continuous
    (hcomp.symm ▸ Topology.IsEmbedding.subtypeVal)

/-- Blow-up of the unmarked gradient at the excluded set closes the lifted image. -/
theorem isClosed_liftedGradient_image {g : Vec3 → E} {C : Set Vec3}
    (hg : ContinuousOn g Cᶜ)
    (hblow : ∀ x ∈ C, Tendsto (fun y => ‖g y‖) (𝓝[Cᶜ] x) atTop) :
    IsClosed (liftedGradient g '' Cᶜ) := by
  have hD : ContinuousOn (liftedGradient g) Cᶜ :=
    (WithLp.prod_continuous_toLp 2 E MarkerMatrix).comp_continuousOn
      (hg.prodMk readoutMatrix.toContinuousLinearMap.continuous.continuousOn)
  apply isClosed_image_of_readback_and_blowup (f := liftedGradient g) (readback := liftedReadback E)
    (magnitude := fun p => ‖p.fst‖) hD (liftedReadback E).continuous
  · exact fun x _ => liftedReadback_liftedGradient g x
  · exact (WithLp.fstL 2 ℝ E MarkerMatrix).continuous.norm
  · exact hblow

end Graph

open CellQuadratic (Target GradientBlocks)
open CellNull (TargetColumns packEquiv)

/-- The target of the map `Û` in (defhatU). -/
abbrev LiftedTarget (l m : ℕ) := WithLp 2 (Target l m × Vec3)

/-- The actual target-valued lift `(U, 𝔭)` in (defhatU). -/
noncomputable def liftedMap {l m : ℕ} (U : Vec3 → Target l m) (x : Vec3) : LiftedTarget l m :=
  WithLp.toLp 2 (U x, readoutPolynomial x)

/-- The three columns of a cell differential, packed into the cone and marker blocks. -/
noncomputable def gradientBlocksOfDerivative (l m : ℕ) :
    (Vec3 →L[ℝ] Target l m) →L[ℝ] GradientBlocks l m :=
  (packEquiv l m).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => Target l m)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ (Target l m)
        (EuclideanSpace.single i (1 : ℝ))))

/-- The derivative of the lifted map, expressed as the cell and readout blocks. -/
noncomputable def liftedGradientBlocks {l m : ℕ} (D : Vec3 →L[ℝ] LiftedTarget l m) :
    LiftedGradientSpace (GradientBlocks l m) :=
  WithLp.toLp 2
    (gradientBlocksOfDerivative l m ((WithLp.fstL 2 ℝ (Target l m) Vec3).comp D),
      gradientMatrix ((WithLp.sndL 2 ℝ (Target l m) Vec3).comp D))

/-- At every differentiability point the two blocks give the gradient of `Û`. -/
theorem liftedGradientBlocks_fderiv {l m : ℕ} {U : Vec3 → Target l m} {x : Vec3}
    (hU : DifferentiableAt ℝ U x) :
    liftedGradientBlocks (fderiv ℝ (liftedMap U) x) =
      liftedGradient (fun z => gradientBlocksOfDerivative l m (fderiv ℝ U z)) x := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (LiftedTarget l m) := inferInstance
  let W : (Target l m × Vec3) →L[ℝ] LiftedTarget l m :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Target l m) Vec3).symm.toContinuousLinearMap
  let F := fderiv ℝ U x
  let P := readoutDifferential x
  have hD : HasFDerivAt (liftedMap U) (W.comp (F.prod P)) x :=
    W.hasFDerivAt.comp x (hU.hasFDerivAt.prodMk (hasFDerivAt_readoutPolynomial x))
  rw [hD.fderiv, liftedGradientBlocks, liftedGradient, readoutMatrix_eq_gradientMatrix,
    (hasFDerivAt_readoutPolynomial x).fderiv]
  rfl

/-- The expression (laenne) for the full target dimension. -/
theorem finrank_liftedTarget (l m : ℕ) :
    Module.finrank ℝ (LiftedTarget l m) = m * ((l + 2).choose 2 + 3) + 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (Target l m × Vec3)).finrank_eq,
    Module.finrank_prod, CellNull.finrank_target, finrank_euclideanSpace_fin]

/-- The quadratic form (finalQ), written on the lifted gradient space. -/
noncomputable def liftedQ (l m : ℕ) : QuadraticForm ℝ (LiftedGradientSpace (GradientBlocks l m)) :=
  (CellQuadratic.Q l m).comp (WithLp.fstₗ 2 ℝ _ _) -
    CellQuadratic.E₂.comp (WithLp.sndₗ 2 ℝ _ _)

@[simp] theorem liftedQ_apply (l m : ℕ) (X : LiftedGradientSpace (GradientBlocks l m)) :
    liftedQ l m X = CellQuadratic.Q l m X.fst - CellQuadratic.E₂ X.snd := rfl

/-- The norm bound for the lifted quadratic form. -/
theorem abs_liftedQ_le {l m : ℕ} (hl : 2 ≤ l) (X : LiftedGradientSpace (GradientBlocks l m)) :
    |liftedQ l m X| ≤ (l : ℝ) * ‖X‖ ^ 2 := by
  rw [liftedQ_apply, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  apply (abs_sub _ _).trans
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  exact add_le_add (CellQuadratic.abs_Q_le hl m X.fst)
    ((CellQuadratic.abs_E₂_le X.snd).trans (mul_le_mul_of_nonneg_right hl' (sq_nonneg _)))

/-- The exact secant formula combines the unmarked quadratic comparison
and the squared positional difference. -/
theorem liftedQ_sub_liftedGradient {l m : ℕ} (g : Vec3 → GradientBlocks l m) (x y : Vec3) :
    liftedQ l m (liftedGradient g x - liftedGradient g y) =
      CellQuadratic.Q l m (g x - g y) + ‖x - y‖ ^ 2 := by
  rw [liftedQ_apply]
  change CellQuadratic.Q l m (g x - g y) - CellQuadratic.E₂ (readoutMatrix x - readoutMatrix y) = _
  rw [← map_sub, sub_eq_add_neg, (readoutMatrix_norm_and_E₂ (x - y)).2]

/-- The estimate (goalK) follows with the same coercivity constant whenever
it is at most `1/2` for the unmarked gradients. -/
theorem liftedQ_secant {l m : ℕ} {g : Vec3 → GradientBlocks l m} {S : Set Vec3} {η : ℝ}
    (hη : η ≤ 1 / 2)
    (hsec : ∀ x ∈ S, ∀ y ∈ S, η * ‖g x - g y‖ ^ 2 ≤ CellQuadratic.Q l m (g x - g y)) :
    ∀ x ∈ liftedGradient g '' S, ∀ y ∈ liftedGradient g '' S,
      η * ‖x - y‖ ^ 2 ≤ liftedQ l m (x - y) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [liftedQ_sub_liftedGradient, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  change η * ‖g x - g y‖ ^ 2 + η * ‖readoutMatrix x - readoutMatrix y‖ ^ 2 ≤ _
  apply add_le_add (hsec x hx y hy)
  rw [← map_sub, (readoutMatrix_norm_and_E₂ (x - y)).1]
  nlinarith only [mul_le_mul_of_nonneg_right hη (sq_nonneg ‖x - y‖)]


/-- The actual set (defK), with lifted differentials represented by gradient blocks. -/
noncomputable def liftedGradientImage {l m : ℕ} (U : Vec3 → Target l m) (C : Set Vec3) :
    Set (LiftedGradientSpace (GradientBlocks l m)) :=
  (fun x => liftedGradientBlocks (fderiv ℝ (liftedMap U) x)) '' Cᶜ

private theorem liftedGradientImage_eq {l m : ℕ} {U : Vec3 → Target l m} {C : Set Vec3}
    (hC : IsClosed C) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ) :
    liftedGradientImage U C =
      liftedGradient (fun x => gradientBlocksOfDerivative l m (fderiv ℝ U x)) '' Cᶜ := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  exact image_congr (fun x hx => liftedGradientBlocks_fderiv
    ((hU.contDiffAt (hC.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)))

/-- Smoothness of the packed gradient on any open smoothness region. -/
theorem contDiffOn_gradientBlocksOfDerivative {l m : ℕ} {U : Vec3 → Target l m} {S : Set Vec3}
    (hS : IsOpen S) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U S) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => gradientBlocksOfDerivative l m (fderiv ℝ U x)) S := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (GradientBlocks l m) := inferInstance
  apply hS.contDiffOn_iff.mpr
  intro x hx
  have hD : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ U) x :=
    (hU.contDiffAt (hS.mem_nhds hx)).fderiv_right (by simp)
  exact (gradientBlocksOfDerivative l m).contDiff.contDiffAt.comp x hD

/-- The smooth contact charts for the actual gradient image of the lifted map. -/
theorem hasThreeDimensionalChart_liftedGradientImage {l m : ℕ} {U : Vec3 → Target l m} {C : Set Vec3}
    (hC : IsClosed C) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ)
    {X : LiftedGradientSpace (GradientBlocks l m)} (hX : X ∈ liftedGradientImage U C) :
    HasThreeDimensionalChart (liftedGradientImage U C) X := by
  let _ : InnerProductSpace ℝ (GradientBlocks l m) := inferInstance
  rw [liftedGradientImage_eq hC hU] at hX ⊢
  exact hasThreeDimensionalChart_liftedGradient
    (g := fun z => gradientBlocksOfDerivative l m (fderiv ℝ U z)) hC.isOpen_compl
    (contDiffOn_gradientBlocksOfDerivative hC.isOpen_compl hU) hX

theorem hasSmoothContactChart_liftedGradientImage {l m : ℕ} {U : Vec3 → Target l m} {C : Set Vec3}
    (hC : IsClosed C) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ)
    {X : LiftedGradientSpace (GradientBlocks l m)} (hX : X ∈ liftedGradientImage U C) :
    HasSmoothContactChart (liftedGradientImage U C) X := by
  exact ⟨3, hasThreeDimensionalChart_liftedGradientImage hC hU hX⟩

/-- Closedness and the quadratic secant bound for the actual lifted image,
derived from the blow-up and secant bounds on the unmarked gradient. -/
theorem liftedGradientImage_closed_and_secant {l m : ℕ} {U : Vec3 → Target l m} {C : Set Vec3}
    (hC : IsClosed C) (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ) {η : ℝ} (hη : η ≤ 1 / 2)
    (hblow : ∀ x ∈ C, Tendsto (fun z => ‖gradientBlocksOfDerivative l m (fderiv ℝ U z)‖)
      (𝓝[Cᶜ] x) atTop)
    (hsec : ∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ,
      let Z := gradientBlocksOfDerivative l m (fderiv ℝ U x) -
        gradientBlocksOfDerivative l m (fderiv ℝ U y)
      η * ‖Z‖ ^ 2 ≤ CellQuadratic.Q l m Z) :
    IsClosed (liftedGradientImage U C) ∧
      ∀ X ∈ liftedGradientImage U C, ∀ Y ∈ liftedGradientImage U C,
        η * ‖X - Y‖ ^ 2 ≤ liftedQ l m (X - Y) := by
  rw [liftedGradientImage_eq hC hU]
  exact ⟨isClosed_liftedGradient_image
      (contDiffOn_gradientBlocksOfDerivative hC.isOpen_compl hU).continuousOn hblow,
    liftedQ_secant hη hsec⟩


/-- The lower estimate at positive stopping levels suffices for blow-up at
points of the actual Cantor set. -/
theorem tendsto_norm_atTop_of_stoppingWord_lower {E : Type*} [NormedAddCommGroup E]
    {g : Vec3 → E} {s α R c : ℝ} {m : ℕ} (hs : 0 < s) (hα : 0 < α) (hc : 0 < c)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    (hsize : ∀ {k : ℕ}, 0 < k → ∀ (w : Fin k → Fin m) (y : Vec3),
      y ∈ stoppingInterior R (lengthScale s m) (CellCutoff.center m) →
        gradientScale s α m ^ k / c ≤
          ‖g (iterationWordMap (lengthScale s m) (CellCutoff.center m) w y)‖) :
    let C := cantorNested R (lengthScale s m) (CellCutoff.center m)
    ∀ x ∈ C, Tendsto (fun z => ‖g z‖) (𝓝[Cᶜ] x) atTop := by
  dsimp only
  intro x hx
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let center := CellCutoff.center m
  let C := cantorNested R r center
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 1 < Λ := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr₁ (neg_neg_of_pos hα)
  have hR' : 0 < 4 * R - 1 := by linarith only [hR]
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (b * c) hΛ
  have hball : ∀ᶠ z in 𝓝[Cᶜ] x, z ∈ ball x ((4 * R - 1) * r ^ (N + 1)) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (mul_pos hR' (pow_pos hr _)))
  filter_upwards [hball, self_mem_nhdsWithin] with z hz hzC
  obtain ⟨⟨⟨k, w⟩, y⟩, ⟨heq, hy⟩, _⟩ :=
    iteration_existsUnique_stoppingWord _ he hm hR hchoice hzC
  have hd : infDist z C < (4 * R - 1) * r ^ (N + 1) :=
    (infDist_le_dist_of_mem hx).trans_lt (mem_ball.mp hz)
  have hk : 0 < k := by
    by_contra hn
    have hk₀ : k = 0 := by omega
    subst k
    rw [iterationWordMap_zero] at heq
    have hl := iteration_exterior_infDist_lower _ he hm hR hchoice hy.1
    have hp : r ^ (N + 1) ≤ r := by
      simpa only [pow_one] using (pow_le_pow_of_le_one hr.le hr₁.le
        (by omega : 1 ≤ N + 1))
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hp hR'.le).trans (heq.symm ▸ hl))) hd
  have hy₀ : y ∈ stoppingInterior R r center := ⟨hy.1, hy.2 hk⟩
  have hNk : N ≤ k := by
    by_contra hn
    have hp := pow_le_pow_of_le_one hr.le hr₁.le (show k + 1 ≤ N + 1 by omega)
    have hl := (iteration_interior_infDist_bounds _ he hm hR hchoice w hy₀).1
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hp hR'.le).trans (heq.symm ▸ hl))) hd
  exact ((lt_div_iff₀ hc).2 (hN.trans_le (pow_le_pow_right₀ hΛ.le hNk))).le.trans
    (heq.symm ▸ hsize hk w y hy₀)

namespace CellMap

open CellCutoff (center transitionScale)

/-- The exact approximate-cell limit supplies the smooth chart hypothesis
of the extension proposition at each lifted gradient. -/
theorem hasThreeDimensionalChart_cellIterationLiftedImage (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let J := liftedGradientImage U (cantorNested R r (center m))
    ∀ X ∈ J, HasThreeDimensionalChart J X := by
  dsimp only
  intro X hX
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  have hC := (nested_cantor_properties _ he hm hR hchoice₁).2.1.isClosed
  exact hasThreeDimensionalChart_liftedGradientImage hC
    (contDiffOn_cellIterationLimit l m hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂) hX

theorem hasSmoothContactChart_cellIterationLiftedImage (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let J := liftedGradientImage U (cantorNested R r (center m))
    ∀ X ∈ J, HasSmoothContactChart J X := by
  dsimp only
  intro X hx
  exact ⟨3, hasThreeDimensionalChart_cellIterationLiftedImage l m (μ := μ) hs hα hα' hm hR hK hT hε
    hS hφ hchoice₁ hchoice₂ X hx⟩

end CellMap
end FatSingularSets
