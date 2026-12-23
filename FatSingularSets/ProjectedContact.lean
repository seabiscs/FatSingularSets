module

public import FatSingularSets.LiftIntegrand
public import FatSingularSets.ProjectionLift
public import FatSingularSets.LiftedCoordinates

@[expose] public section

/-! Quadratic contact for a projected gradient in every source dimension. -/

open Metric Set MeasureTheory Filter
open scoped ContDiff ENNReal

namespace FatSingularSets

open CellNull (minorColumns)
open ModelMap (Vec3)

theorem splitGradientAtThree_snd_apply {n N : ℕ} (hn : 3 ≤ n) (z : GradientMatrix N n)
    (i : Fin N) (j : Fin (n - 3)) :
    (splitGradientAtThree hn z).snd (i, j) =
      z (i, Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 3 j)) := by
  rw [splitGradientAtThree, LinearIsometryEquiv.trans_apply]
  change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ _) z) (Sum.inr (i, j)) = _
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  congr 1

private theorem firstThreeCLM_single_castLE {n : ℕ} (hn : 3 ≤ n) (j : Fin 3) :
    firstThreeCLM hn (EuclideanSpace.single (Fin.castLE hn j) (1 : ℝ)) = EuclideanSpace.single j 1 := by
  apply PiLp.ext
  intro i
  rw [firstThreeCLM_apply]
  change (EuclideanSpace.single (Fin.castLE hn j) (1 : ℝ)) (Fin.castLE hn i) = _
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem firstThreeCLM_single_natAdd {n : ℕ} (hn : 3 ≤ n) (j : Fin (n - 3)) :
    firstThreeCLM hn (EuclideanSpace.single (Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 3 j)) (1 : ℝ)) = 0 := by
  apply PiLp.ext
  intro i
  rw [firstThreeCLM_apply]
  change (EuclideanSpace.single (Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 3 j)) (1 : ℝ))
    (Fin.castLE hn i) = 0
  have h : Fin.castLE hn i ≠ Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 3 j) := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_castLE, Fin.val_cast, Fin.val_natAdd] at hh
    omega
  simp [EuclideanSpace.single, h]

/-- Pulling a derivative along the projection adds zero columns to its matrix. -/
theorem splitGradientAtThree_gradientMatrix_comp {n N : ℕ} (hn : 3 ≤ n)
    (D : Euclidean 3 →L[ℝ] Euclidean N) :
    splitGradientAtThree hn (gradientMatrix (D.comp (firstThreeCLM hn))) =
      WithLp.toLp 2 (gradientMatrix D, 0) := by
  apply WithLp.ofLp_injective (p := 2)
  apply Prod.ext
  · apply PiLp.ext
    rintro ⟨i, j⟩
    change (splitGradientAtThree hn (gradientMatrix (D.comp (firstThreeCLM hn)))).fst (i, j) =
      gradientMatrix D (i, j)
    rw [splitGradientAtThree_fst_apply, gradientMatrix_apply, ContinuousLinearMap.comp_apply, ← EuclideanSpace.single,
      firstThreeCLM_single_castLE, gradientMatrix_apply]
  · apply PiLp.ext
    rintro ⟨i, j⟩
    change (splitGradientAtThree hn (gradientMatrix (D.comp (firstThreeCLM hn)))).snd (i, j) = 0
    rw [splitGradientAtThree_snd_apply, gradientMatrix_apply, ContinuousLinearMap.comp_apply, ← EuclideanSpace.single,
      firstThreeCLM_single_natAdd, map_zero]
    rfl

/-- The active-column quadratic form is the same sum of minors with
the column indices embedded in the ambient dimension. -/
theorem coordinateLiftedQ_active_eq_minor_sum {l m N n : ℕ} (hn : 3 ≤ n)
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) (Z : GradientMatrix N n) :
    coordinateLiftedQ B (activeGradientAtThree hn Z) =
      ∑ t : Fin 3 × (Fin N × Fin N),
        liftedMinorCoefficient B t *
          twoByTwoMinor t.2.1 t.2.2 (Fin.castLE hn (minorColumns t.1).1)
            (Fin.castLE hn (minorColumns t.1).2) Z := by
  rw [coordinateLiftedQ_eq_minor_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [twoByTwoMinor, twoByTwoMinor, activeGradientAtThree_apply]
  simp only [splitGradientAtThree_fst_apply]

/-- Active-column contact gives unique Dirichlet minimality in every dimension
once the projected weak gradient is supplied. -/
theorem unique_dirichlet_minimizer_normalized_projectedContact
    {l m N n : ℕ} (hn : 3 ≤ n) (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m))
    {Ω : Set (Euclidean n)} (hΩb : Bornology.IsBounded Ω)
    {u : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hH : HasW1pGradient 2 Ω u H)
    {F : GradientMatrix N 3 → ℝ} {ν L : ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hcontact : ∀ᵐ x ∂volume.restrict Ω,
      let Z := activeGradientAtThree hn (gradientMatrix (H x))
      (splitGradientAtThree hn (gradientMatrix (H x))).snd = 0 ∧
        fderiv ℝ F Z = fderiv ℝ (coordinateLiftedQ B) Z) :
    let F₀ := recenterIntegrand (liftIntegrand hn F) 0
    IsUniformlyConvexIntegrand (min ν 1) (max L 1) F₀ ∧ F₀ 0 = 0 ∧ fderiv ℝ F₀ 0 = 0 ∧
      IsUniqueDirichletMinimizer F₀ Ω u H := by
  have hLift := hF.liftIntegrand hn
  obtain ⟨hF₀, hzero, hder⟩ := hLift.recenter 0
  refine ⟨hF₀, hzero, hder, ?_⟩
  refine unique_dirichlet_minimizer_of_minor_contact (ι := Fin 3 × (Fin N × Fin N)) hn
    (fun t => t.2.1) (fun t => t.2.2) (fun t => Fin.castLE hn (minorColumns t.1).1)
    (fun t => Fin.castLE hn (minorColumns t.1).2) (liftedMinorCoefficient B)
    hΩb hF₀ hzero hder hH (fderiv ℝ (liftIntegrand hn F) 0) ?_
  have hQ : Differentiable ℝ (coordinateLiftedQ B) := by
    let _ : FiniteDimensional ℝ (GradientMatrix N 3) := inferInstance
    exact (contDiff_quadraticForm (coordinateLiftedQ B) (n := 1)).differentiable (by simp)
  have heq := funext (coordinateLiftedQ_active_eq_minor_sum hn B)
  filter_upwards [hcontact] with x hx
  let Z := gradientMatrix (H x)
  obtain ⟨hz, hQz⟩ := hx
  have hdf := (hF.2.2.1.differentiable (by simp)).differentiableAt (x := activeGradientAtThree hn Z)
  rw [fderiv_recenterIntegrand (hLift.2.2.1.differentiable (by simp)), zero_add,
    fderiv_liftIntegrand_of_snd_zero hn hdf hz, hQz, ← heq]
  have hD := (hQ.differentiableAt (x := activeGradientAtThree hn Z)).hasFDerivAt.comp Z
    (activeGradientAtThree hn).hasFDerivAt
  exact congrArg (fun D => D - fderiv ℝ (liftIntegrand hn F) 0) hD.fderiv.symm

/-- The Frobenius norm of the matrix of a pulled-back derivative is the
Frobenius norm of the three active columns. -/
theorem norm_gradientMatrix_comp_firstThree {n N : ℕ} (hn : 3 ≤ n)
    (D : Euclidean 3 →L[ℝ] Euclidean N) :
    ‖gradientMatrix (D.comp (firstThreeCLM hn))‖ = ‖gradientMatrix D‖ := by
  rw [← (splitGradientAtThree hn).norm_map,
    splitGradientAtThree_gradientMatrix_comp, WithLp.norm_toLp_fst]

/-- Pullback of a smooth coordinate map has the exact active differential
on the complement of the singular cylinder. -/
theorem fderiv_comp_firstThree_of_differentiable {n N : ℕ} (hn : 3 ≤ n)
    {u : Euclidean 3 → Euclidean N} {x : Euclidean n}
    (hu : DifferentiableAt ℝ u (firstThree hn x)) :
    fderiv ℝ (u ∘ firstThree hn) x = (fderiv ℝ u (firstThree hn x)).comp (firstThreeCLM hn) := by
  have hud : DifferentiableAt ℝ u (firstThreeCLM hn x) := by simpa only [firstThreeCLM_apply]
  have h := hud.hasFDerivAt.comp x (firstThreeCLM hn).hasFDerivAt
  have heq : u ∘ firstThreeCLM hn = u ∘ firstThree hn := by
    funext y
    simp only [Function.comp_apply, firstThreeCLM_apply]
  rw [← heq, h.fderiv, firstThreeCLM_apply]

set_option synthInstance.maxHeartbeats 100000 in
/-- The actual coordinate-lifted gradient has the required contact after
pullback, almost everywhere on any open domain where the cylinder is null. -/
theorem ae_projected_coordinate_contact {n l m N : ℕ} (hn : 3 ≤ n)
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m))
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {C : Set Vec3} (hC : IsClosed C)
    (hnull : volume (Ω ∩ firstThree hn ⁻¹' C) = 0)
    {U : Vec3 → CellQuadratic.Target l m}
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (liftedMap U) Cᶜ)
    {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hH : HasWeakFDerivOn Ω (coordinateLiftedMap B U ∘ firstThree hn) H)
    {F : GradientMatrix N 3 → ℝ}
    (hcontact : ∀ X ∈ liftedGradientCoordinates B '' liftedGradientImage U C,
      fderiv ℝ F X = fderiv ℝ (coordinateLiftedQ B) X) :
    ∀ᵐ x ∂volume.restrict Ω,
      let Z := activeGradientAtThree hn (gradientMatrix (H x))
      (splitGradientAtThree hn (gradientMatrix (H x))).snd = 0 ∧
        fderiv ℝ F Z = fderiv ℝ (coordinateLiftedQ B) Z := by
  let u := coordinateLiftedMap B U
  let S := Ω ∩ firstThree hn ⁻¹' C
  let O := Ω \ S
  have hS : O = Ω \ (firstThree hn ⁻¹' C) := by
    ext x
    change (x ∈ Ω ∧ ¬ (x ∈ Ω ∧ x ∈ firstThree hn ⁻¹' C)) ↔
      (x ∈ Ω ∧ x ∉ firstThree hn ⁻¹' C)
    tauto
  have hO : IsOpen O := by
    rw [hS]
    exact hΩ.sdiff (hC.preimage (lipschitzWith_firstThree hn).continuous)
  let _ : NormedSpace ℝ (LiftedTarget l m) := inferInstance
  have huc : ContDiffOn ℝ (↑(⊤ : ℕ∞)) u Cᶜ := B.repr.toContinuousLinearEquiv.contDiff.comp_contDiffOn hU
  have hcomp : ContDiffOn ℝ 1 (u ∘ firstThree hn) O := by
    rw [hS]
    exact ((contDiffOn_comp_firstThree hn huc).of_le (by simp)).mono (sdiff_subset_compl _ _)
  have heq : (volume : Measure (Euclidean n)).restrict O = volume.restrict Ω :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self hnull)
  rw [← heq]
  filter_upwards [hH.ae_eq_fderiv_on hO sdiff_subset hcomp,
    ae_restrict_mem hO.measurableSet] with x hx hxO
  have hxc : firstThree hn x ∈ Cᶜ := by
    rw [hS] at hxO
    exact hxO.2
  have huDiff := (huc.contDiffAt (hC.isOpen_compl.mem_nhds hxc)).differentiableAt (by simp)
  have hD := fderiv_comp_firstThree_of_differentiable hn huDiff
  change H x = fderiv ℝ (u ∘ firstThree hn) x at hx
  rw [hx, hD]
  constructor
  · rw [splitGradientAtThree_gradientMatrix_comp]
    rfl
  · rw [activeGradientAtThree_apply, splitGradientAtThree_gradientMatrix_comp]
    change fderiv ℝ F (gradientMatrix (fderiv ℝ u (firstThree hn x))) =
      fderiv ℝ (coordinateLiftedQ B) (gradientMatrix (fderiv ℝ u (firstThree hn x)))
    apply hcontact
    have huDiff' := (hU.contDiffAt (hC.isOpen_compl.mem_nhds hxc)).differentiableAt (by simp)
    have h := B.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      (firstThree hn x) huDiff'.hasFDerivAt
    change HasFDerivAt u _ _ at h
    rw [h.fderiv, ← liftedGradientCoordinates_liftedGradientBlocks B]
    exact mem_image_of_mem _ (mem_image_of_mem _ hxc)

end FatSingularSets
