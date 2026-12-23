module

public import FatSingularSets.LocalStationarity
public import FatSingularSets.SmoothCurvature
public import FatSingularSets.ProductHausdorff

@[expose] public section

/-!
# Dimension lifting of the normalized integrand

The active columns are the first three columns. A squared norm on the
other columns gives dimension-independent ellipticity.
-/

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

/-- Isometric splitting of the first three columns from the others. -/
noncomputable def splitGradientAtThree {N n : ℕ} (hn : 3 ≤ n) :
    GradientMatrix N n ≃ₗᵢ[ℝ] WithLp 2 (GradientMatrix N 3 × GradientMatrix N (n - 3)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((Equiv.prodCongr (Equiv.refl (Fin N))
      ((finCongr (Nat.add_sub_of_le hn).symm).trans finSumFinEquiv.symm)).trans
        (Equiv.prodSumDistrib (Fin N) (Fin 3) (Fin (n - 3))))).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : (Fin N × Fin 3) ⊕ (Fin N × Fin (n - 3)) => ℝ))

theorem splitGradientAtThree_fst_apply {n N : ℕ} (hn : 3 ≤ n) (z : GradientMatrix N n)
    (i : Fin N) (j : Fin 3) :
    (splitGradientAtThree hn z).fst (i, j) = z (i, Fin.castLE hn j) := by
  rw [splitGradientAtThree, LinearIsometryEquiv.trans_apply]
  change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ _) z) (Sum.inl (i, j)) = _
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  congr 1

/-- The extension of a three-dimensional integrand to all columns. -/
noncomputable def liftIntegrand {n N : ℕ} (hn : 3 ≤ n) (F : GradientMatrix N 3 → ℝ)
    (z : GradientMatrix N n) : ℝ :=
  F (splitGradientAtThree hn z).fst + ‖(splitGradientAtThree hn z).snd‖ ^ 2 / 2

/-- Quantitative ellipticity of the lifted integrand, uniformly in the source dimension. -/
theorem IsUniformlyConvexIntegrand.liftIntegrand {n N : ℕ} (hn : 3 ≤ n)
    {F : GradientMatrix N 3 → ℝ} {ν L : ℝ} (hF : IsUniformlyConvexIntegrand ν L F) :
    IsUniformlyConvexIntegrand (min ν 1) (max L 1) (liftIntegrand hn F) := by
  let E := splitGradientAtThree (N := N) hn
  let A := (WithLp.fstL 2 ℝ (GradientMatrix N 3) (GradientMatrix N (n - 3))).comp
    E.toContinuousLinearMap
  let B := (WithLp.sndL 2 ℝ (GradientMatrix N 3) (GradientMatrix N (n - 3))).comp
    E.toContinuousLinearMap
  let q := fun x : GradientMatrix N (n - 3) => (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hq : ContDiff ℝ (↑(⊤ : ℕ∞)) q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have he : FatSingularSets.liftIntegrand hn F = (F ∘ A) + q ∘ B := by
    funext z
    change F (E z).fst + ‖(E z).snd‖ ^ 2 / 2 =
      F (E z).fst + (1 / 2 : ℝ) * ‖(E z).snd‖ ^ 2
    ring
  have hF₂ := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hq₂ := hq.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [he]
  refine ⟨lt_min hF.1 one_pos, (min_le_right _ _).trans (le_max_right _ _),
    (hF.2.2.1.comp A.contDiff).add (hq.comp B.contDiff), ?_⟩
  intro z ξ
  rw [iteratedFDeriv_add_apply (hF₂.comp A.contDiff).contDiffAt (hq₂.comp B.contDiff).contDiffAt,
    A.iteratedFDeriv_comp_right hF₂ z le_rfl, B.iteratedFDeriv_comp_right hq₂ z le_rfl]
  simp only [add_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hqd (x v : GradientMatrix N (n - 3)) : iteratedFDeriv ℝ 2 q x (fun _ => v) = ‖v‖ ^ 2 := by
    have hh := iteratedFDeriv_const_smul_apply (a := (1 / 2 : ℝ))
      (x := x) (contDiff_norm_sq ℝ (n := (2 : WithTop ℕ∞))).contDiffAt
    change iteratedFDeriv ℝ 2 ((1 / 2 : ℝ) • (fun x : GradientMatrix N (n - 3) => ‖x‖ ^ 2)) x
      (fun _ => v) = _
    rw [hh, smul_apply, smul_eq_mul, iteratedFDeriv_two_apply, hessian_norm_sq_apply]
    ring
  rw [hqd]
  have hn₂ : ‖ξ‖ ^ 2 = ‖A ξ‖ ^ 2 + ‖B ξ‖ ^ 2 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 (E ξ)
    rw [E.norm_map] at h
    exact h
  have hFξ := hF.2.2.2 (A z) (A ξ)
  rw [hn₂]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right (min_le_left ν 1) (sq_nonneg ‖A ξ‖)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right ν 1) (sq_nonneg ‖B ξ‖)
    linarith only [hFξ.1, h₁, h₂]
  · have h₁ := mul_le_mul_of_nonneg_right (le_max_left L 1) (sq_nonneg ‖A ξ‖)
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right L 1) (sq_nonneg ‖B ξ‖)
    linarith only [hFξ.2, h₁, h₂]

/-- The active-column projection of the gradient matrix. -/
noncomputable def activeGradientAtThree {N n : ℕ} (hn : 3 ≤ n) :
    GradientMatrix N n →L[ℝ] GradientMatrix N 3 :=
  (WithLp.fstL 2 ℝ (GradientMatrix N 3) (GradientMatrix N (n - 3))).comp
    (splitGradientAtThree hn).toContinuousLinearMap

theorem activeGradientAtThree_apply {N n : ℕ} (hn : 3 ≤ n) (z : GradientMatrix N n) :
    activeGradientAtThree hn z = (splitGradientAtThree hn z).fst := rfl

/-- At every matrix supported on the active columns the added quadratic
term has zero derivative. -/
theorem fderiv_liftIntegrand_of_snd_zero {n N : ℕ} (hn : 3 ≤ n)
    {F : GradientMatrix N 3 → ℝ} {z : GradientMatrix N n}
    (hF : DifferentiableAt ℝ F (activeGradientAtThree hn z))
    (hz : (splitGradientAtThree hn z).snd = 0) :
    fderiv ℝ (liftIntegrand hn F) z =
      (fderiv ℝ F (activeGradientAtThree hn z)).comp (activeGradientAtThree hn) := by
  let A := activeGradientAtThree (N := N) hn
  let B := (WithLp.sndL 2 ℝ (GradientMatrix N 3) (GradientMatrix N (n - 3))).comp
    (splitGradientAtThree hn).toContinuousLinearMap
  let q := fun x : GradientMatrix N (n - 3) => ‖x‖ ^ 2
  have hqC : ContDiff ℝ 1 q := contDiff_norm_sq ℝ
  have hq : DifferentiableAt ℝ q (B z) := hqC.differentiable (by simp) _
  have hB : B z = 0 := hz
  have hq₀ : fderiv ℝ q (B z) = 0 := by
    rw [hB, show q = (fun x : GradientMatrix N (n - 3) => ‖x‖ ^ 2) from rfl,
      fderiv_norm_sq_apply, map_zero, smul_zero]
  have hF' := hF.hasFDerivAt.comp z A.hasFDerivAt
  have hq' := (hq.hasFDerivAt.comp z B.hasFDerivAt).const_mul (2 : ℝ)⁻¹
  rw [hq₀, ContinuousLinearMap.zero_comp, smul_zero] at hq'
  have h := hF'.add hq'
  rw [add_zero] at h
  have hLift : HasFDerivAt (liftIntegrand hn F) _ z := h.congr_of_eventuallyEq
    (.of_forall fun x => by
      change F (A x) + q (B x) / 2 = F (A x) + (2 : ℝ)⁻¹ * q (B x)
      ring)
  exact hLift.fderiv

end FatSingularSets
