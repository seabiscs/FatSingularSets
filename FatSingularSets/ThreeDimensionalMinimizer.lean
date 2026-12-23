module

public import FatSingularSets.Construction
public import FatSingularSets.LiftedCoordinates
public import FatSingularSets.ProjectionLift
public import FatSingularSets.SingularSetIdentification

@[expose] public section

/-! The three-dimensional normalized minimizer obtained from the constructed
contact integrand. -/

open Metric Set MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology
open FatSingularSets.CellMap FatSingularSets.CellCutoff
open FatSingularSets.ModelMap (Vec3)

namespace FatSingularSets

theorem norm_gradientMatrix_le_two_mul {N : ℕ} (A : Vec3 →L[ℝ] Euclidean N) :
    ‖gradientMatrix A‖ ≤ 2 * ‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ ij : Fin N × Fin 3, (gradientMatrix A ij) ^ 2) ≤ _
  rw [Fintype.sum_prod_type' (f := fun i j => (gradientMatrix A (i, j)) ^ 2), Finset.sum_comm]
  change ∑ j : Fin 3, ∑ i : Fin N, (gradientMatrix A (i, j)) ^ 2 ≤ _
  simp only [gradientMatrix_apply, ← EuclideanSpace.real_norm_sq_eq]
  have h (j : Fin 3) : ‖A (PiLp.single 2 j 1)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have hn := A.le_opNorm (PiLp.single 2 j 1)
    rw [PiLp.norm_single, norm_one, mul_one] at hn
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  calc
    _ ≤ ∑ _ : Fin 3, ‖A‖ ^ 2 := Finset.sum_le_sum (fun j _ => h j)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change 3 * ‖A‖ ^ 2 ≤ (2 * ‖A‖) ^ 2
      nlinarith only [sq_nonneg ‖A‖]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- In dimension three the constructed map already gives a normalized
uniformly convex problem with a unique minimizer, smooth away from the
prescribed Cantor set and nowhere differentiable on it. -/
theorem exists_threeDimensional_cantor_minimizer {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hα' : α < (1 - s) / 2) :
    ∃ (N : ℕ) (ν L : ℝ) (F : GradientMatrix N 3 → ℝ) (C : Set Vec3)
      (u : Vec3 → Euclidean N) (H : Vec3 → Vec3 →L[ℝ] Euclidean N) (M : ℝ≥0),
      0 < N ∧ IsUniformlyConvexIntegrand ν L F ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
      C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
      C ⊆ ball (0 : Vec3) 1 ∧ 0 < μH[s] C ∧ μH[s] C < ⊤ ∧ dimH C = ENNReal.ofReal s ∧
      HolderOnWith M (Real.toNNReal (1 - α)) u (closedBall 0 2) ∧
      IsUniqueDirichletMinimizer F (ball 0 2) u H ∧ singularSet (ball 0 2) H = C ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) u Cᶜ ∧
      ∀ x ∈ C, ¬ DifferentiableAt ℝ u x := by
  obtain ⟨l, m, R, K, T, ε, μ, δ, c₁, cLower, cUpper, _, hR, hK, hT, hε, _, _, hm, hφ,
    hC₀, hC, hperf, hdisc, hCb, hUsmooth, hUnodiff, ⟨M, hM⟩, ⟨c, hc, hg⟩, ν, L, G, hν, hνL, _, hG, hess,
    hcontact⟩ := exists_cantor_contact_construction hs hα hα'
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let U := iterationLimit r (r * Λ) (center m) U₀ U₁
  let C := cantorNested R r (center m)
  let N := m * ((l + 2).choose 2 + 3) + 3
  let _ : NormedSpace ℝ (CellQuadratic.Target l m) := inferInstance
  let _ : NormedSpace ℝ (LiftedTarget l m) := inferInstance
  let B := liftedOrthonormalBasis l m
  let u := coordinateLiftedMap B U
  have hN : 0 < N := by dsimp only [N]; omega
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hpos, hfinite⟩ := hausdorff_measure_nested_cantor_pos_finite _ he hs hα' hm.copies_ge hR hm.separation
  have hd : dimH C = ENNReal.ofReal s := dimH_nested_cantor _ he hs hα' hm.copies_ge hR hm.separation
  have hnull : volume C = 0 := by
    apply volume_eq_zero_of_dimH_lt
    rw [hd, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3) |>.mpr
      (by linarith only [hα, hα'])
  have ht : 1 / 2 ≤ T := by linarith only [hT]
  have hτ : 1 ≤ transitionScale T ε := (show 1 ≤ T by linarith only [hT]).trans
    (le_transitionScale (by linarith only [hT]) hε.le)
  obtain ⟨H, hH⟩ := hasW12Gradient_coordinateCellIteration l m B (μ := μ)
    hs hα hα' hm.copies_ge hR hK ht hε hτ hφ hm.separation hm.collar
  have hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ :=
    contDiffOn_cellIterationLimit l m hs hα hα' hm.copies_ge hR hK ht hε hτ hφ
      hm.separation hm.collar
  obtain ⟨hF, hFcontact⟩ := coordinateContactIntegrand_spec B hν hνL hG hess hcontact
  obtain ⟨hF₀, hzero, hder, hmin⟩ := unique_dirichlet_minimizer_normalized_coordinateContact
    B hC.isClosed hnull isOpen_ball isBounded_ball hU hH hF (fun z hz => (hFcontact z hz).2)
  have hu : ContDiffOn ℝ (↑(⊤ : ℕ∞)) u Cᶜ := B.repr.toContinuousLinearEquiv.contDiff.comp_contDiffOn hUsmooth
  refine ⟨N, ν, L, recenterIntegrand (coordinateContactIntegrand B G) 0, C, u, H, M,
    hN, hF₀, hzero, hder, hC₀, hC, hperf, hdisc, hCb, hpos, hfinite, hd, ?_, hmin, ?_, hu, ?_⟩
  · intro x hx y hy
    change edist (B.repr (liftedMap U x)) (B.repr (liftedMap U y)) ≤ _
    rw [B.repr.isometry.edist_eq]
    exact hM x hx y hy
  · have hCS : C ⊆ ball (0 : Vec3) 2 := hCb.trans (ball_subset_ball (by norm_num))
    have hopen : IsOpen (ball (0 : Vec3) 2 \ C) := isOpen_ball.sdiff hC.isClosed
    apply singularSet_eq_of_fderiv_blowup isOpen_ball hnull hCS hopen hH.2.2
      ((hu.of_le (by simp)).mono (sdiff_subset_compl _ _))
    let d₀ := min 1 (((4 * R - 1) * r) / 2)
    have hRr : 0 < (4 * R - 1) * r := by
      have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := hm.copies_ge; omega)
      exact mul_pos (by linarith only [hR]) (Real.rpow_pos_of_pos hm₀ _)
    have hd₀ : 0 < d₀ := lt_min zero_lt_one (by linarith only [hRr])
    have hd₀' : d₀ < (4 * R - 1) * r :=
      (min_le_right _ _).trans_lt (by linarith only [hRr])
    have hg₀ : ∀ x : Vec3, 0 < infDist x C → infDist x C ≤ d₀ →
        1 / (c * infDist x C ^ α) ≤ ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ∧
          ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ≤ c / infDist x C ^ α :=
      fun x h hx => hg x h (hx.trans_lt hd₀')
    have hUdiff (x : Vec3) (hx : x ∈ Cᶜ) : DifferentiableAt ℝ U x :=
      (hU.contDiffAt (hC.isClosed.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
    have hLift := lifted_gradient_growth hc hα.le (min_le_left _ _) hUdiff hg₀
    intro x hx
    apply tendsto_norm_of_inv_infDist_bound hC.isClosed hC₀ hα
      (show 0 < 2 * (c + 4) by linarith only [hc]) hd₀ ?_ hx
    intro y hy hy₀ hy'
    have hyC : y ∈ Cᶜ := fun h => (infDist_zero_of_mem h).not_gt hy₀
    have hyDiff := (hUsmooth.contDiffAt (hC.isClosed.isOpen_compl.mem_nhds hyC)).differentiableAt (by simp)
    have heq : ‖gradientMatrix (fderiv ℝ u y)‖ =
        ‖liftedGradientBlocks (fderiv ℝ (liftedMap U) y)‖ := by
      have h := B.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
        hyDiff.hasFDerivAt
      change HasFDerivAt u _ y at h
      rw [h.fderiv, ← liftedGradientCoordinates_liftedGradientBlocks B,
        LinearIsometryEquiv.norm_map]
    have hbound := norm_gradientMatrix_le_two_mul (fderiv ℝ u y)
    rw [heq] at hbound
    have hpow := (hLift y hy hy₀ hy').1.trans hbound
    change 1 / ((2 * (c + 4)) * infDist y C ^ α) ≤ ‖fderiv ℝ u y‖
    rw [show (2 * (c + 4)) * infDist y C ^ α = ((c + 4) * infDist y C ^ α) * 2 by ring, ← div_div]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hpow])
  · intro x hx hud
    apply hUnodiff x hx
    have H := B.repr.symm.toContinuousLinearEquiv.differentiableAt.comp x hud
    have heq : B.repr.symm ∘ u = liftedMap U := by
      funext y
      exact B.repr.symm_apply_apply _
    exact heq ▸ H

end FatSingularSets
