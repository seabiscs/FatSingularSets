module

public import FatSingularSets.ThreeDimensionalMinimizer
public import FatSingularSets.ProjectedContact
public import FatSingularSets.ProjectionSobolev
public import FatSingularSets.CompactCantorSlab

@[expose] public section

/-! The construction and the sufficient Sobolev range in all dimensions. -/

open Metric Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal Topology
open FatSingularSets.CellMap FatSingularSets.CellCutoff
open FatSingularSets.ModelMap (Vec3)

namespace FatSingularSets

private theorem gradientMatrix_norm_coordinateLiftedMap {l m N : ℕ}
    (B : OrthonormalBasis (Fin N) ℝ (LiftedTarget l m)) {U : Vec3 → CellQuadratic.Target l m}
    {x : Vec3} (h : DifferentiableAt ℝ (liftedMap U) x) :
    ‖gradientMatrix (fderiv ℝ (coordinateLiftedMap B U) x)‖ =
      ‖liftedGradientBlocks (fderiv ℝ (liftedMap U) x)‖ := by
  let _ : NormedSpace ℝ (LiftedTarget l m) := inferInstance
  have hh := B.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x h.hasFDerivAt
  change HasFDerivAt (coordinateLiftedMap B U) _ x at hh
  rw [hh.fderiv, ← liftedGradientCoordinates_liftedGradientBlocks B, LinearIsometryEquiv.norm_map]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- The singular minimizer of Theorem 1.1 in all dimensions, with the sufficient
Sobolev range. The converse Sobolev implication is a separate estimate. -/
theorem exists_quantitative_fat_singular_minimizer :
  ∀ (s α : ℝ), 0 < s → s < 1 → 0 < α → α < (1 - s) / 2 →
  ∃ (N : ℕ) (ν L c d₀ : ℝ), 0 < N ∧ 0 < ν ∧ ν ≤ L ∧ 1 ≤ c ∧ 0 < d₀ ∧ d₀ < 1 ∧
    1 / (1 - s) ≤ N ∧ 1 / (1 - s) ≤ L / ν ∧
    ∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (F : GradientMatrix N n → ℝ) (C : Set (Euclidean 3))
        (u : Euclidean n → Euclidean N)
        (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N) (M : ℝ≥0),
        let Ω := ball (0 : Euclidean n) 2
        let S := Ω ∩ firstThree hn ⁻¹' C
        let d := (n : ℝ) - 3 + s
        IsUniformlyConvexIntegrand ν L F ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
        C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
        C ⊆ ball (0 : Euclidean 3) 1 ∧
        (∃ (a b : Euclidean 3), b ≠ 0 ∧ C ⊆ range (fun t : ℝ => a + t • b)) ∧
        HolderOnWith M (Real.toNNReal (1 - α)) u (closedBall 0 2) ∧
        IsUniqueDirichletMinimizer F Ω u H ∧
        singularSet Ω H = S ∧ 0 < μH[d] S ∧ μH[d] S < ⊤ ∧
        dimH S = ENNReal.ofReal d ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) u (Ω \ S) ∧ (∀ x ∈ S, ¬ DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Ω, let r := infDist (firstThree hn x) C
          0 < r → r ≤ d₀ →
          1 / (c * r ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
          ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c / r ^ α) ∧
        (∀ q : ℝ, 1 ≤ q → q < (3 - s) / (1 + α) → MemW2p (ENNReal.ofReal q) Ω u) ∧
        (∀ x ∈ S, ∀ θ D : ℝ, 1 - α < θ → 0 ≤ D →
          ¬ ∀ᶠ y in 𝓝 x, dist (u y) (u x) ≤ D * dist y x ^ θ) ∧
        C ⊆ closedBall (0 : Euclidean 3) (2 / 3) ∧
        C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))) ∧
        ∃ A : Set (Euclidean n), IsCompact A ∧ volume A = 0 ∧ 0 < μH[(n - 3 : ℕ) + s] A ∧
          ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1 := by
  intro s α hs hs₁ hα hα'
  obtain ⟨l, m, R, K, T, ε, μ, δ, c₁, cLower, cUpper, hl, hR, hK, hT, hε, _, _, hm, hφ,
    hC₀, hC, hperf, hdisc, hCb, hUsmooth, hUnodiff, ⟨M, hM⟩, ⟨c, hc, hg⟩, ν, L, G, hν, hνL, hlL, hG, hess,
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
  let u₃ := coordinateLiftedMap B U
  let F₃ := coordinateContactIntegrand B G
  let d₀ := min (1 / 2 : ℝ) (((4 * R - 1) * r) / 2)
  have hN : 0 < N := by dsimp only [N]; omega
  have hRr : 0 < (4 * R - 1) * r := by
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := hm.copies_ge; omega)
    exact mul_pos (by linarith only [hR]) (Real.rpow_pos_of_pos hm₀ _)
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by linarith only [hRr])
  have hd₀₁ : d₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hd₀' : d₀ < (4 * R - 1) * r :=
    (min_le_right _ _).trans_lt (by linarith only [hRr])
  have ht : 1 / 2 ≤ T := by linarith only [hT]
  have hτ : 1 ≤ transitionScale T ε := (show 1 ≤ T by linarith only [hT]).trans
    (le_transitionScale (by linarith only [hT]) hε.le)
  have hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ :=
    contDiffOn_cellIterationLimit l m hs hα hα' hm.copies_ge hR hK ht hε hτ hφ
      hm.separation hm.collar
  have hu₃ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) u₃ Cᶜ :=
    B.repr.toContinuousLinearEquiv.contDiff.comp_contDiffOn hUsmooth
  have hUdiff (x : Vec3) (hx : x ∈ Cᶜ) : DifferentiableAt ℝ U x :=
    (hU.contDiffAt (hC.isClosed.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  have hLiftDiff (x : Vec3) (hx : x ∈ Cᶜ) : DifferentiableAt ℝ (liftedMap U) x :=
    (hUsmooth.contDiffAt (hC.isClosed.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  have hu₃diff (x : Vec3) (hx : x ∈ Cᶜ) : DifferentiableAt ℝ u₃ x :=
    (hu₃.contDiffAt (hC.isClosed.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  have hg₀ : ∀ x : Vec3, 0 < infDist x C → infDist x C ≤ d₀ →
      1 / (c * infDist x C ^ α) ≤ ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ∧
        ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ≤ c / infDist x C ^ α :=
    fun x h hx => hg x h (hx.trans_lt hd₀')
  have hLift := lifted_gradient_growth hc hα.le hd₀₁.le hUdiff hg₀
  have h₃pow (x : Vec3) (hx : x ∈ ball 0 2) (hx₀ : 0 < infDist x C)
      (hx₁ : infDist x C ≤ d₀) :
      1 / ((c + 4) * infDist x C ^ α) ≤ ‖gradientMatrix (fderiv ℝ u₃ x)‖ ∧
        ‖gradientMatrix (fderiv ℝ u₃ x)‖ ≤ (c + 4) / infDist x C ^ α := by
    rw [gradientMatrix_norm_coordinateLiftedMap B (hLiftDiff x
      (fun h => (infDist_zero_of_mem h).not_gt hx₀))]
    exact hLift x hx hx₀ hx₁
  have h₃blow (x : Vec3) (hx : x ∈ C) :
      Tendsto (fun z => ‖fderiv ℝ u₃ z‖) (𝓝[Cᶜ] x) atTop := by
    have hxB : x ∈ ball (0 : Vec3) 2 := ball_subset_ball (by norm_num) (hCb hx)
    have hfilter : 𝓝[(ball (0 : Vec3) 2) \ C] x = 𝓝[Cᶜ] x :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxB))
    rw [← hfilter]
    refine tendsto_norm_of_inv_infDist_bound hC.isClosed hC₀ hα
      (show 0 < 2 * (c + 4) by linarith only [hc]) hd₀ ?_ hx
    intro y hy hy₀ hy'
    have hpow := (h₃pow y hy hy₀ hy').1.trans (norm_gradientMatrix_le_two_mul (fderiv ℝ u₃ y))
    rw [show (2 * (c + 4)) * infDist y C ^ α = ((c + 4) * infDist y C ^ α) * 2 by ring, ← div_div]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hpow])
  have h₃holder : HolderOnWith M (Real.toNNReal (1 - α)) u₃ (closedBall 0 2) := by
    intro x hx y hy
    change edist (B.repr (liftedMap U x)) (B.repr (liftedMap U y)) ≤ _
    rw [B.repr.isometry.edist_eq]
    exact hM x hx y hy
  have h₃nodiff (x : Vec3) (hx : x ∈ C) : ¬ DifferentiableAt ℝ u₃ x := by
    intro hud
    apply hUnodiff x hx
    have H := B.repr.symm.toContinuousLinearEquiv.differentiableAt.comp x hud
    have heq : B.repr.symm ∘ u₃ = liftedMap U := by
      funext y
      exact B.repr.symm_apply_apply _
    exact heq ▸ H
  obtain ⟨hF, hFcontact⟩ := coordinateContactIntegrand_spec B hν hνL hG hess hcontact
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  let e : Vec3 := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
  have hline : C ⊆ range (fun t : ℝ => t • e) :=
    (nested_cantor_properties _ he hm.copies_ge hR hm.separation).2.2.2.2.2
  have he₀ : e ≠ 0 := norm_pos_iff.mp (by simpa only [e, he] using (zero_lt_one : (0 : ℝ) < 1))
  have hcrit : 1 / (1 - s) ≤ (l : ℝ) := by
    rw [div_le_iff₀ (sub_pos.mpr hs₁)]
    nlinarith only [hl.2.2, mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) l)]
  have hlN : l ≤ N := by
    have hc : l ≤ (l + 2).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      omega
    have hm₀ := hm.copies_ge
    have : (l + 2).choose 2 + 3 ≤ m * ((l + 2).choose 2 + 3) :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [N]
    omega
  have hratio : (l : ℝ) ≤ max L 1 / min ν 1 := by
    rw [le_div_iff₀ (lt_min hν one_pos)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (min_le_right _ _)).trans
      (hlL.trans (le_max_left _ _))
  refine ⟨N, min ν 1, max L 1, c + 4, d₀, hN, lt_min hν one_pos,
    (min_le_right _ _).trans (le_max_right _ _), by linarith only [hc], hd₀, hd₀₁, hcrit.trans (by exact_mod_cast hlN), hcrit.trans hratio, ?_⟩
  intro n hn
  let Ω := ball (0 : Euclidean n) 2
  let S := Ω ∩ firstThree hn ⁻¹' C
  let u := u₃ ∘ firstThree hn
  have hsub : Ω \ S = Ω \ (firstThree hn ⁻¹' C) := by
    ext x
    change (x ∈ Ω ∧ ¬ (x ∈ Ω ∧ x ∈ firstThree hn ⁻¹' C)) ↔
      (x ∈ Ω ∧ x ∉ firstThree hn ⁻¹' C)
    tauto
  have hO : IsOpen (Ω \ S) := by
    rw [hsub]
    exact isOpen_ball.sdiff (hC.isClosed.preimage (lipschitzWith_firstThree hn).continuous)
  let d := (n : ℝ) - 3 + s
  have hdimcast : (s + (n - 3 : ℕ) : ℝ) = d := by
    dsimp only [d]
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
    ring
  obtain ⟨hpos, hfinite, hdim⟩ : 0 < μH[d] S ∧ μH[d] S < ⊤ ∧ dimH S = ENNReal.ofReal d := by
    rw [← hdimcast]
    have hS : S = {x : Euclidean n | WithLp.toLp 2 (fun i : Fin 3 => x (Fin.castLE hn i)) ∈ C ∧
        x ∈ ball 0 2} := by
      ext x
      change (x ∈ Ω ∧ firstThree hn x ∈ C) ↔ (firstThree hn x ∈ C ∧ x ∈ Ω)
      exact and_comm
    rw [hS]
    exact hausdorff_measure_cantor_slab_pos_finite hn e he hs hα' hm.copies_ge hR hm.separation
  have hnull : volume S = 0 := by
    apply volume_eq_zero_of_dimH_lt
    rw [hdim, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (show 0 < n by omega))).mpr
      (by dsimp only [d]; linarith only [hs₁])
  have hq : ∀ q : ℝ, 1 ≤ q → q < (3 - s) / (1 + α) → MemW2p (ENNReal.ofReal q) Ω u := by
    intro q hq hq'
    exact memW2p_comp_firstThree_ball hn (by simpa using ENNReal.ofReal_le_ofReal hq)
      (memW2p_coordinateCellIteration l m B hs hα hα' hm.copies_ge hR hK ht hε hτ hφ
        hm.separation hm.collar hq hq')
  have hq₂ : (2 : ℝ) < (3 - s) / (1 + α) := by
    apply (lt_div_iff₀ (by positivity)).2
    linarith only [hα']
  have hu₂ : MemW2p 2 Ω u := by simpa only [ENNReal.ofReal_ofNat] using hq 2 (by norm_num) hq₂
  obtain ⟨H, _, hH, _⟩ := hu₂
  obtain ⟨hF₀, hzero, hder, hmin⟩ := unique_dirichlet_minimizer_normalized_projectedContact
    hn B (Ω := Ω) isBounded_ball hH hF
    (ae_projected_coordinate_contact hn B isOpen_ball hC.isClosed hnull hUsmooth hH.2.2
      (fun X hX => (hFcontact X hX).2))
  have hu : ContDiffOn ℝ (↑(⊤ : ℕ∞)) u (Ω \ S) := by
    rw [hsub]
    exact (contDiffOn_comp_firstThree hn hu₃).mono (sdiff_subset_compl _ _)
  refine ⟨recenterIntegrand (liftIntegrand hn F₃) 0, C, u, H, M, hF₀, hzero, hder,
    hC₀, hC, hperf, hdisc, hCb, ⟨0, e, he₀, by simpa only [zero_add] using hline⟩,
    holderOnWith_comp_firstThree hn h₃holder, hmin, ?_, hpos, hfinite, hdim,
    hu, ?_, ?_, hq, ?_, ?_⟩
  · apply singularSet_eq_of_fderiv_blowup isOpen_ball hnull inter_subset_left hO hH.2.2
      (hu.of_le (by simp))
    intro x hx
    rw [hsub]
    exact tendsto_norm_fderiv_comp_firstThree hn hu₃diff (h₃blow _ hx.2)
  · intro x hx
    exact fun h => h₃nodiff _ hx.2 ((differentiableAt_comp_firstThree_iff hn).1 h)
  · intro x hx
    dsimp only
    intro hdist hdist'
    have hproj : firstThree hn x ∈ ball (0 : Vec3) 2 :=
      mem_ball_zero_iff.mpr ((norm_firstThree_le hn x).trans_lt (mem_ball_zero_iff.mp hx))
    have hxC : firstThree hn x ∈ Cᶜ := fun h => (infDist_zero_of_mem h).not_gt hdist
    change 1 / ((c + 4) * infDist (firstThree hn x) C ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
      ‖gradientMatrix (fderiv ℝ u x)‖ ≤ (c + 4) / infDist (firstThree hn x) C ^ α
    rw [fderiv_comp_firstThree_of_differentiable hn (hu₃diff _ hxC),
      norm_gradientMatrix_comp_firstThree]
    exact h₃pow _ hproj hdist hdist'
  · intro x hx θ D hθ hD hbad
    let z := firstThree hn x
    let j (y : Vec3) := x + firstThreeSection hn (y - z)
    have hj : Tendsto j (𝓝 z) (𝓝 x) := by
      have hh : Continuous j := continuous_const.add
        ((firstThreeSection hn).continuous.comp (continuous_id.sub continuous_const))
      simpa only [j, sub_self, map_zero, add_zero] using hh.tendsto z
    apply (cellIterationLimit_pointwise_sharpness l m (μ := μ) hs hα hα' hm.copies_ge hR hK ht
      hε hτ hφ hm.separation hm.collar z hx.2).2 θ D hθ hD
    filter_upwards [hj.eventually hbad] with y hy
    have heq : firstThree hn (j y) = y := by
      rw [← firstThreeCLM_apply, show j y = x + firstThreeSection hn (y - z) from rfl,
        map_add, firstThreeCLM_section, firstThreeCLM_apply, show firstThree hn x = z from rfl,
        add_sub_cancel]
    have hdist : dist (j y) x = dist y z := by
      simp only [j, dist_eq_norm, add_sub_cancel_left, norm_firstThreeSection]
    change dist (B.repr (liftedMap U (firstThree hn (j y)))) (B.repr (liftedMap U z)) ≤ _ at hy
    rw [heq, B.repr.isometry.dist_eq, hdist, dist_eq_norm] at hy
    rw [dist_eq_norm]
    exact (WithLp.norm_fst_le _ (liftedMap U y - liftedMap U z)).trans hy
  · obtain ⟨hb, A, ha, hAn, hp, hgeom⟩ :=
      exists_compactCantorSlab hn e he hs hα' hα hm.copies_ge hR hm.separation
    refine ⟨hb, hline, A, ha, hAn, ?_, hgeom⟩
    rwa [add_comm]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- The singular minimizer of Theorem 1.1 in all dimensions, with the sufficient
Sobolev range. The converse Sobolev implication is a separate estimate. -/
theorem exists_fat_singular_minimizer_sufficient_range :
  ∀ (s α : ℝ), 0 < s → s < 1 → 0 < α → α < (1 - s) / 2 →
  ∃ (N : ℕ) (ν L c d₀ : ℝ), 0 < N ∧ 0 < ν ∧ ν ≤ L ∧ 1 ≤ c ∧ 0 < d₀ ∧ d₀ < 1 ∧
    ∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (F : GradientMatrix N n → ℝ) (C : Set (Euclidean 3))
        (u : Euclidean n → Euclidean N)
        (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N) (M : ℝ≥0),
        let Ω := ball (0 : Euclidean n) 2
        let S := Ω ∩ firstThree hn ⁻¹' C
        let d := (n : ℝ) - 3 + s
        IsUniformlyConvexIntegrand ν L F ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
        C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
        C ⊆ ball (0 : Euclidean 3) 1 ∧
        (∃ (a b : Euclidean 3), b ≠ 0 ∧ C ⊆ range (fun t : ℝ => a + t • b)) ∧
        HolderOnWith M (Real.toNNReal (1 - α)) u (closedBall 0 2) ∧
        IsUniqueDirichletMinimizer F Ω u H ∧
        singularSet Ω H = S ∧ 0 < μH[d] S ∧ μH[d] S < ⊤ ∧
        dimH S = ENNReal.ofReal d ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) u (Ω \ S) ∧ (∀ x ∈ S, ¬ DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Ω, let r := infDist (firstThree hn x) C
          0 < r → r ≤ d₀ →
          1 / (c * r ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
          ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c / r ^ α) ∧
        (∀ q : ℝ, 1 ≤ q → q < (3 - s) / (1 + α) → MemW2p (ENNReal.ofReal q) Ω u) ∧
        C ⊆ closedBall (0 : Euclidean 3) (2 / 3) ∧
        C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))) ∧
        ∃ A : Set (Euclidean n), IsCompact A ∧ volume A = 0 ∧ 0 < μH[(n - 3 : ℕ) + s] A ∧
          ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1 := by
  intro s α hs hs₁ hα hα'
  obtain ⟨N, ν, L, c, d₀, hN, hν, hL, hc, hd, hd', _, _, h⟩ :=
    exists_quantitative_fat_singular_minimizer s α hs hs₁ hα hα'
  refine ⟨N, ν, L, c, d₀, hN, hν, hL, hc, hd, hd', fun n hn => ?_⟩
  obtain ⟨F, C, u, G, M, hF, hf, hf', hC, hcomp, hp, ht, hb, hline, hH, hm, hS,
    hpos, hfin, hdim, hu, hnd, hpow, hq, _, hgeom⟩ := h n hn
  exact ⟨F, C, u, G, M, hF, hf, hf', hC, hcomp, hp, ht, hb, hline, hH, hm, hS,
    hpos, hfin, hdim, hu, hnd, hpow, hq, hgeom⟩

end FatSingularSets
