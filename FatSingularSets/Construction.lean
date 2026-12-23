module

public import FatSingularSets.CellComparisonComplete
public import FatSingularSets.IterationParameterChoice
public import FatSingularSets.IterationHolder
public import FatSingularSets.IterationNonDifferentiability

@[expose] public section

/-! The actual Cantor construction and smooth contact integrand, with all
cell and iteration parameters selected as functions of the exponents. -/

open Metric Set
open scoped ContDiff NNReal
open FatSingularSets.CellMap FatSingularSets.CellCutoff
open FatSingularSets.CellQuadratic (GradientBlocks)
open FatSingularSets.ModelMap (Vec3)

namespace FatSingularSets

set_option synthInstance.maxHeartbeats 100000 in
/-- Construction of the base map and its smooth integrand. This records the
geometric and pointwise conclusions before the Sobolev and minimality arguments. -/
theorem exists_cantor_contact_construction {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hα' : α < (1 - s) / 2) :
    ∃ (l m : ℕ) (R K T ε μ δ c₁ cLower cUpper : ℝ),
      ConeComparison.IsModelOrder (s / 2 + α) l ∧
      8 ≤ R ∧ 8 ≤ K ∧ 4 ≤ T ∧ 0 < ε ∧ 0 < μ ∧ 0 < δ ∧
      IterationSizeChoice l m s α R K T ε μ δ c₁ cLower cUpper ∧
      let r := lengthScale s m
      let Λ := gradientScale s α m
      let γ := s / 2 + α
      let U₀ := initialProfile l m R K γ
      let U₁ := firstReplacement l m R K γ T ε μ r Λ
      let U := iterationLimit r (r * Λ) (center m) U₀ U₁
      let C := cantorNested R r (center m)
      let J := liftedGradientImage U C
      let P := liftedQ l m
      (∀ i : Fin m, Function.Injective (phi R i)) ∧
      C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
      C ⊆ ball (0 : Vec3) 1 ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞)) (liftedMap U) Cᶜ ∧
      (∀ x ∈ C, ¬ DifferentiableAt ℝ (liftedMap U) x) ∧
      (∃ M : ℝ≥0, HolderOnWith M (Real.toNNReal (1 - α)) (liftedMap U) (closedBall 0 2)) ∧
      (∃ c : ℝ, 1 ≤ c ∧ ∀ x : Vec3, 0 < infDist x C → infDist x C < (4 * R - 1) * r →
        1 / (c * infDist x C ^ α) ≤ ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ∧
        ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ≤ c / infDist x C ^ α) ∧
      ∃ (ν L : ℝ) (G : LiftedGradientSpace (GradientBlocks l m) → ℝ),
        0 < ν ∧ ν ≤ L ∧ (l : ℝ) ≤ L ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
        (∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
          fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2) ∧
        ∀ x ∈ J, G x = P x ∧ fderiv ℝ G x = fderiv ℝ P x := by
  let γ := s / 2 + α
  have hγ : 0 < γ := by dsimp [γ]; linarith only [hs, hα]
  have hγ' : γ < 1 / 2 := by dsimp [γ]; linarith only [hα']
  let l := ConeComparison.modelOrder γ hγ'
  have hl : ConeComparison.IsModelOrder γ l := ConeComparison.modelOrder_spec γ hγ'
  obtain ⟨R, K, T, ε, μ, δ, c₁, cLower, cUpper, _, hR, hK, hT, hε, _, hμ, _, hδ, _, h₁, hLower,
    hUpper, hCell⟩ := NearComparison.exists_uniformCellBounds hl.2.1 hl.1 hγ hγ' hl.2.2
  obtain ⟨m, hm, hφ, hContact⟩ := exists_cellIteration_contactIntegrand_of_uniformSingleCell l
    ((by decide : 2 ≤ 8).trans hl.2.1) hs hα hα' hR hK hT hε hμ.le hδ h₁ hLower hUpper hCell
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hC₀, hC, hCperf, hCdis, hCb, _⟩ := nested_cantor_properties _ he hm.copies_ge hR hm.separation
  have hT₀ : 0 ≤ T := by linarith only [hT]
  have hT' : 1 / 2 ≤ T := by linarith only [hT]
  have hS : 1 ≤ transitionScale T ε := (show 1 ≤ T by linarith only [hT]).trans
    (le_transitionScale hT₀ hε.le)
  have hν : 0 ≤ μ * etaFrozen (transitionScale T ε) :=
    mul_nonneg hμ.le ((zero_le_one.trans hS).trans (etaFrozen_mem_Icc hS).1)
  have hδ' := hm.marker_admissible hs hα hδ
  refine ⟨l, m, R, K, T, ε, μ, δ, c₁, cLower, cUpper, hl, hR, hK, hT, hε, hμ, hδ, hm,
    hφ, hC₀, hC, hCperf, hCdis, hCb, ?_, ?_, ?_, ?_, hContact⟩
  · have hU := contDiffOn_cellIterationLimit l m (μ := μ) hs hα hα' hm.copies_ge hR hK hT'
      hε hS hφ hm.separation hm.collar
    exact WithLp.contDiff_toLp.comp_contDiffOn
      (hU.prodMk contDiff_readoutPolynomial.contDiffOn)
  · intro x hx
    apply not_differentiableAt_liftedMap
    exact not_differentiableAt_cellIterationLimit_on_cantor l m hs hα hα' hm.copies_ge
      hR hK hT' hε hS hφ hm.separation hm.collar x hx
  · obtain ⟨M, hM, hh⟩ := liftedCellIterationLimit_holder_closedBall l m (μ := μ) hs hα hα'
      hm.copies_ge hR hK hT' hε hS hφ hm.separation hm.collar
    have hexp : 0 ≤ 1 - α := by linarith only [hs, hα']
    refine ⟨NNReal.mk M hM, fun x hx y hy => ?_⟩
    have hh' := ENNReal.ofReal_le_ofReal (hh x hx y hy)
    rw [← dist_eq_norm, ENNReal.ofReal_mul hM,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hexp,
      ← edist_dist, ← edist_dist, ENNReal.ofReal_eq_coe_nnreal hM] at hh'
    simpa only [Real.coe_toNNReal _ hexp] using hh'

  · obtain ⟨_, _, hlow, hupp⟩ := (hCell hm.copies_ge).2
    apply iteration_gradient_growth l m hs hα hα' hm.copies_ge hR hK hT' hε hS hφ
      hm.separation hm.collar (one_div_pos.mpr (zero_lt_one.trans_le hLower))
      (zero_lt_one.trans_le hUpper) hν hδ'
    · intro y hy ξ hξ
      exact hlow y ξ (stoppingExterior_ne_center (by linarith only [hR]) hy.1) hξ
        (mem_ball_zero_iff.mp hy.2).le
    · intro y hy ξ hξ
      exact hupp y ξ (stoppingExterior_ne_center (by linarith only [hR]) hy.1) hξ

/-- The extra readout contributes a bounded gradient on the construction
ball and preserves the two pointwise powers for the lifted map. -/
theorem lifted_gradient_growth {l m : ℕ} {U : Vec3 → CellQuadratic.Target l m}
    {C : Set Vec3} {α c d₀ : ℝ} (hc : 1 ≤ c) (hα : 0 ≤ α) (hd₀ : d₀ ≤ 1)
    (hu : ∀ x ∈ Cᶜ, DifferentiableAt ℝ U x)
    (hg : ∀ x : Vec3, 0 < infDist x C → infDist x C ≤ d₀ →
      1 / (c * infDist x C ^ α) ≤ ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ∧
        ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ≤ c / infDist x C ^ α) :
    ∀ x ∈ ball (0 : Vec3) 2, 0 < infDist x C → infDist x C ≤ d₀ →
      1 / ((c + 4) * infDist x C ^ α) ≤ ‖liftedGradientBlocks (fderiv ℝ (liftedMap U) x)‖ ∧
        ‖liftedGradientBlocks (fderiv ℝ (liftedMap U) x)‖ ≤ (c + 4) / infDist x C ^ α := by
  intro x hx hd hd'
  have hxC : x ∈ Cᶜ := fun h => (infDist_zero_of_mem h).not_gt hd
  rw [liftedGradientBlocks_fderiv (hu x hxC)]
  let A := gradientBlocksOfDerivative l m (fderiv ℝ U x)
  let d := infDist x C ^ α
  have hdpos : 0 < d := Real.rpow_pos_of_pos hd _
  have hd₁ : d ≤ 1 := Real.rpow_le_one (infDist_nonneg) (hd'.trans hd₀) hα
  have hnormP : ‖readoutMatrix x‖ ≤ 4 := by
    have h := (readoutMatrix_norm_and_E₂ x).1
    have hxnorm := (mem_ball_zero_iff.mp hx).le
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)).mp
    rw [h]
    have hn := pow_le_pow_left₀ (norm_nonneg x) hxnorm 2
    linarith only [hn]
  obtain ⟨hl, hh⟩ := hg x hd hd'
  have hl' : 1 / ((c + 4) * d) ≤ 1 / (c * d) :=
    one_div_le_one_div_of_le (mul_pos (zero_lt_one.trans_le hc) hdpos)
      (mul_le_mul_of_nonneg_right (by linarith) hdpos.le)
  constructor
  · exact (hl'.trans hl).trans (WithLp.norm_fst_le _ (WithLp.toLp 2 (A, readoutMatrix x)))
  · have hb : ‖liftedGradient (fun z => gradientBlocksOfDerivative l m (fderiv ℝ U z)) x‖ ≤
        ‖A‖ + ‖readoutMatrix x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖A‖ ^ 2 + ‖readoutMatrix x‖ ^ 2 ≤ _
      nlinarith only [mul_nonneg (norm_nonneg A) (norm_nonneg (readoutMatrix x))]
    calc
      _ ≤ ‖A‖ + ‖readoutMatrix x‖ := hb
      _ ≤ c / d + 4 := add_le_add hh hnormP
      _ ≤ _ := by
        change c / d + 4 ≤ (c + 4) / d
        rw [add_div]
        have hfour : 4 ≤ (4 : ℝ) / d := (le_div_iff₀ hdpos).2 (by linarith only [hd₁])
        exact add_le_add le_rfl hfour

end FatSingularSets
