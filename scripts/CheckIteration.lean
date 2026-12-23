module

import FatSingularSets.PaperIteration
import FatSingularSets.PrescribedRadius
import FatSingularSets.IterationGradientGrowth

/-! Explicit consequences of the iteration for Lemmas 6.1, 6.2 and 6.5.
This check also covers the empty word with a stopping source on the
sphere of radius 4R. The hypotheses on the cell and marker estimates
are supplied by the existence theorem in the final check. -/

open Metric Set Function
open FatSingularSets FatSingularSets.CellMap FatSingularSets.CellCutoff
open FatSingularSets.NearComparison
open FatSingularSets.ModelMap (Vec3)
open scoped ContDiff

namespace IterationAudit

private theorem child {m k : ℕ} {R r : ℝ} {c : Fin m → Vec3}
    (hi : ∀ i, iterationCellMap r c i '' closedBall 0 (4 * R) ⊆ ball 0 1)
    (w : Fin k → Fin m) (i : Fin m) :
    iterationWordMap r c (Fin.snoc w i) '' closedBall 0 (4 * R) ⊆
      iterationWordMap r c w '' ball 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨iterationCellMap r c i x, hi i ⟨x, hx, rfl⟩, ?_⟩
  simp only [iterationWordMap, iterationWordCenter, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, iterationCellMap,
    smul_add, smul_smul, pow_succ, add_assoc]

private theorem closedSupport {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m k : ℕ} {r a R : ℝ} (hr : 0 < r) {c : Fin m → Vec3}
    {v : Vec3 → Y} (hv : tsupport v ⊆ closedBall 0 (2 * R)) (w : Fin k → Fin m) :
    tsupport (iterationCorrectionTerm r a c v w) ⊆
      iterationWordMap r c w '' closedBall 0 (2 * R) := by
  apply closure_minimal (support_iterationCorrectionTerm_subset hr.ne' w
    ((subset_closure : support v ⊆ tsupport v).trans hv))
  rw [iterationWordMap_image_closedBall hr]
  exact isClosed_closedBall

set_option maxHeartbeats 1400000 in
theorem checked_iteration {s α : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hα : 0 < α) (hα' : α < (1 - s) / 2) :
    ∃ (l m : ℕ) (R K T ε μ δ c₁ cLower cUpper : ℝ),
    let γ := s / 2 + α
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let v := U₁ - U₀
    ConeComparison.IsModelOrder γ l ∧ paperRadius ≤ R ∧ 8 ≤ K ∧ 4 ≤ T ∧
    0 < ε ∧ ε < 1 ∧ 0 < μ ∧ μ < 1 ∧ 0 < δ ∧ δ < 1 ∧
    1 ≤ c₁ ∧ 1 ≤ cLower ∧ 1 ≤ cUpper ∧
    IterationSizeChoice l m s α R K T ε μ δ c₁ cLower cUpper ∧
    HasSingleCellBounds l m R K γ T ε μ δ c₁ cLower cUpper ∧
    ∀ k : ℕ,
    (∀ (w : Fin k → Fin m) (i : Fin m),
      iterationWordMap r (center m) (Fin.snoc w i) '' closedBall 0 (4 * R) ⊆
        iterationWordMap r (center m) w '' ball 0 1) ∧
    (∀ w : Fin k → Fin m, tsupport (iterationCorrectionTerm r (r * Λ) (center m) v w) ⊆
        iterationWordMap r (center m) w '' closedBall 0 (2 * R)) ∧
    (Pairwise fun w z : Fin k → Fin m =>
      Disjoint (tsupport (iterationCorrectionTerm r (r * Λ) (center m) v w))
        (tsupport (iterationCorrectionTerm r (r * Λ) (center m) v z))) ∧
    ∀ (w : Fin k → Fin m) (y : Vec3), stoppingSource R r (center m) k y →
      let D := gradientBlocksOfDerivative l m (fderiv ℝ U (iterationWordMap r (center m) w y))
      (‖y‖ ≤ 4 * R → Λ ^ k / cLower ≤ ‖D‖) ∧ ‖D‖ ≤ cUpper * Λ ^ (k + 1) := by
  obtain ⟨l, R, K, T, ε, μ, δ, c₁, cLower, cUpper, c₀, cH, c₂, c₃, hl, _, hradius, _,
    hR, hK, hT, hε, hε', hμ, hμ', hδ, hδ', hc, hlower, hupper, hc₀, hcH, _, _,
    _, _, hδeq, hcell, m, hm, _⟩ := exists_full_cellIteration hs hs₁ hα hα'
  have hσ : 0 < cellTolerance l c₀ cH := by
    have hlpos : 0 < l := lt_of_lt_of_le (by decide : 0 < 8) hl.2.1
    unfold cellTolerance
    positivity
  have hcM := (paperScaleChoice_iff hσ hμ hδeq).mp hm
  have hm₂ := hcM.copies_ge
  have hφ : ∀ i : Fin m, Injective (phi R i) := PrescribedRadius.phi_injective hradius
  have hS : 1 ≤ transitionScale T ε := (show 1 ≤ T by linarith only [hT]).trans
    (le_transitionScale (by linarith only [hT]) hε.le)
  have hT' : 1 / 2 ≤ T := by linarith only [hT]
  obtain ⟨_, _, hv⟩ := firstReplacement_at_iteration_scales l m (μ := μ) hs hα hα' hm₂
    hR hK hT' hε hS hφ hcM.separation hcM.collar
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hi, hsep⟩ := iteration_first_cells _ he hm₂ hR hcM.separation
  have hsub : closedBall (0 : Vec3) (2 * R) ⊆ closedBall 0 (4 * R) :=
    closedBall_subset_closedBall (by linarith)
  have hin (i : Fin m) : iterationCellMap (lengthScale s m) (center m) i ''
      closedBall 0 (4 * R) ⊆ closedBall 0 (4 * R) :=
    (hi i).trans ((ball_subset_ball (by linarith : (1 : ℝ) ≤ 4 * R)).trans ball_subset_closedBall)
  let r := lengthScale s m
  let Λ := gradientScale s α m
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 1 < Λ := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr₁ (neg_neg_of_pos hα)
  refine ⟨l, m, R, K, T, ε, μ, δ, c₁, cLower, cUpper, hl, hradius, hK, hT, hε,
    hε', hμ, hμ', hδ, hδ', hc, hlower, hupper, hcM, hcell m hm₂, fun k =>
    ⟨child hi, closedSupport hr hv, ?_, ?_⟩⟩
  · intro w z hne
    exact (iterationWordMap_disjoint hin hr.ne' hsep k hne).mono
      ((closedSupport hr hv w).trans (image_mono hsub))
      ((closedSupport hr hv z).trans (image_mono hsub))
  intro w y hy
  dsimp only
  rw [packedGradient_cellIteration_stoppingWord l m hs hα hα' hm₂ hR hK hT' hε hS hφ
    hcM.separation hcM.collar w hy, norm_smul, Real.norm_eq_abs, abs_of_pos
      (pow_pos (zero_lt_one.trans hΛ) _)]
  have hν : 0 ≤ μ * etaFrozen (transitionScale T ε) :=
    mul_nonneg hμ.le ((zero_le_one.trans hS).trans (etaFrozen_mem_Icc hS).1)
  have hξ := (norm_wordMarkerShift_le hΛ hν w).trans (hcM.marker_admissible hs hα hδ)
  have hy' := stoppingExterior_ne_center (by linarith only [hR]) hy.1
  obtain ⟨_, _, hlow, hupp⟩ := hcell m hm₂
  have hΛk := (pow_pos (zero_lt_one.trans hΛ) k).le
  constructor
  · intro hb
    simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left (hlow y _ hy' hξ hb) hΛk
  · have hg := maxGauge_le_gradientScale_of_stoppingExterior hs hα hα' hm₂ hR hK hφ hy.1
    have h := mul_le_mul_of_nonneg_left ((hupp y _ hy' hξ).trans
      (mul_le_mul_of_nonneg_left (max_le hΛ.le hg) (zero_le_one.trans hupper))) hΛk
    rw [pow_succ, ← mul_assoc, mul_comm cUpper, mul_assoc]
    exact h

#print axioms checked_iteration

end IterationAudit
