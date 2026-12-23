module

public import FatSingularSets.IterationGradientGrowth
public import FatSingularSets.SingleCellComparison
public import FatSingularSets.CrossScaleComparison
public import FatSingularSets.SmoothContactExtension
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

/-! The smooth extension on the actual lifted Cantor gradient image.
The assumptions on the single-cell sizes and unmarked secants are the
remaining quantitative inputs. -/

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology
open FatSingularSets.CellMap FatSingularSets.CellCutoff
open FatSingularSets.CellQuadratic (GradientBlocks)
open FatSingularSets.ModelMap (Vec3)
open FatSingularSets.NearComparison (X)

namespace FatSingularSets

private theorem order_le_inv_extensionTau {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    a ≤ 1 / extensionTau a M := by
  apply (le_div_iff₀ (extensionTau_bounds ha hM).1).mpr
  have h : a ≤ a * (1 + M) ^ 2 := le_mul_of_one_le_right ha.le
    (one_le_pow₀ (by linarith))
  have ht : extensionTau a M ≤ 1 / a :=
    (min_le_right _ _).trans (one_div_le_one_div_of_le ha h)
  rw [mul_comm]
  exact (le_div_iff₀ ha).mp ht

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The extension of the paper's quadratic null Lagrangian along the actual
lifted gradient image, from the checked stopping identities and extension
proposition. -/
theorem exists_cellIteration_contactIntegrand (l m : ℕ) {s α R K T ε μ δ a η : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    (ha : 0 < a) (hη₀ : 0 < η) (hη : η ≤ 1 / 2)
    (hν : 0 ≤ μ * etaFrozen (transitionScale T ε))
    (hδ : μ * etaFrozen (transitionScale T ε) / (gradientScale s α m - 1) ≤ δ)
    (hLower : ∀ y : Vec3, y ∈ stoppingInterior R (lengthScale s m) (center m) →
      ∀ ξ : EuclideanSpace ℝ (Fin m), ‖ξ‖ ≤ δ →
      a ≤ ‖X l m R K (s / 2 + α) T ε μ ξ y‖) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let C := cantorNested R r (center m)
    let g := fun x => gradientBlocksOfDerivative l m (fderiv ℝ U x)
    let J := liftedGradientImage U C
    let P := liftedQ l m
    (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, η * ‖g x - g y‖ ^ 2 ≤ CellQuadratic.Q l m (g x - g y)) →
      ∃ (ν L : ℝ) (G : LiftedGradientSpace (GradientBlocks l m) → ℝ),
        0 < ν ∧ ν ≤ L ∧ (l : ℝ) ≤ L ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
        (∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
          fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2) ∧
        ∀ x ∈ J, G x = P x ∧ fderiv ℝ G x = fderiv ℝ P x := by
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let U := iterationLimit r (r * Λ) (center m) U₀ U₁
  let C := cantorNested R r (center m)
  let g := fun x => gradientBlocksOfDerivative l m (fderiv ℝ U x)
  let J := liftedGradientImage U C
  let P := liftedQ l m
  intro hsec
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨_, hC, _, _, hCb, _⟩ := nested_cantor_properties _ he hm hR hchoice₁
  have hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) U Cᶜ :=
    contDiffOn_cellIterationLimit l m hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 1 < Λ := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr₁ (neg_neg_of_pos hα)
  have hblow : ∀ x ∈ C, Tendsto (fun z => ‖g z‖) (𝓝[Cᶜ] x) atTop := by
    apply tendsto_norm_atTop_of_stoppingWord_lower hs hα (inv_pos.mpr ha) hm hR hchoice₁
    intro k hk w y hy
    change Λ ^ k / a⁻¹ ≤ ‖gradientBlocksOfDerivative l m
      (fderiv ℝ U (iterationWordMap r (center m) w y))‖
    rw [packedGradient_cellIteration_stoppingWord l m hs hα hα' hm hR hK hT hε hS hφ
      hchoice₁ hchoice₂ w ⟨hy.1, fun _ => hy.2⟩, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos (zero_lt_one.trans hΛ) _), div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (hLower y hy _ ((norm_wordMarkerShift_le hΛ hν w).trans hδ))
      (pow_nonneg (zero_lt_one.trans hΛ).le _)
  have hJS := liftedGradientImage_closed_and_secant hC.isClosed hU hη hblow hsec
  have hJ₀ : J.Nonempty := by
    let x : Vec3 := (2 : ℝ) • PiLp.single 2 (2 : Fin 3) (1 : ℝ)
    have hx : x ∈ Cᶜ := by
      intro hx
      have hb := mem_ball_zero_iff.mp (hCb hx)
      have hn : ‖x‖ = 2 := by
        dsimp only [x]
        rw [norm_smul]
        rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num), he, mul_one]
      linarith only [hn, hb]
    exact ⟨_, mem_image_of_mem _ hx⟩
  let E := LiftedGradientSpace (GradientBlocks l m)
  let _ : InnerProductSpace ℝ (GradientBlocks l m) := inferInstance
  let _ : InnerProductSpace ℝ E := WithLp.instProdInnerProductSpace
  let _ : NormedSpace ℝ E := inferInstance
  let _ : MeasurableSpace E := borel _
  let _ : BorelSpace E := ⟨rfl⟩
  let b := Module.Basis.ofVectorSpace ℝ E
  have hchart : ∀ x ∈ J, HasSmoothContactChart J x :=
    fun _ hx => hasSmoothContactChart_liftedGradientImage hC.isClosed hU hx
  -- Choose the secant constant before constructing the smooth extension.
  -- This choice also controls the selected upper ellipticity constant.
  let A := max η⁻¹ (l : ℝ)
  have hA : 0 < A := lt_max_of_lt_left (inv_pos.mpr hη₀)
  obtain ⟨hν₀, hL, G, hGs, hB, hJ⟩ := exists_smooth_contactExtension_of_quadraticForm (V := E)
    b.addHaar P hA hJS.1 hJ₀ hchart (fun x hx y hy => by
      refine (div_le_div_of_nonneg_left (sq_nonneg _) (inv_pos.mpr hη₀) (le_max_left _ _)).trans ?_
      rw [div_inv_eq_mul, mul_comm]
      exact hJS.2 x hx y hy)
  refine ⟨_, _, G, hν₀, hL, ?_, hGs, hB, hJ⟩
  exact ((le_max_right _ _).trans
    (order_le_inv_extensionTau hA (norm_nonneg (quadraticOperator P)))).trans
      (le_add_of_nonneg_right hν₀.le)


set_option synthInstance.maxHeartbeats 100000 in
/-- Once the single-cell bounds hold, the selected scales give the contact
integrand for the actual Cantor construction. -/
theorem exists_cellIteration_contactIntegrand_of_singleCell (l m : ℕ)
    {s α R K T ε μ δ c₁ cLower cUpper : ℝ} (hl : 2 ≤ l)
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    (h₁ : 1 ≤ c₁) (hLower : 1 ≤ cLower) (hUpper : 1 ≤ cUpper)
    (hchoice₃ : 12 * (l : ℝ) * c₁ * cLower * cUpper * transitionScale T ε ≤ gradientScale s α m)
    (hν : 0 ≤ μ * etaFrozen (transitionScale T ε))
    (hδ : μ * etaFrozen (transitionScale T ε) / (gradientScale s α m - 1) ≤ δ)
    (hCell : NearComparison.HasSingleCellBounds l m R K (s / 2 + α) T ε μ δ c₁ cLower cUpper) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let C := cantorNested R r (center m)
    let J := liftedGradientImage U C
    let P := liftedQ l m
    ∃ (ν L : ℝ) (G : LiftedGradientSpace (GradientBlocks l m) → ℝ),
      0 < ν ∧ ν ≤ L ∧ (l : ℝ) ≤ L ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
      (∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
        fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2) ∧
      ∀ x ∈ J, G x = P x ∧ fderiv ℝ G x = fderiv ℝ P x := by
  dsimp only [NearComparison.HasSingleCellBounds] at hCell
  obtain ⟨hsingle, halone, hlow, hupp⟩ := hCell
  have hc : 0 < 8 * c₁ := by linarith only [h₁]
  have hη : 1 / (8 * c₁) ≤ (1 : ℝ) / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [h₁])
  apply exists_cellIteration_contactIntegrand l m hs hα hα' hm hR hK hT hε hS hφ
    hchoice₁ hchoice₂ (one_div_pos.mpr (zero_lt_one.trans_le hLower))
    (one_div_pos.mpr hc) hη hν hδ
  · intro y hy ξ hξ
    exact hlow y ξ (stoppingExterior_ne_center (by linarith only [hR]) hy.1) hξ
      (mem_ball_zero_iff.mp hy.2).le
  · intro x hx y hy
    have h := packedGradient_cellIteration_crossScale l m hl hs hα hα' hm hR hK hT hε hS hφ
      hchoice₁ hchoice₂ h₁ hLower hUpper hchoice₃ hν hδ hsingle halone hlow ?_ x hx y hy
    · simpa only [one_div, div_eq_inv_mul, mul_one] using h
    · intro z ξ hz hξ b hb hGauge
      apply (hupp z ξ hz hξ).trans
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hUpper)
      apply max_le hb
      obtain ⟨i, hi⟩ := NearComparison.exists_rho_eq_maxGauge (by omega : 0 < m) R K (s / 2 + α) z
      exact hi ▸ hGauge i

end FatSingularSets
