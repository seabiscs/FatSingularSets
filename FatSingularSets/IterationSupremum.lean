module

public import FatSingularSets.IterationSeries

@[expose] public section

/-! # Exact essential suprema of the corrections in Lemma 6.2 -/

open Filter Function MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace FatSingularSets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [μ.IsOpenPosMeasure]

omit [NormedSpace ℝ X] in
private theorem continuous_eLpNorm_top {Z : Type*} [NormedAddCommGroup Z]
    {f : X → Z} (hf : Continuous f) :
    eLpNorm f ∞ μ = ⨆ x, ‖f x‖ₑ := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound
    (Eventually.of_forall fun x => le_iSup (fun y => ‖f y‖ₑ) x)) ?_
  have hd : Dense {x | ‖f x‖ₑ ≤ eLpNormEssSup f μ} :=
    Measure.dense_of_ae (μ := μ) (ae_le_essSup (f := fun x => ‖f x‖ₑ))
  exact iSup_le fun x => closure_minimal (Subset.rfl)
    (isClosed_le hf.enorm (continuous_const (y := eLpNormEssSup f μ))) (hd x)

/-- Every order, including the function and its first two derivatives.
A single fixed word realizes every nonzero value of the base derivative. -/
theorem eLpNorm_top_iteratedFDeriv_iterationCorrection {m : ℕ} (hm : 0 < m)
    {r a : ℝ} {center : Fin m → X} {v₀ : X → Y} {B : Set X} (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    (hB : tsupport v₀ ⊆ B) {j : ℕ} (hv : ContDiff ℝ j v₀) (k : ℕ) :
    eLpNorm (iteratedFDeriv ℝ j (iterationCorrection r a center v₀ k)) ∞ μ =
      ‖a ^ k * ((r ^ k)⁻¹) ^ j‖ₑ * eLpNorm (iteratedFDeriv ℝ j v₀) ∞ μ := by
  classical
  rw [continuous_eLpNorm_top ((iterationCorrection_contDiff hv k).continuous_iteratedFDeriv le_rfl),
    continuous_eLpNorm_top (hv.continuous_iteratedFDeriv le_rfl), ENNReal.mul_iSup]
  refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun y => ?_)
  · by_cases hx : ∃ w : Fin k → Fin m, x ∈ iterationWordMap r center w '' B
    · obtain ⟨w, y, hy, rfl⟩ := hx
      rw [iteratedFDeriv_iterationCorrection_wordMap hr hinside hsep hB hv w hy, enorm_smul]
      exact le_iSup (fun z => ‖a ^ k * ((r ^ k)⁻¹) ^ j‖ₑ * ‖iteratedFDeriv ℝ j v₀ z‖ₑ) y
    · rw [iteratedFDeriv_iterationCorrection hv, Finset.sum_eq_zero]
      · rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
        exact bot_le
      · intro w _
        by_contra hn
        exact hx ⟨w, support_iteratedFDeriv_iterationCorrectionTerm_subset hr hv hB w hn⟩
  · by_cases hy : iteratedFDeriv ℝ j v₀ y = 0
    · rw [hy, ← ofReal_norm (0 : X [×j]→L[ℝ] Y), norm_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    let w : Fin k → Fin m := fun _ => ⟨0, hm⟩
    refine le_iSup_of_le (iterationWordMap r center w y) ?_
    rw [iteratedFDeriv_iterationCorrection_wordMap hr hinside hsep hB hv w
      (hB (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := v₀) j hy)), enorm_smul]

/-- The two equalities (sup), with the actual zeroth and first derivatives. -/
theorem eLpNorm_top_iterationCorrection_pair {m : ℕ} (hm : 0 < m)
    {r Λ : ℝ} {center : Fin m → X} {v₀ : X → Y} {B : Set X} (hr : 0 < r)
    (hΛ : 0 ≤ Λ) (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B)) (hB : tsupport v₀ ⊆ B) (hv : ContDiff ℝ 1 v₀) (k : ℕ) :
    let v := iterationCorrection r (r * Λ) center v₀ k
    eLpNorm v ⊤ μ = ENNReal.ofReal ((r * Λ) ^ k) * eLpNorm v₀ ⊤ μ ∧
    eLpNorm (fderiv ℝ v) ⊤ μ =
      ENNReal.ofReal (Λ ^ k) * eLpNorm (fderiv ℝ v₀) ⊤ μ := by
  intro v
  have hc : ContDiff ℝ 1 v := iterationCorrection_contDiff hv k
  have e₀ (f : X → Y) (hf : ContDiff ℝ 1 f) :
      eLpNorm f ⊤ μ = eLpNorm (iteratedFDeriv ℝ 0 f) ⊤ μ :=
    eLpNorm_congr_norm_ae hf.continuous.aestronglyMeasurable
      ((hf.continuous_iteratedFDeriv (m := 0) (by simp)).aestronglyMeasurable)
      (.of_forall fun _ => norm_iteratedFDeriv_zero.symm)
  have e₁ (f : X → Y) (hf : ContDiff ℝ 1 f) :
      eLpNorm (fderiv ℝ f) ⊤ μ = eLpNorm (iteratedFDeriv ℝ 1 f) ⊤ μ :=
    eLpNorm_congr_norm_ae (hf.continuous_fderiv (by norm_num)).aestronglyMeasurable
      ((hf.continuous_iteratedFDeriv (m := 1) (by simp)).aestronglyMeasurable)
      (.of_forall fun _ => (norm_iteratedFDeriv_one f).symm)
  constructor
  · rw [e₀ v hc, e₀ v₀ hv, eLpNorm_top_iteratedFDeriv_iterationCorrection hm hr.ne'
      hinside hsep hB (hv.of_le (by simp)), pow_zero, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity)]
  · have hs : (r * Λ) ^ k * (r ^ k)⁻¹ = Λ ^ k := by
      rw [mul_pow, mul_comm (r ^ k), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [e₁ v hc, e₁ v₀ hv, eLpNorm_top_iteratedFDeriv_iterationCorrection hm hr.ne'
      hinside hsep hB (hv.of_le (by simp)), pow_one, hs, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity)]

end FatSingularSets
