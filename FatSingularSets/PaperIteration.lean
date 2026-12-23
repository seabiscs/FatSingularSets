module

public import FatSingularSets.FullIteration
public import FatSingularSets.ExtensionAndOscillation
public import FatSingularSets.EuclideanIterationNorms
public import FatSingularSets.CellComparisonComplete
public import FatSingularSets.IterationParameterChoice

@[expose] public section

/-! The choices of §§5–6 and all conclusions of Proposition 6.3. -/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

open CellMap CellCutoff NearComparison
open ModelMap (Vec3)

/-- The three scale restrictions (choicem), using the paper's marker threshold. -/
def PaperScaleChoice (l m : ℕ) (s α R K T ε σ c₁ cLower cUpper : ℝ) : Prop :=
  2 ≤ m ∧ 40 * R * m * lengthScale s m ≤ 1 ∧
  4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m ∧
  1 + 8 * etaFrozen (transitionScale T ε) / σ ≤ gradientScale s α m ∧
  12 * (l : ℝ) * c₁ * cLower * cUpper * transitionScale T ε ≤ gradientScale s α m

theorem paperScaleChoice_iff {l m : ℕ} {s α R K T ε μ δ σ c₁ cLower cUpper : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ) (hδ : δ = σ * μ / 8) :
    PaperScaleChoice l m s α R K T ε σ c₁ cLower cUpper ↔
      IterationSizeChoice l m s α R K T ε μ δ c₁ cLower cUpper := by
  rw [PaperScaleChoice, ← iteration_marker_threshold_eq (T := T) (ε := ε) hσ hμ, ← hδ]
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a, b, c, d, e⟩
  · intro h
    exact ⟨h.copies_ge, h.separation, h.collar, h.marker, h.comparison_gap⟩

set_option maxHeartbeats 800000 in
/-- Given just the exponents in (range), choose the least order, one set of
single-cell constants valid for every branching number, and the least size
in (choicem). For those parameters the full limit statement holds. -/
theorem exists_full_cellIteration {s α : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hα : 0 < α) (hα' : α < (1 - s) / 2) :
    ∃ (l : ℕ) (R K T ε μ δ c₁ cLower cUpper c₀ cH c₂ c₃ : ℝ),
    let γ := s / 2 + α
    let σ := cellTolerance l c₀ cH
    ConeComparison.IsModelOrder γ l ∧
    (∀ k, ConeComparison.IsModelOrder γ k → l ≤ k) ∧
    paperRadius ≤ R ∧ K = R ∧ 8 ≤ R ∧ 8 ≤ K ∧ 4 ≤ T ∧
    0 < ε ∧ ε < 1 ∧ 0 < μ ∧ μ < 1 ∧ 0 < δ ∧ δ < 1 ∧
    1 ≤ c₁ ∧ 1 ≤ cLower ∧ 1 ≤ cUpper ∧
    1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
    μ = σ / (4 * c₂) ∧ ε = σ * μ / (4 * c₃) ∧ δ = σ * μ / 8 ∧
    (∀ m : ℕ, 2 ≤ m → HasSingleCellBounds l m R K γ T ε μ δ c₁ cLower cUpper) ∧
    ∃ m : ℕ, PaperScaleChoice l m s α R K T ε σ c₁ cLower cUpper ∧
    (∀ k, PaperScaleChoice l k s α R K T ε σ c₁ cLower cUpper → m ≤ k) ∧
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let Uapprox := iterationProfile r (r * Λ) (center m) U₀ U₁
    (∀ k : ℕ,
    let v₀ := U₁ - U₀
    let v := iterationCorrection r (r * Λ) (center m) v₀ k
    eLpNorm v ⊤ volume = ENNReal.ofReal ((r * Λ) ^ k) * eLpNorm v₀ ⊤ volume ∧
    eLpNorm (euclideanDerivative 1 v) ⊤ volume =
      ENNReal.ofReal (Λ ^ k) * eLpNorm (euclideanDerivative 1 v₀) ⊤ volume ∧
    ∀ (q : ℝ), 1 ≤ q → ∀ j : ℕ, j ≤ 2 →
      (∫⁻ x, ‖euclideanDerivative j v x‖ₑ ^ q) =
        ENNReal.ofReal ((m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ q) ^ k *
          ∫⁻ x, ‖euclideanDerivative j v₀ x‖ₑ ^ q) ∧
    (
    let e : Vec3 := PiLp.single 2 (0 : Fin 3) 1
    let p := (5 * R / 2) • e
    let q := (7 * R / 2) • e
    let z := (3 * R) • e
    let b := U p + U q - U z - U z
    b ≠ 0 ∧ ∀ x ∈ cantorNested R r (center m), ∀ k : ℕ, 1 ≤ k →
      ∃ y ∈ ball x (4 * R * r ^ k),
        r ^ ((k : ℝ) * (1 - α)) * ‖b‖ / 4 ≤ dist (U y) (U x)) ∧
    TendstoUniformly Uapprox U atTop ∧ Continuous U ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ x y, dist x y ≤ 1 → ‖U x - U y‖ ≤ C * dist x y ^ (1 - α)) ∧
      (∀ q : ℝ, 1 ≤ q → q < (3 - s) / (1 + α) →
        TendstoLocallyW2p (ENNReal.ofReal q) Uapprox U) ∧
      (∀ i y, y ∈ ball (0 : Vec3) (4 * R) →
        U (iterationCellMap r (center m) i y) =
          affineCorrection l R K γ T ε μ r i y + (r * Λ) • U y) ∧
      EqOn U (V l m R K γ T ε μ)
        (⋃ i, iterationCellMap r (center m) i '' closedBall (0 : Vec3) (2 * R))ᶜ := by
  let γ := s / 2 + α
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγ' : γ < 1 / 2 := by dsimp [γ]; linarith
  let l := ConeComparison.modelOrder γ hγ'
  have hl : ConeComparison.IsModelOrder γ l := ConeComparison.modelOrder_spec γ hγ'
  obtain ⟨R, K, T, ε, μ, δ, c₁, cLower, cUpper, c₀, cH, c₂, c₃, hr, hk, hc₀, hcH, hc₂, hc₃,
    hμeq, hεeq, hδeq, hR, hK, hT, hε, hε', hμ, hμ', hδ, hδ', hc, hlow, hupp, hcell⟩ :=
    exists_uniformCellBounds_above paperRadius hl.2.1 hl.1 hγ hγ' hl.2.2
  obtain ⟨m, hm, hmin⟩ := exists_least_iterationSize l hs hs₁ hα R K T ε μ δ c₁ cLower cUpper
  have hσ : 0 < cellTolerance l c₀ cH := by
    have hlpos : 0 < l := lt_of_lt_of_le (by decide : 0 < 8) hl.2.1
    unfold cellTolerance
    positivity
  have hS : 1 ≤ transitionScale T ε := (show 1 ≤ T by linarith only [hT]).trans
    (le_transitionScale (by linarith only [hT]) hε.le)
  refine ⟨l, R, K, T, ε, μ, δ, c₁, cLower, cUpper, c₀, cH, c₂, c₃, hl,
    fun k hk => ConeComparison.modelOrder_minimal γ hγ' hk, hr, hk, hR, hK, hT, hε, hε',
    hμ, hμ', hδ, hδ', hc, hlow, hupp, hc₀, hcH, hc₂, hc₃, hμeq, hεeq, hδeq,
    fun k h => (hcell h).2, m, (paperScaleChoice_iff hσ hμ hδeq).mpr hm,
    fun k h => hmin k ((paperScaleChoice_iff hσ hμ hδeq).mp h), ?_, ?_, ?_⟩
  · intro k
    exact euclidean_cellIteration_scaling l m (μ := μ) hs hα hα' hm.copies_ge hR hK
      (by linarith only [hT]) hε hS (hcell hm.copies_ge).1 hm.separation hm.collar k
  · exact cellIterationLimit_oscillation l m (μ := μ) hs hα hα' hm.copies_ge hR hK
      (by linarith only [hT]) hε hS (hcell hm.copies_ge).1 hm.separation hm.collar
  obtain ⟨hu, hc', ⟨C, _, hC⟩, hrest⟩ := full_cellIteration l m (μ := μ) hs hα hα'
    hm.copies_ge hR hK (by linarith only [hT]) hε hS (hcell hm.copies_ge).1
    hm.separation hm.collar
  refine ⟨hu, hc', ⟨max 1 C, le_max_left _ _, ?_⟩, hrest⟩
  intro x y hxy
  exact (hC x y hxy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg dist_nonneg _))

end FatSingularSets
