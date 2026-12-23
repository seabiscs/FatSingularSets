module

public import FatSingularSets.UniformCellBounds
public import FatSingularSets.GaugeFreezeError

@[expose] public section

/-! Proposition 5.1 for the actual cell map, with constants selected before
the number of copies. -/

namespace FatSingularSets.NearComparison

open CellMap

/-- The lower endpoint in (R0) of §4. The cutoff is smooth and constant
outside the transition interval. -/
noncomputable def paperRadius : ℝ :=
  max 8 (sSup ((fun r => |deriv CellCutoff.chi r|) '' Set.Ici (0 : ℝ)))

/-- The parameters can be chosen above any prescribed lower radius.
Retain the exact marker tolerance for the least iteration size in §6. -/
theorem exists_uniformCellBounds_above (Rmin : ℝ) {l : ℕ} (hl : 8 ≤ l) (he : Even l)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ (R K T ε μ δ c₁ cLower cUpper c₀ cH c₂ c₃ : ℝ),
      Rmin ≤ R ∧ K = R ∧
      1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
      μ = cellTolerance l c₀ cH / (4 * c₂) ∧
      ε = cellTolerance l c₀ cH * μ / (4 * c₃) ∧
      δ = cellTolerance l c₀ cH * μ / 8 ∧
      8 ≤ R ∧ 8 ≤ K ∧ 4 ≤ T ∧ 0 < ε ∧ ε < 1 ∧ 0 < μ ∧ μ < 1 ∧ 0 < δ ∧ δ < 1 ∧
      1 ≤ c₁ ∧ 1 ≤ cLower ∧ 1 ≤ cUpper ∧
      ∀ {m : ℕ}, 2 ≤ m → (∀ i : Fin m, Function.Injective (phi R i)) ∧
        HasSingleCellBounds l m R K γ T ε μ δ c₁ cLower cUpper := by
  obtain ⟨D, hD, hfreeze⟩ :=
    GaugeFreezeError.freezingGradient_secant_bound (by omega : 1 ≤ l) hγ hγ'
  exact exists_uniformCellBounds_of_freezing_secant Rmin hl he hγ hγ' hchoice hD
    (fun {m} hm {R K} hR hK hφ {x y} hx hy i =>
      hfreeze (m := m) hm (R := R) (K := K) (by linarith only [hR]) hK hφ i
        (x := x) (y := y) hx hy)

/-- The single-scale comparison on the manuscript's range of parameters. -/
theorem exists_uniformCellBounds {l : ℕ} (hl : 8 ≤ l) (he : Even l)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ (R K T ε μ δ c₁ cLower cUpper : ℝ),
      paperRadius ≤ R ∧ 8 ≤ R ∧ 8 ≤ K ∧ 4 ≤ T ∧ 0 < ε ∧ ε < 1 ∧ 0 < μ ∧ μ < 1 ∧ 0 < δ ∧ δ < 1 ∧
      1 ≤ c₁ ∧ 1 ≤ cLower ∧ 1 ≤ cUpper ∧
      ∀ {m : ℕ}, 2 ≤ m → (∀ i : Fin m, Function.Injective (phi R i)) ∧
        HasSingleCellBounds l m R K γ T ε μ δ c₁ cLower cUpper := by
  obtain ⟨R, K, T, ε, μ, δ, c₁, cLower, cUpper, _, _, _, _, hr, _, _, _, _, _, _, _, _, h⟩ :=
    exists_uniformCellBounds_above paperRadius hl he hγ hγ' hchoice
  exact ⟨R, K, T, ε, μ, δ, c₁, cLower, cUpper, hr, h⟩

end FatSingularSets.NearComparison
