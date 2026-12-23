module

public import FatSingularSets.FullNullLagrangian

@[expose] public section

/-! Direct sums of quadratic null Lagrangians in orthonormal coordinates. -/

namespace FatSingularSets

/-- The direct sum evaluates the forms on the two disjoint row blocks. -/
noncomputable def nullLagrangianDirectSum {n N₁ N₂ : ℕ}
    (Q₁ : GradientMatrix N₁ n → ℝ) (Q₂ : GradientMatrix N₂ n → ℝ)
    (Z : GradientMatrix (N₁ + N₂) n) : ℝ :=
  Q₁ (WithLp.toLp 2 fun a => Z (Fin.castAdd N₂ a.1, a.2)) +
    Q₂ (WithLp.toLp 2 fun a => Z (Fin.natAdd N₁ a.1, a.2))

/-- The direct sum of two arbitrary quadratic null Lagrangians with the same
source dimension is a quadratic null Lagrangian. -/
theorem IsQuadraticNullLagrangian.directSum {n N₁ N₂ : ℕ}
    {Q₁ : GradientMatrix N₁ n → ℝ} {Q₂ : GradientMatrix N₂ n → ℝ}
    (h₁ : IsQuadraticNullLagrangian Q₁) (h₂ : IsQuadraticNullLagrangian Q₂) :
    IsQuadraticNullLagrangian (nullLagrangianDirectSum Q₁ Q₂) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  let c (i j : Fin n) : Fin (N₁ + N₂) → Fin (N₁ + N₂) → ℝ :=
    Fin.addCases (fun a => Fin.addCases (c₁ i j a) (fun _ => 0))
      (fun a => Fin.addCases (fun _ => 0) (c₂ i j a))
  refine ⟨c, ?_⟩
  intro Z
  rw [nullLagrangianDirectSum, hc₁, hc₂, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add (a := N₁) (b := N₂)]
  simp [c, twoByTwoMinor]

end FatSingularSets
