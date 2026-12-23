module

public import FatSingularSets.CompactCantorSlab
public import FatSingularSets.BallPoincare
public import FatSingularSets.ProductHausdorff

@[expose] public section

/-! # The necessity statement of Proposition 8.3 for the constructed Cantor set -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

/-- Here α is arbitrary and independent of the choices defining the Cantor set.
In particular its upper bound is a consequence when q = 2. -/
theorem cantor_power_necessity {n k m : ℕ} (hn : 3 ≤ n)
    {s R : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    {w : Euclidean n → Euclidean k} {α c d₀ q : ℝ} (hα : 0 < α) (hc : 1 ≤ c)
    (hd₀ : 0 < d₀) (hd₁ : d₀ < 1) (hq : 1 ≤ q)
    (hw : MemW2p (ENNReal.ofReal q) (ball 0 2) w) :
    let e : Euclidean 3 := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
    let C := cantorNested R (lengthScale s m) (iterationCenter e m)
    ContDiffOn ℝ 1 w (ball 0 2 \ (firstThree hn ⁻¹' C)) →
    (∀ x ∈ ball (0 : Euclidean n) 2, let r := infDist (firstThree hn x) C
      0 < r → r ≤ d₀ → 1 / (c * r ^ α) ≤ ‖gradientMatrix (fderiv ℝ w x)‖ ∧
        ‖gradientMatrix (fderiv ℝ w x)‖ ≤ c / r ^ α) →
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  intro e C hreg hpow
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have haux : (1 - s) / 4 < (1 - s) / 2 := by linarith
  obtain ⟨hb, A, ha, hnul, hpos, hgeo⟩ :=
    exists_compactCantorSlab hn e he hs haux (by linarith) hm hR hchoice
  have hline : C ⊆ range (fun t : ℝ => t • e) := by
    intro x hx
    obtain ⟨t, _, ht⟩ := iteration_cantor_subset_segment e he hm hR hchoice hx
    exact ⟨t, ht⟩
  let S := ball 0 2 ∩ firstThree hn ⁻¹' C
  have hS : S = {x : Euclidean n | WithLp.toLp 2 (fun i : Fin 3 => x (Fin.castLE hn i)) ∈ C ∧
      x ∈ ball 0 2} := by
    ext x
    exact and_comm
  have hnull : volume S = 0 := by
    apply volume_eq_zero_of_dimH_lt
    rw [hS, (hausdorff_measure_cantor_slab_pos_finite hn e he hs haux hm hR hchoice).2.2,
      ← ENNReal.ofReal_natCast, Nat.cast_sub hn, Nat.cast_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (show 0 < n by omega))).mpr
      (by linarith)
  have heq : ball 0 2 \ S = ball 0 2 \ firstThree hn ⁻¹' C := by
    ext x
    simp only [S, mem_sdiff, mem_inter_iff]
    tauto
  have hC : IsCompact C := (nested_cantor_properties e he hm hR hchoice).2.1
  have ho : IsOpen (ball 0 2 \ S) := by
    rw [heq]
    exact isOpen_ball.sdiff (hC.isClosed.preimage (lipschitzWith_firstThree hn).continuous)
  rw [add_comm] at hpos
  refine sharp_exponent_matrix_of_cantor_cylinder_memW2p hn hb hline hs hc hα hd₀ hd₁.le hq
    ha hnul hpos hgeo ho hnull (heq.symm ▸ hreg) hw ?_
  intro x hx h₁ h₂
  rw [Real.rpow_neg infDist_nonneg, ← div_eq_mul_inv]
  exact hpow x hx h₁ h₂

end FatSingularSets
