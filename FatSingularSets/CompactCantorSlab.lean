module

public import FatSingularSets.ProjectionLift
public import FatSingularSets.StoppingRegions

@[expose] public section

/-! Compact positive-measure part of the cylinder used in Proposition 8.3. -/

open Metric Set MeasureTheory
open scoped ENNReal

namespace FatSingularSets

/-- The compact cylinder inside the construction domain, with the exact
Hausdorff exponent and transverse coordinate bound. -/
theorem exists_compactCantorSlab {n m : ℕ} (hn : 3 ≤ n)
    (e : Euclidean 3) (he : ‖e‖ = 1) {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2)
    (hα₀ : 0 < α) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    let C := cantorNested R (lengthScale s m) (iterationCenter e m)
    let d := s + (n - 3 : ℕ)
    C ⊆ closedBall (0 : Euclidean 3) (2 / 3) ∧
    ∃ A : Set (Euclidean n), IsCompact A ∧ volume A = 0 ∧ 0 < μH[d] A ∧
      ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1 := by
  let C := cantorNested R (lengthScale s m) (iterationCenter e m)
  let d := s + (n - 3 : ℕ)
  let E := splitEuclideanAtThree hn
  let T := WithLp.toLp 2 '' (C ×ˢ closedBall (0 : Euclidean (n - 3)) 1)
  let A := E ⁻¹' T
  have hC := (nested_cantor_properties e he hm hR hchoice).2.1
  have hCb : C ⊆ closedBall (0 : Euclidean 3) (2 / 3) := by
    intro x hx
    have hline := iteration_cantor_subset_segment e he hm hR hchoice hx
    obtain ⟨t, ht, rfl⟩ := hline
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he, mul_one]
    exact abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
  have hA : IsCompact A := by
    have hT := (hC.prod (isCompact_closedBall (0 : Euclidean (n - 3)) 1)).image
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euclidean 3) (Euclidean (n - 3))).symm.continuous
    exact E.toHomeomorph.isCompact_preimage.mpr hT
  have hgeom : ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1 := by
    intro y hy
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hy
    have hE : (E y).fst = firstThree hn y := PiLp.ext (splitEuclideanAtThree_fst_apply hn y)
    rw [← hE, ← hab]
    exact ⟨ha, mem_closedBall_zero_iff.mp hb⟩
  have hApos : 0 < μH[d] A := by
    change 0 < μH[d] (E.toIsometryEquiv ⁻¹' T)
    rw [E.toIsometryEquiv.hausdorffMeasure_preimage]
    simpa only [d, finrank_euclideanSpace_fin] using
      (hausdorff_measure_cantor_prodLp_closedBall_pos (Y := Euclidean (n - 3))
        e he hs hα hm hR hchoice)
  have hSnull : volume (ball (0 : Euclidean n) 2 ∩ firstThree hn ⁻¹' C) = 0 := by
    have hS : ball (0 : Euclidean n) 2 ∩ firstThree hn ⁻¹' C =
        {y : Euclidean n | WithLp.toLp 2 (fun i : Fin 3 => y (Fin.castLE hn i)) ∈ C ∧
          y ∈ ball 0 2} := by
      ext y
      change (y ∈ ball 0 2 ∧ firstThree hn y ∈ C) ↔
        (firstThree hn y ∈ C ∧ y ∈ ball 0 2)
      exact and_comm
    have hd := (hausdorff_measure_cantor_slab_pos_finite hn e he hs hα hm hR hchoice).2.2
    rw [← hS] at hd
    apply volume_eq_zero_of_dimH_lt
    rw [hd, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (show 0 < n by omega))).mpr
      (by rw [Nat.cast_sub hn, Nat.cast_ofNat]; linarith only [hα, hα₀])
  have hAin : A ⊆ ball (0 : Euclidean n) 2 ∩ firstThree hn ⁻¹' C := by
    intro y hy
    obtain ⟨hyC, hy2⟩ := hgeom y hy
    have hy1 : ‖(E y).fst‖ ≤ 2 / 3 := by
      have h : (E y).fst = firstThree hn y := PiLp.ext (splitEuclideanAtThree_fst_apply hn y)
      rw [h]
      exact mem_closedBall_zero_iff.mp (hCb hyC)
    refine ⟨mem_ball_zero_iff.mpr ?_, hyC⟩
    have h := WithLp.prod_norm_sq_eq_of_L2 (E y)
    rw [LinearIsometryEquiv.norm_map] at h
    nlinarith only [h, pow_le_pow_left₀ (norm_nonneg _) hy1 2,
      pow_le_pow_left₀ (norm_nonneg _) hy2 2, norm_nonneg y]
  exact ⟨hCb, A, hA, measure_mono_null hAin hSnull, hApos, hgeom⟩

end FatSingularSets
