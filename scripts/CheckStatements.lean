module

import FatSingularSets.Frozen.Theorem11
import FatSingularSets.Frozen.Corollary12
import FatSingularSets.RegularSmoothness
import FatSingularSets.WarpBounds

/-! Independent type checks with the variational quantifiers unfolded.
The two proofs must elaborate directly at these types, without any local hypotheses. -/

open FatSingularSets Filter MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff Topology

set_option maxHeartbeats 800000 in
example :
    ∀ s α : ℝ, 0 < s → s < 1 → 0 < α → α < (1 - s) / 2 →
    ∃ (N : ℕ) (ν L c d : ℝ), 0 < N ∧ 0 < ν ∧ ν ≤ L ∧ 1 ≤ c ∧ 0 < d ∧ d < 1 ∧
    ∀ (n : ℕ) (hn : 3 ≤ n),
    ∃ (F : GradientMatrix N n → ℝ) (C : Set (Euclidean 3))
      (u : Euclidean n → Euclidean N) (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N)
      (M : ℝ≥0),
    let B := ball (0 : Euclidean n) 2
    let X := B ∩ firstThree hn ⁻¹' C
    let t := (n : ℝ) - 3 + s
    (0 < ν ∧ ν ≤ L ∧ ContDiff ℝ ∞ F ∧ ∀ z ξ,
      ν * ‖ξ‖^2 ≤ iteratedFDeriv ℝ 2 F z (fun _ => ξ) ∧
      iteratedFDeriv ℝ 2 F z (fun _ => ξ) ≤ L * ‖ξ‖^2) ∧
    F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧ C.Nonempty ∧ IsCompact C ∧ Perfect C ∧
    IsTotallyDisconnected C ∧ C ⊆ ball 0 1 ∧
    (∃ a b : Euclidean 3, b ≠ 0 ∧ C ⊆ range (fun t : ℝ => a + t • b)) ∧
    HolderOnWith M (Real.toNNReal (1-α)) u (closedBall 0 2) ∧
    (HasW1pGradient 2 B u G ∧ ∀ φ H, HasW1pZeroGradient 2 B φ H →
       (∫ x in B, F (gradientMatrix (G x))) ≤ (∫ x in B, F (gradientMatrix (G x + H x))) ∧
       ((∫ x in B, F (gradientMatrix (G x + H x))) = (∫ x in B, F (gradientMatrix (G x))) →
          φ =ᵐ[volume.restrict B] 0)) ∧
    B \ {x | ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ B ∧
       ∃ J, ContinuousOn J U ∧ J =ᵐ[volume.restrict U] G} = X ∧
    0 < μH[t] X ∧ μH[t] X < ⊤ ∧ dimH X = ENNReal.ofReal t ∧
    ContDiffOn ℝ ∞ u (B \ X) ∧ (∀ x ∈ X, ¬ DifferentiableAt ℝ u x) ∧
    (∀ x ∈ B, let r := infDist (firstThree hn x) C
      0 < r → r ≤ d → 1 / (c * r ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
        ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c / r ^ α) ∧
    (∀ q : ℝ, 1 ≤ q →
      ((∃ A H, HasW1pGradient (ENNReal.ofReal q) B u A ∧
        HasW1pGradient (ENNReal.ofReal q) B A H) ↔ q < (3 - s) / (1 + α))) :=
  exists_fat_singular_minimizer

set_option maxHeartbeats 800000 in
example :
    ∀ n : ℕ, 3 ≤ n →
    let D : Set ℝ≥0∞ := {t | ∃ (N : ℕ) (Ω : Set (Euclidean n))
      (ν L : ℝ) (F : GradientMatrix N n → ℝ) (u : Euclidean n → Euclidean N)
      (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      0 < N ∧ IsOpen Ω ∧
      (0 < ν ∧ ν ≤ L ∧ ContDiff ℝ ∞ F ∧ ∀ z ξ,
        ν * ‖ξ‖ ^ 2 ≤ iteratedFDeriv ℝ 2 F z (fun _ => ξ) ∧
        iteratedFDeriv ℝ 2 F z (fun _ => ξ) ≤ L * ‖ξ‖ ^ 2) ∧
      ((HasWeakFDerivOn Ω u G ∧ ∀ K, IsCompact K → K ⊆ Ω →
          MemLp u 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K)) ∧
        ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
        ∀ φ H, HasW1pZeroGradient 2 U φ H →
          (∫ x in U, F (gradientMatrix (G x))) ≤ (∫ x in U, F (gradientMatrix (G x + H x)))) ∧
      t = dimH (Ω \ {x | ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
        ∃ J, ContinuousOn J V ∧ J =ᵐ[volume.restrict V] G})}
    sSup D = ENNReal.ofReal ((n : ℝ) - 2) ∧ ENNReal.ofReal ((n : ℝ) - 2) ∉ D :=
  singular_set_dimension_supremum

#print axioms FatSingularSets.exists_fat_singular_minimizer
#print axioms FatSingularSets.singular_set_dimension_supremum
#print axioms FatSingularSets.IsLocalMinimizer.smooth_regularSet
#print axioms FatSingularSets.IsLocalMinimizer.singularSet_eq_all_radii

/-! Equation (4.15)₃ of the revised paper. Use the actual radius, the three
columns of the first derivative, and all nine vector entries of the second.
The independent type requires the same c for every center and every R ≥ R₀. -/
open FatSingularSets.ModelMap (Vec3)

set_option maxHeartbeats 800000 in
example :
    let R₀ := max 8 (sSup ((fun r => |deriv CellCutoff.chi r|) '' Ici (0 : ℝ)))
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {m : ℕ} (i : Fin m) {R : ℝ}, R₀ ≤ R → ∀ x : Vec3,
      let D := fderiv ℝ (CellMap.phi R i) x - ContinuousLinearMap.id ℝ Vec3
      let H := fderiv ℝ (fderiv ℝ (CellMap.phi R i)) x
      let e := fun j : Fin 3 => (EuclideanSpace.single j (1 : ℝ) : Vec3)
      let J : PiLp 2 (fun _ : Fin 3 => Vec3) := WithLp.toLp 2 (fun j => D (e j))
      let A : PiLp 2 (fun _ : Fin 3 => PiLp 2 (fun _ : Fin 3 => Vec3)) :=
        WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun k => H (e j) (e k)))
      ‖J‖ ≤ R₀ / (2 * R) ∧ ‖D‖ ≤ R₀ / (2 * R) ∧ R₀ / (2 * R) ≤ 1 / 2 ∧
        ‖A‖ ≤ c / R^2 ∧ ‖H‖ ≤ c / R^2 :=
  PrescribedRadius.phi_derivative_estimates

#print axioms FatSingularSets.PrescribedRadius.phi_derivative_estimates
