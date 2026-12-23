module

public import FatSingularSets.FarConeRepresentation

@[expose] public section

/-!
# Summing the cone-error estimates before rotation

The last step in (pre), using the disjoint active balls for the freezing part
and orthogonal branch coordinates for the warp part.
-/

open scoped BigOperators

namespace FatSingularSets.FarConeAssembly

open CellCutoff (center)
open CellMap (phi rho)
open CellQuadratic (ConeBlocks)
open FarComparison (gaugeList coneError)
open FarConeRepresentation (warpCorrection freezingGradient freezingGradient_eq_zero_of_rho_le_half
  coneError_eq_warp_add_freezing)
open ModelMap (Vec3)

/-- The source's aggregation of component Lipschitz bounds, including the
factor two for the union of active freezing slots at the two points. -/
theorem coneError_secant_of_component_bounds (l m : ℕ) (hm : 2 ≤ m)
    {R K γ T ε μ A B : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 0 < T) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {x y : Vec3}
    (hx : ∀ i : Fin m, x ≠ center m i) (hy : ∀ i : Fin m, y ≠ center m i)
    (hxr : ∀ i : Fin m, rho R K γ i x ≤ T) (hyr : ∀ i : Fin m, rho R K γ i y ≤ T)
    (hwarp : ∀ i : Fin m, ‖warpCorrection l R K γ i x - warpCorrection l R K γ i y‖ ≤
      A * ‖CellMap.gauge R K γ i x - CellMap.gauge R K γ i y‖)
    (hfreeze : ∀ i : Fin m, ‖freezingGradient l R K γ i x - freezingGradient l R K γ i y‖ ≤
      B * ‖CellMap.gauge R K γ i x - CellMap.gauge R K γ i y‖) :
    ‖coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y‖ ≤
      (A + 2 * B) * ‖gaugeList m R K γ x - gaugeList m R K γ y‖ := by
  classical
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hR₁ : 1 / 2 ≤ R := by linarith only [hR]
  have hxφ (i : Fin m) := CellMap.phi_ne_zero hR₁ i (hφ i) (hx i)
  have hyφ (i : Fin m) := CellMap.phi_ne_zero hR₁ i (hφ i) (hy i)
  let P := gaugeList m R K γ x - gaugeList m R K γ y
  let E := (WithLp.toLp 2 (fun i : Fin m => warpCorrection l R K γ i x) : ConeBlocks l m) -
    WithLp.toLp 2 (fun i : Fin m => warpCorrection l R K γ i y)
  let W := fun i : Fin m => freezingGradient l R K γ i x - freezingGradient l R K γ i y
  have hE : ‖E‖ ≤ A * ‖P‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2 _ E, mul_pow, PiLp.norm_sq_eq_of_L2 _ P, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hwarp i) 2
  let active (z : Vec3) := Finset.univ.filter (fun i : Fin m => 1 / 2 < rho R K γ i z)
  have hcard (z : Vec3) (hz : ∀ i : Fin m, z ≠ center m i) : (active z).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hij
    have hi' : 1 / 2 < rho R K γ i z := (Finset.mem_filter.mp hi).2
    have hj' : 1 / 2 < rho R K γ j z := (Finset.mem_filter.mp hj).2
    have hball (k : Fin m) (hk : 1 / 2 ≤ rho R K γ k z) :
        z ∈ Metric.closedBall (center m k) (((1 / 2 : ℝ) * K * Real.sqrt m) ^ (-1 / γ)) := by
      have hz' : z ∈ {w | w ≠ center m k ∧ (1 / 2 : ℝ) ≤ rho R K γ k w} := ⟨hz k, hk⟩
      rw [CellMap.rho_superlevel_eq hm hR hK hγ hγ' le_rfl k (hφ k)] at hz'
      exact hz'.1
    have hrad := gauge_radius_le hm hK hγ hγ' (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl)
    exact Set.disjoint_left.mp (center_closedBall_disjoint hij hrad hrad) (hball i hi'.le) (hball j hj'.le)
  let S := active x ∪ active y
  have hS : S.card ≤ 2 := (Finset.card_union_le _ _).trans (add_le_add (hcard x hx) (hcard y hy))
  have hsum : ∑ i : Fin m, W i = ∑ i ∈ S, W i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have hix : rho R K γ i x ≤ 1 / 2 := le_of_not_gt fun h => hi (Finset.mem_union.mpr
      (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have hiy : rho R K γ i y ≤ 1 / 2 := le_of_not_gt fun h => hi (Finset.mem_union.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    dsimp only [W]
    rw [freezingGradient_eq_zero_of_rho_le_half hR₀ hK₀ i hxφ hix,
      freezingGradient_eq_zero_of_rho_le_half hR₀ hK₀ i hyφ hiy, sub_zero]
  have hW : ‖∑ i : Fin m, W i‖ ≤ 2 * B * ‖P‖ := by
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ S, ‖W i‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ S, B * ‖P‖ := Finset.sum_le_sum fun i _ => (hfreeze i).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p := 2) P i) hB)
      _ ≤ 2 * B * ‖P‖ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (mul_nonneg hB (norm_nonneg _))
  have heq : coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y = E + ∑ i : Fin m, W i := by
    rw [coneError_eq_warp_add_freezing l m hR₀ hK₀ hγ' hT hε hxφ hxr,
      coneError_eq_warp_add_freezing l m hR₀ hK₀ hγ' hT hε hyφ hyr]
    dsimp only [E, W]
    rw [Finset.sum_sub_distrib]
    abel
  rw [heq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hE hW)

end FatSingularSets.FarConeAssembly
