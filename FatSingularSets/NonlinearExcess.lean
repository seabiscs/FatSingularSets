module

public import FatSingularSets.FrozenComparison
public import FatSingularSets.LinearSystemScaling
public import FatSingularSets.LinearSystemExcess
public import FatSingularSets.MatrixRegularity

@[expose] public section

/-!
# Single-scale excess improvement from an interior Sobolev estimate
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

private theorem exists_linearComparison_contraction_parameters {C K : ℝ} {n : ℕ}
    (_hC : 0 ≤ C) (_hK : 0 ≤ K) :
    ∃ θ ϑ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < ϑ ∧
      K * (4 * C * (1 + ϑ ^ 2) * θ ^ 2 + 2 * θ⁻¹ ^ n * ϑ ^ 2) ≤ (1 / 2) ^ 2 := by
  let f (t : ℝ) := K * (4 * C * t ^ 2)
  have hc : Continuous f := continuous_const.mul (continuous_const.mul (continuous_id.pow 2))
  have he : ∀ᶠ t : ℝ in 𝓝 0, f t < 1 / 4 :=
    hc.continuousAt.eventually (p := fun v => v < 1 / 4) (gt_mem_nhds (by norm_num [f]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (show {t : ℝ | f t < 1 / 4} ∈ 𝓝 0 from he)
  let θ := min (r / 2) (1 / 2)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ₁ : θ ≤ 1 / 2 := min_le_right _ _
  have hθb : θ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hθ]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hsmall : f θ < 1 / 4 := hball hθb
  let g (t : ℝ) := K * (4 * C * (1 + t ^ 2) * θ ^ 2 + 2 * θ⁻¹ ^ n * t ^ 2)
  have hgc : Continuous g := by fun_prop
  have he' : ∀ᶠ t : ℝ in 𝓝 0, g t < 1 / 4 :=
    hgc.continuousAt.eventually (p := fun v => v < 1 / 4) (gt_mem_nhds (by
      simpa only [g, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, one_mul, mul_one]
        using hsmall))
  obtain ⟨s, hs, hball'⟩ := Metric.mem_nhds_iff.mp
    (show {t : ℝ | g t < 1 / 4} ∈ 𝓝 0 from he')
  have hspos : 0 < s / 2 := by positivity
  have hsb : s / 2 ∈ Metric.ball (0 : ℝ) s := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hspos]
    linarith
  refine ⟨θ, s / 2, hθ, hθ₁, hspos, ?_⟩
  have hfin : g (s / 2) < 1 / 4 := hball' hsb
  exact hfin.le.trans (by norm_num)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The higher-power estimate is applied on the smaller ball, while the
affine reference and the initial excess are measured on the full ball. -/
theorem IsLocalMinimizer.hasMatrixBallExcess_of_interior_power_bound {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U : Set (Euclidean n)} (hΩ : IsOpen Ω) (hUΩ : closure U ⊆ Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G)
    {η s C : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hs : 2 < s) (hC : 0 ≤ C)
    (hpower : let f := fun y => gradientMatrix (G y)
      ∀ x : Euclidean n, ∀ {r : ℝ}, 0 < r → ball x r ⊆ U →
        let m := ballAverage volume f x r
        let E := ballExcess volume f x r
        IntegrableOn (fun y => ‖f y - m‖ ^ s) (ball x (η * r)) ∧
        (∫ y in ball x (η * r), ‖f y - m‖ ^ s) ≤
          C * (volume : Measure (Euclidean n)).real (ball x r) * E ^ s) :
    ∀ M > 0, ∃ R ε θ κ : ℝ, 0 < R ∧ 0 < ε ∧ 0 < θ ∧ θ < 1 ∧
      0 ≤ κ ∧ κ < 1 ∧ HasBallExcessImprovement volume
        (fun y => gradientMatrix (G y)) U R M ε θ κ := by
  have hn0 : 0 < n := by omega
  obtain ⟨A0, hA0, hlin⟩ :=
    exists_linearSystem_matrix_oscillation_ball (N := N) (L := L) hn0 hF.1
  obtain ⟨θ, ϑ, hθ, hθh, hϑ, hcoef⟩ := exists_linearComparison_contraction_parameters (n := n)
    hA0.le (pow_nonneg (inv_nonneg.mpr hη.le) n)
  intro M _
  obtain ⟨ε, hε, hres⟩ := hF.exists_frozenHessian_relative_error M hs hC hϑ
  refine ⟨1, ε, θ * η, 1 / 2, zero_lt_one, hε, mul_pos hθ hη,
    (mul_le_of_le_one_right hθ.le hη₁).trans_lt (hθh.trans_lt (by norm_num)),
    by norm_num, by norm_num, ?_⟩
  intro x r hr hrR hsub hmean hsmall
  let M₀ := gradientMatrixCLM n N
  let f (z : Euclidean n) := M₀ (G z)
  let T := ballAverage volume G x r
  let m := ballAverage volume f x r
  let E := ballExcess volume f x r
  let V := (volume : Measure (Euclidean n)).real (ball x r)
  let U₁ := ball x (η * r)
  have hcb : closedBall x r ⊆ Ω := by
    rw [← closure_ball _ hr.ne']
    exact (closure_mono hsub).trans hUΩ
  have hcb₁ : closedBall x (η * r) ⊆ Ω :=
    (closedBall_subset_closedBall (mul_le_of_le_one_left hr.le hη₁)).trans hcb
  obtain ⟨_, hG⟩ := hmin.1.2 (closedBall x r) (isCompact_closedBall _ _) hcb
  have hGB := hG.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hf : MemLp f 2 (volume.restrict (ball x r)) := hGB.continuousLinearMap_comp M₀
  have hm : m = M₀ T := ballAverage_clm_comp M₀ (hGB.integrable (by norm_num))
  have hmean' : ‖m‖ ≤ M := hmean
  have hE : 0 ≤ E := ballExcess_nonneg _ _ _ _
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_ne_top
  have hηr : 0 < η * r := mul_pos hη hr
  have hU₁B : U₁ ⊆ ball x r := ball_subset_ball (mul_le_of_le_one_left hr.le hη₁)
  have hfD : MemLp (fun z => f z - m) 2 (volume.restrict (ball x r)) :=
    hf.sub (memLp_const m)
  have hfD₁ := hfD.mono_measure (Measure.restrict_mono hU₁B le_rfl)
  have hEeq : (∫ z in ball x r, ‖f z - m‖ ^ 2) = V * E ^ 2 := by
    rw [ballExcess_sq_eq_average, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hE₂ : (∫ z in U₁, ‖f z - m‖ ^ 2) ≤ V * E ^ 2 :=
    (setIntegral_mono_set (hfD.integrable_norm_pow (p := 2) (by decide))
      (.of_forall fun _ => sq_nonneg _) (.of_forall hU₁B)).trans_eq hEeq
  obtain ⟨hI, hQ⟩ := hpower x hr hsub
  have hres' := hres hmean' hE hsmall hV.le hfD₁ hI hE₂ hQ
  obtain ⟨w, H, hw, hcomp, hsol, herr⟩ := hmin.exists_frozenComparison hn hF hΩ hcb₁ T
  have hH : (∫ y in U₁, ‖gradientMatrix (H y)‖ ^ 2) ≤ ϑ ^ 2 * (V * E ^ 2) := by
    apply herr.trans
    have hmat (z : Euclidean n) : gradientMatrix (G z - T) = f z - m := by
      rw [hm]
      exact M₀.map_sub _ _
    simp_rw [hmat]
    change ν⁻¹ ^ 2 * (∫ y in U₁, ‖fderiv ℝ F (f y) - fderiv ℝ F (M₀ T) -
      fderiv ℝ (fderiv ℝ F) (M₀ T) (f y - m)‖ ^ 2) ≤ _
    rw [← hm]
    exact hres'
  let l (y : Euclidean n) := gradientMatrix (G y - T + H y)
  have hl : MemLp l 2 (volume.restrict U₁) := hcomp.2.1.continuousLinearMap_comp M₀
  obtain ⟨P, hP⟩ := hlin hηr (hF.frozenHessian_norm_le (gradientMatrix T))
    (hF.frozenHessian_coercive (gradientMatrix T)) hcomp hsol θ hθ hθh
  have herr' : (∫ y in U₁, ‖l y - (f y - m)‖ ^ 2) ≤
      ϑ ^ 2 * (∫ y in ball x r, ‖f y - m‖ ^ 2) := by
    have heq (y : Euclidean n) : l y - (f y - m) = gradientMatrix (H y) := by
      rw [hm]
      change M₀ (G y - T + H y) - (M₀ (G y) - M₀ T) = M₀ (H y)
      rw [map_add, map_sub, add_sub_cancel_left]
    simp_rw [heq]
    rwa [hEeq]
  have hP' : (∫ y in ball x (θ * (η * r)), ‖l y - P‖ ^ 2) ≤
      A0 * θ ^ (Module.finrank ℝ (Euclidean n) + 2) * (∫ y in U₁, ‖l y‖ ^ 2) := by
    change (∫ y in ball x ((η * r) * θ), ‖l y - P‖ ^ 2) ≤
      A0 * θ ^ (n + 2) * (∫ y in U₁, ‖l y‖ ^ 2) at hP
    simpa only [finrank_euclideanSpace, Fintype.card_fin, mul_comm θ (η * r)] using hP
  have hestimate := ballExcess_sq_le_of_linearComparison_inner volume hr hη hη₁ hθ
    (hθh.trans (by norm_num)) hA0.le hf hl P hP' herr'
  have hgoal : ballExcess volume f x ((θ * η) * r) ^ 2 ≤ ((1 / 2) * E) ^ 2 := by
    rw [mul_pow, mul_assoc]
    exact (by simpa only [finrank_euclideanSpace, Fintype.card_fin, mul_assoc] using hestimate :
      ballExcess volume f x (θ * (η * r)) ^ 2 ≤
        η⁻¹ ^ n * (4 * A0 * (1 + ϑ ^ 2) * θ ^ 2 + 2 * θ⁻¹ ^ n * ϑ ^ 2) * E ^ 2
      ).trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  exact le_of_sq_le_sq hgoal (mul_nonneg (by norm_num) hE)

end FatSingularSets
