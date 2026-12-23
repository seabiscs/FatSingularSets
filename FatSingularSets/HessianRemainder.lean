module

public import FatSingularSets.LocalStationarity

@[expose] public section

/-!
# Remainder of the frozen Hessian

Continuity of the Hessian gives a uniform small remainder near every bounded
matrix. The upper ellipticity constant bounds the remainder globally.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace FatSingularSets

/-- The Hessian written as the derivative of the first derivative inherits
the lower ellipticity bound in the manuscript. -/
theorem IsUniformlyConvexIntegrand.frozenHessian_coercive {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (z W : GradientMatrix N n) :
    ν * ‖W‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) z W W := by
  simpa only [iteratedFDeriv_two_apply] using (hF.2.2.2 z W).1

/-- Operator norm bound for the frozen Hessian. -/
theorem IsUniformlyConvexIntegrand.frozenHessian_norm_le {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (z : GradientMatrix N n) :
    ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ L := by
  let Lnn : ℝ≥0 := ⟨L, hF.1.le.trans hF.2.1⟩
  have hlip : LipschitzWith Lnn (fderiv ℝ F) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm]
      change ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * dist x y
      rw [dist_eq_norm]
      exact hF.norm_fderiv_sub_le y x
  exact norm_fderiv_le_of_lipschitz ℝ hlip

/-- Global remainder bound in terms of the ellipticity constant. -/
theorem IsUniformlyConvexIntegrand.frozenHessian_remainder_le {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (z w : GradientMatrix N n) :
    ‖fderiv ℝ F w - fderiv ℝ F z - fderiv ℝ (fderiv ℝ F) z (w - z)‖ ≤
      (2 * L) * ‖w - z‖ := by
  calc
    _ ≤ ‖fderiv ℝ F w - fderiv ℝ F z‖ + ‖fderiv ℝ (fderiv ℝ F) z (w - z)‖ :=
      norm_sub_le _ _
    _ ≤ L * ‖w - z‖ + L * ‖w - z‖ :=
      add_le_add (hF.norm_fderiv_sub_le z w)
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hF.frozenHessian_norm_le z) (norm_nonneg _)))
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Uniform Taylor estimate for the flux when the frozen gradient is bounded. -/
theorem IsUniformlyConvexIntegrand.exists_frozenHessian_small_remainder {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z w : GradientMatrix N n, ‖z‖ ≤ M → ‖w - z‖ ≤ δ →
      ‖fderiv ℝ F w - fderiv ℝ F z - fderiv ℝ (fderiv ℝ F) z (w - z)‖ ≤ ε * ‖w - z‖ := by
  let d := fderiv ℝ F
  let K := closedBall (0 : GradientMatrix N n) (M + 1)
  have hc : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hd : ContDiff ℝ 1 d := hc.fderiv_right le_rfl
  have hd' : Continuous (fderiv ℝ d) := hd.continuous_fderiv (by norm_num)
  have hu : UniformContinuousOn (fderiv ℝ d) K :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hd'.continuousOn
  obtain ⟨η, hη, hsmall⟩ := (Metric.uniformContinuousOn_iff (f := fderiv ℝ d) (s := K)).mp hu ε hε
  refine ⟨min 1 (η / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro z w hz hw
  let δ := min 1 (η / 2)
  let A := fderiv ℝ d z
  let R := fun y => d y - A y
  have hdiff : Differentiable ℝ R :=
    (hd.differentiable (by norm_num)).sub A.differentiable
  have hzK : z ∈ K := by
    change dist z 0 ≤ M + 1
    rw [dist_zero_right]
    linarith
  have hzB : z ∈ closedBall z δ := mem_closedBall_self
    (le_min zero_le_one (by positivity))
  have hwB : w ∈ closedBall z δ := by simpa only [mem_closedBall, dist_eq_norm] using hw
  have hderiv (y : GradientMatrix N n) (hy : y ∈ closedBall z δ) :
      ‖fderiv ℝ R y‖ ≤ ε := by
    have hy' : ‖y - z‖ ≤ δ := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hyK : y ∈ K := by
      change dist y 0 ≤ M + 1
      rw [dist_zero_right]
      calc
        ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ M + 1 := by linarith [hy'.trans (min_le_left 1 (η / 2))]
    have hdist : dist y z < η := by
      rw [dist_eq_norm]
      linarith [hy'.trans (min_le_right 1 (η / 2))]
    have hres := hsmall y hyK z hzK hdist
    have hnres : ‖fderiv ℝ d y - fderiv ℝ d z‖ < ε := by
      exact (dist_eq_norm (fderiv ℝ d y) (fderiv ℝ d z)) ▸ hres
    change ‖fderiv ℝ (fun y => d y - A y) y‖ ≤ ε
    rw [fderiv_fun_sub (hd.differentiable (by norm_num) y) A.differentiableAt, A.fderiv]
    exact hnres.le
  have hestimate := (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hdiff.differentiableAt) hderiv hzB hwB
  have heq : R w - R z = d w - d z - A (w - z) := by
    dsimp [R]
    rw [map_sub]
    abel
  simpa only [heq, d, A] using hestimate

/-- The uniform Taylor estimate with the exceptional large gradients
controlled by a power strictly above two. -/
theorem IsUniformlyConvexIntegrand.exists_frozenHessian_squared_remainder_bound
    {n N : ℕ} {ν L : ℝ} {F : GradientMatrix N n → ℝ}
    (hF : IsUniformlyConvexIntegrand ν L F)
    (M : ℝ) {ε s : ℝ} (hε : 0 < ε) (hs : 2 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z w : GradientMatrix N n, ‖z‖ ≤ M →
      ‖fderiv ℝ F w - fderiv ℝ F z - fderiv ℝ (fderiv ℝ F) z (w - z)‖ ^ 2 ≤
        ε ^ 2 * ‖w - z‖ ^ 2 + B * ‖w - z‖ ^ s := by
  obtain ⟨δ, hδ, hsmall⟩ := hF.exists_frozenHessian_small_remainder M hε
  let B := (2 * L) ^ 2 / δ ^ (s - 2)
  have hdiv : 0 < δ ^ (s - 2) := Real.rpow_pos_of_pos hδ _
  have hB : 0 ≤ B := div_nonneg (sq_nonneg _) hdiv.le
  refine ⟨B, hB, ?_⟩
  intro z w hz
  let d := ‖w - z‖
  let e := ‖fderiv ℝ F w - fderiv ℝ F z - fderiv ℝ (fderiv ℝ F) z (w - z)‖
  change e ^ 2 ≤ ε ^ 2 * d ^ 2 + B * d ^ s
  by_cases hd : d ≤ δ
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hsmall z w hz hd) 2
    exact (by simpa only [e, d, mul_pow] using hsq :
      e ^ 2 ≤ ε ^ 2 * d ^ 2).trans (le_add_of_nonneg_right
        (mul_nonneg hB (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hδd : δ < d := lt_of_not_ge hd
    have hdp : 0 < d := hδ.trans hδd
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hF.frozenHessian_remainder_le z w) 2
    have hbound : e ^ 2 ≤ (2 * L) ^ 2 * d ^ 2 := by simpa only [e, d, mul_pow] using hsq
    have hp : δ ^ (s - 2) * d ^ 2 ≤ d ^ s := by
      conv_rhs => rw [show s = (s - 2) + (2 : ℝ) by ring, Real.rpow_add hdp, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ.le hδd.le (by linarith)) (sq_nonneg _)
    calc
      _ ≤ (2 * L) ^ 2 * d ^ 2 := hbound
      _ = B * (δ ^ (s - 2) * d ^ 2) := by
        dsimp only [B]
        rw [← mul_assoc, div_mul_cancel₀ _ hdiv.ne']
      _ ≤ B * d ^ s := mul_le_mul_of_nonneg_left hp hB
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))

set_option maxHeartbeats 1000000 in
/-- A bound on the higher-power oscillation makes the squared flux error
an arbitrarily small multiple of the reference squared oscillation. -/
theorem IsUniformlyConvexIntegrand.exists_frozenHessian_relative_error
    {n N : ℕ} {ν L : ℝ} {F : GradientMatrix N n → ℝ}
    (hF : IsUniformlyConvexIntegrand ν L F)
    (M : ℝ) {s C ϑ : ℝ} (hs : 2 < s) (_hC : 0 ≤ C) (hϑ : 0 < ϑ) :
    ∃ ε > 0, ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      {m : GradientMatrix N n} (_hm : ‖m‖ ≤ M)
      {Z : X → GradientMatrix N n} {E V : ℝ} (_hE : 0 ≤ E) (_hEε : E ≤ ε) (_hV : 0 ≤ V)
      (_hZ : MemLp (fun x => Z x - m) 2 μ)
      (_hsInt : Integrable (fun x => ‖Z x - m‖ ^ s) μ)
      (_h2 : (∫ x, ‖Z x - m‖ ^ 2 ∂μ) ≤ V * E ^ 2)
      (_hq : (∫ x, ‖Z x - m‖ ^ s ∂μ) ≤ C * V * E ^ s),
      ν⁻¹ ^ 2 * ∫ x, ‖fderiv ℝ F (Z x) - fderiv ℝ F m -
        fderiv ℝ (fderiv ℝ F) m (Z x - m)‖ ^ 2 ∂μ ≤ ϑ ^ 2 * (V * E ^ 2) := by
  let a := ν * ϑ / 2
  have ha : 0 < a := by dsimp [a]; positivity [hF.1]
  obtain ⟨B, hB, hbound⟩ := hF.exists_frozenHessian_squared_remainder_bound M ha hs
  have hs2 : 0 < s - 2 := by linarith
  have hcont : ContinuousAt (fun e : ℝ => B * C * e ^ (s - 2)) 0 :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousAt
  have hev : ∀ᶠ e : ℝ in 𝓝 0, B * C * e ^ (s - 2) < a ^ 2 := by
    exact hcont.eventually (p := fun y => y < a ^ 2)
      (gt_mem_nhds (by simp [Real.zero_rpow hs2.ne']; positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (show {e : ℝ | B * C * e ^ (s - 2) < a ^ 2} ∈ 𝓝 0 from hev)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro X iX μ m hm Z E V hE hEε hV hZ hsInt h2 hq
  let R (x : X) := fderiv ℝ F (Z x) - fderiv ℝ F m - fderiv ℝ (fderiv ℝ F) m (Z x - m)
  have hc : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hzm : AEStronglyMeasurable Z μ := by
    have hh := hZ.aestronglyMeasurable.add (aestronglyMeasurable_const (b := m))
    have heq : (fun x => Z x - m) + (fun _ => m) = Z :=
      funext fun _ => sub_add_cancel _ _
    exact heq ▸ hh
  have hRm : AEStronglyMeasurable R μ :=
    (((hc.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hzm).sub
      aestronglyMeasurable_const).sub
      ((fderiv ℝ (fderiv ℝ F) m).continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
  have hR : MemLp R 2 μ :=
    MemLp.of_le_mul hZ hRm (.of_forall fun x => hF.frozenHessian_remainder_le m (Z x))
  have hInt2 : Integrable (fun x => ‖Z x - m‖ ^ 2) μ := hZ.integrable_norm_pow (by decide)
  have hIntR : Integrable (fun x => ‖R x‖ ^ 2) μ := hR.integrable_norm_pow (by decide)
  have hcal : (∫ x, ‖R x‖ ^ 2 ∂μ) ≤ a ^ 2 * (V * E ^ 2) + B * (C * V * E ^ s) := by
    calc
      _ ≤ ∫ x, a ^ 2 * ‖Z x - m‖ ^ 2 + B * ‖Z x - m‖ ^ s ∂μ :=
        integral_mono hIntR ((hInt2.const_mul _).add (hsInt.const_mul _))
          (fun x => hbound m (Z x) hm)
      _ = a ^ 2 * (∫ x, ‖Z x - m‖ ^ 2 ∂μ) + B * (∫ x, ‖Z x - m‖ ^ s ∂μ) := by
        rw [integral_add (hInt2.const_mul _) (hsInt.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hq hB)
  have hEδ : E ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hE]
    linarith
  have hEmul : B * C * E ^ (s - 2) ≤ a ^ 2 := (hball hEδ).le
  have hEpow : E ^ s = E ^ (s - 2) * E ^ 2 := by
    rcases hE.eq_or_lt with hzero | hpos
    · simp [← hzero, Real.zero_rpow (by linarith : s ≠ 0)]
    · rw [← Real.rpow_two, ← Real.rpow_add hpos, sub_add_cancel]
  have htotal : (∫ x, ‖R x‖ ^ 2 ∂μ) ≤ (ν * ϑ) ^ 2 * (V * E ^ 2) := by
    apply hcal.trans
    have hbnd := mul_le_mul_of_nonneg_right hEmul (mul_nonneg hV (sq_nonneg E))
    rw [hEpow]
    dsimp [a] at hbnd ⊢
    nlinarith only [hbnd, mul_nonneg (sq_nonneg (ν * ϑ)) (mul_nonneg hV (sq_nonneg E))]
  change ν⁻¹ ^ 2 * (∫ x, ‖R x‖ ^ 2 ∂μ) ≤ _
  calc
    _ ≤ ν⁻¹ ^ 2 * ((ν * ϑ) ^ 2 * (V * E ^ 2)) :=
      mul_le_mul_of_nonneg_left htotal (sq_nonneg _)
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, show ν⁻¹ * (ν * ϑ) = ϑ by
        rw [← mul_assoc, inv_mul_cancel₀ hF.1.ne', one_mul]]

end FatSingularSets
