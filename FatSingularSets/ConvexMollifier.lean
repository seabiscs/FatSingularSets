module

public import FatSingularSets.SmoothCurvature
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Mollification with uniform curvature bounds

Convolution with a nonnegative normalized bump preserves the convex
quadratic offset and the Lipschitz bound of the derivative.
-/

open Filter Function MeasureTheory Metric Set
open scoped Convolution RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- First-order Taylor estimate following directly from the mean value inequality. -/
theorem norm_tangent_remainder_le {f : V → ℝ} (hd : Differentiable ℝ f)
    {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) (x y : V) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  let r := ‖y - x‖
  have hx : x ∈ closedBall x r := mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ closedBall x r := by rw [mem_closedBall, dist_eq_norm]
  have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hd z) (φ := fderiv ℝ f x) (C := L * r)
    (fun z hz => (hf z x).trans
      (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_eq_norm] using hz) hL)) hx hy
  simpa only [r, pow_two, mul_assoc] using h

variable [MeasurableSpace V]

/-- Scalar mollification by the normalized bump in a Haar measure. -/
noncomputable def mollify (μ : Measure V) (b : ContDiffBump (0 : V)) (f : V → ℝ) : V → ℝ :=
  b.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f

theorem mollify_apply (μ : Measure V) (b : ContDiffBump (0 : V)) (f : V → ℝ) (x : V) :
    mollify μ b f x = ∫ y, b.normed μ y * f (x - y) ∂μ := rfl

variable [BorelSpace V] [FiniteDimensional ℝ V]

variable (μ : Measure V) [μ.IsAddHaarMeasure] (b : ContDiffBump (0 : V))

private theorem integrable_mollify_smul {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {h : V → W} (hh : Continuous h) :
    Integrable (fun y => b.normed μ y • h y) μ :=
  (b.continuous_normed.smul hh).integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right

/-- Smoothness follows by differentiating the compactly supported bump. -/
theorem contDiff_mollify {f : V → ℝ} (hf : Continuous f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify μ b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hf.locallyIntegrable

/-- The first derivative is also the convolution of the first derivative of the input. -/
theorem fderiv_mollify {f : V → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) (x : V) :
    fderiv ℝ (mollify μ b f) x = ∫ y, b.normed μ y • fderiv ℝ f (x - y) ∂μ := by
  let ρ := b.normed μ
  let C := ‖fderiv ℝ f x‖ + L * (1 + b.rOut)
  have hG : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcont (z : V) : Continuous (fun t => ρ t * f (z - t)) :=
    b.continuous_normed.mul (hf.continuous.comp (continuous_const.sub continuous_id))
  have hdiff (t z : V) : HasFDerivAt (fun z => ρ t * f (z - t))
      (ρ t • fderiv ℝ f (z - t)) z := by
    have hh := ((hf.differentiable one_ne_zero (z - t)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub (hasFDerivAt_const t z))).const_mul (ρ t)
    simpa only [id_eq, sub_zero, ContinuousLinearMap.comp_id, Function.comp_apply, Pi.sub_def] using hh
  have hbound (t z : V) (hz : z ∈ ball x (1 : ℝ)) :
      ‖ρ t • fderiv ℝ f (z - t)‖ ≤ ρ t * C := by
    by_cases ht : t ∈ ball (0 : V) b.rOut
    · have hρ := b.nonneg_normed (μ := μ) t
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
      apply mul_le_mul_of_nonneg_left _ hρ
      have hdist : ‖z - t - x‖ ≤ 1 + b.rOut := by
        have h₁ : ‖z - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
        have h₂ : ‖t‖ < b.rOut := by simpa only [mem_ball, dist_zero_right] using ht
        rw [show z - t - x = (z - x) - t by abel]
        exact (norm_sub_le _ _).trans (add_le_add h₁.le h₂.le)
      calc
        ‖fderiv ℝ f (z - t)‖ ≤ ‖fderiv ℝ f (z - t) - fderiv ℝ f x‖ + ‖fderiv ℝ f x‖ := by
          simpa only [sub_add_cancel] using norm_add_le (fderiv ℝ f (z - t) - fderiv ℝ f x) (fderiv ℝ f x)
        _ ≤ C := by
          dsimp only [C]
          rw [add_comm]
          exact add_le_add_right ((hLip _ _).trans (mul_le_mul_of_nonneg_left hdist hL)) _
    · have hzρ : ρ t = 0 := by
        apply notMem_support.mp
        rwa [b.support_normed_eq]
      rw [hzρ, zero_smul, zero_mul, norm_zero]
  have hi : Integrable (fun t => ρ t * C) μ :=
    (b.continuous_normed.mul continuous_const).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.mul_right
  have hM : Continuous (fun t => ρ t • fderiv ℝ f (x - t)) :=
    b.continuous_normed.smul (hG.comp (continuous_const.sub continuous_id))
  have hF := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun z t => ρ t * f (z - t)) (F' := fun z t => ρ t • fderiv ℝ f (z - t))
    (ball_mem_nhds x one_pos) (Eventually.of_forall fun z => (hcont z).aestronglyMeasurable)
    ((hcont x).integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right)
    hM.aestronglyMeasurable (Eventually.of_forall hbound) hi
    (Eventually.of_forall fun t z _ => hdiff t z)
  exact hF.fderiv

/-- The convolution has the same quantitative bound on the derivative. -/
theorem norm_fderiv_mollify_sub_le {f : V → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) (x z : V) :
    ‖fderiv ℝ (mollify μ b f) x - fderiv ℝ (mollify μ b f) z‖ ≤ L * ‖x - z‖ := by
  let ρ := b.normed μ
  have hi (w : V) : Integrable (fun t => ρ t • fderiv ℝ f (w - t)) μ :=
    integrable_mollify_smul μ b ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
  rw [fderiv_mollify μ b hf hL hLip, fderiv_mollify μ b hf hL hLip, ← integral_sub (hi x) (hi z)]
  have hb : ∫ t, ρ t * (L * ‖x - z‖) ∂μ = L * ‖x - z‖ := by
    rw [integral_mul_const, b.integral_normed, one_mul]
  rw [← hb]
  apply norm_integral_le_of_norm_le
    ((b.continuous_normed.mul continuous_const).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.mul_right)
  filter_upwards with t
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed _)]
  apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed _)
  have hh := hLip (x - t) (z - t)
  rw [show x - t - (z - t) = x - z by abel] at hh
  exact hh

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem convexOn_translated_sub_norm_sq {f : V → ℝ} {a : ℝ}
    (hf : ConvexOn ℝ univ (fun x => f x - a * ‖x‖ ^ 2)) (t : V) :
    ConvexOn ℝ univ (fun x => f (x - t) - a * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  have he (z : V) : f (z - t) - a * ‖z‖ ^ 2 =
      (f (z - t) - a * ‖z - t‖ ^ 2) + a * (‖t‖ ^ 2 - 2 * ⟪z, t⟫) := by
    rw [norm_sub_sq_real]
    ring
  have hlin : r • x + s • y - t = r • (x - t) + s • (y - t) := by
    rw [smul_sub, smul_sub]
    have h : r • t + s • t = t := by rw [← add_smul, hrs, one_smul]
    calc
      _ = r • x + s • y - (r • t + s • t) := by rw [h]
      _ = _ := by abel
  have h := hf.2 (mem_univ (x - t)) (mem_univ (y - t)) hr hs hrs
  rw [← hlin] at h
  simp only [smul_eq_mul] at h ⊢
  rw [he, he, he, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hcoef := congrArg (fun q : ℝ => q * a * ‖t‖ ^ 2) hrs
  linarith only [h, hcoef]

/-- Mollification preserves convexity after subtracting the same squared-norm offset. -/
theorem convexOn_mollify_sub_norm_sq {f : V → ℝ} (hf : Continuous f) {a : ℝ}
    (hcv : ConvexOn ℝ univ (fun x => f x - a * ‖x‖ ^ 2)) :
    ConvexOn ℝ univ (fun x => mollify μ b f x - a * ‖x‖ ^ 2) := by
  let ρ := b.normed μ
  let g (x t : V) := ρ t * (f (x - t) - a * ‖x‖ ^ 2)
  have hc := b.continuous_normed (μ := μ)
  have hg (x : V) : Continuous (g x) :=
    hc.mul ((hf.comp ((continuous_const (y := x)).sub continuous_id)).sub continuous_const)
  have hi (x : V) : Integrable (g x) μ :=
    (hg x).integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
  have hval (x : V) : mollify μ b f x - a * ‖x‖ ^ 2 = ∫ t, g x t ∂μ := by
    have hc₀ : Continuous (fun t => ρ t * f (x - t)) :=
      hc.mul (hf.comp ((continuous_const (y := x)).sub continuous_id))
    have hi₀ : Integrable (fun t => ρ t * f (x - t)) μ :=
      hc₀.integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
    have hic : Integrable (fun t => ρ t * (a * ‖x‖ ^ 2)) μ :=
      (hc.mul continuous_const).integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
    unfold g
    simp_rw [mul_sub]
    rw [integral_sub hi₀ hic, integral_mul_const, b.integral_normed, one_mul, mollify_apply]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  simp only [smul_eq_mul, hval]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi x).const_mul _) ((hi y).const_mul _)]
  apply integral_mono_ae (hi _) (((hi x).const_mul _).add ((hi y).const_mul _))
  filter_upwards with t
  have h := (convexOn_translated_sub_norm_sq hcv t).2 (mem_univ x) (mem_univ y) hr hs hrs
  simp only [smul_eq_mul] at h
  simp only [g, Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left h (b.nonneg_normed (μ := μ) t)]

include μ in
/-- A common mollification radius gives uniform C¹ approximation on a
compact set while preserving the original convex quadratic offset
and the Lipschitz bound of the derivative. -/
theorem exists_contDiff_mollify_close {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    {a L : ℝ} (hL : 0 ≤ L)
    (hcv : ConvexOn ℝ univ (fun x => f x - a * ‖x‖ ^ 2))
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖)
    {K : Set V} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : V → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) F ∧
      ConvexOn ℝ univ (fun x => F x - a * ‖x‖ ^ 2) ∧
      (∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) ∧
      ∀ x ∈ K, ‖F x - f x‖ ≤ ε ∧ ‖fderiv ℝ F x - fderiv ℝ f x‖ ≤ ε := by
  have hD := hf.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  let B := max M 0 + L + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  let r := min 1 (ε / B)
  have hr : 0 < r := lt_min one_pos (div_pos hε hB)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hr₂ : r * B ≤ ε := (le_div_iff₀ hB).mp (min_le_right _ _)
  let ρ : ContDiffBump (0 : V) := ⟨r / 2, r, by positivity, by linarith only [hr]⟩
  use mollify μ ρ f
  refine ⟨contDiff_mollify μ ρ hf.continuous, convexOn_mollify_sub_norm_sq μ ρ hf.continuous hcv,
    norm_fderiv_mollify_sub_le μ ρ hf hL hLip, ?_⟩
  intro x hx
  have hMB : ‖fderiv ℝ f x‖ + L ≤ B := by
    have h := (hM x hx).trans (le_max_left M 0)
    dsimp only [B]
    linarith only [h]
  constructor
  · have hh := ρ.dist_normed_convolution_le (μ := μ) (x₀ := x)
      (g := f) (ε := ε) hf.continuous.aestronglyMeasurable
    rw [← dist_eq_norm]
    apply hh
    intro y hy
    have hn : ‖y - x‖ ≤ r := by
      simpa only [dist_eq_norm] using (show dist y x < r from hy).le
    have ht := norm_tangent_remainder_le (hf.differentiable one_ne_zero) hL hLip x y
    have he := norm_add_le (f y - f x - fderiv ℝ f x (y - x)) (fderiv ℝ f x (y - x))
    rw [sub_add_cancel] at he
    rw [dist_eq_norm]
    calc
      _ ≤ L * ‖y - x‖ ^ 2 + ‖fderiv ℝ f x‖ * ‖y - x‖ :=
        he.trans (add_le_add ht ((fderiv ℝ f x).le_opNorm _))
      _ ≤ r * (‖fderiv ℝ f x‖ + L) := by
        have h₁ := mul_le_mul_of_nonneg_left hn (norm_nonneg (fderiv ℝ f x))
        have h₂ : ‖y - x‖ ^ 2 ≤ r := by
          rw [pow_two]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hn.trans hr₁)).trans hn
        nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ hL]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hMB hr.le).trans hr₂
  · rw [fderiv_mollify μ ρ hf hL hLip, ← dist_eq_norm]
    have hh := ρ.dist_normed_convolution_le (μ := μ) (x₀ := x)
      (g := fderiv ℝ f) (ε := ε) hD.aestronglyMeasurable
    apply hh
    intro y hy
    have hn : ‖y - x‖ ≤ r := by
      simpa only [dist_eq_norm] using (show dist y x < r from hy).le
    rw [dist_eq_norm]
    have hLB : L ≤ B := (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ f x))).trans hMB
    calc
      _ ≤ L * r := (hLip y x).trans (mul_le_mul_of_nonneg_left hn hL)
      _ ≤ r * B := by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left hLB hr.le
      _ ≤ ε := hr₂

end FatSingularSets
