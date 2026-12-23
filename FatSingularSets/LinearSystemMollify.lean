module

public import FatSingularSets.LinearSystem
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

/-!
# Local mollification for constant-coefficient linear systems
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal Topology

namespace FatSingularSets

/-- Mollification commutes with the linear weak equation on a smaller ball
when the support of the kernel fits in the intervening annulus. -/
theorem SolvesLinearSystem.mollify {n N : ℕ} {x₀ : Euclidean n} {r R ε : ℝ}
    (hgap : r + ε ≤ R) {ρ : Euclidean n → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hρs : support ρ ⊆ ball 0 ε)
    {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hG : Integrable G)
    (h : SolvesLinearSystem A (ball x₀ R) G) :
    SolvesLinearSystem A (ball x₀ r) (sobolevMollify ρ G) := by
  intro φ hφ
  let X := Euclidean n
  let M := gradientMatrixCLM n N
  let D (x : X) := M (fderiv ℝ φ x)
  let K (x y : X) := ρ y * A (M (G (x - y))) (D x)
  have hc : Continuous D := M.continuous.comp (hφ.1.continuous_fderiv (by simp))
  have hDc : HasCompactSupport D := by
    apply (hφ.2.1.fderiv ℝ).mono
    intro x hx
    by_contra hn
    exact hx (by simp [D, notMem_support.mp hn])
  obtain ⟨B, hB⟩ := hDc.exists_bound_of_continuous hc
  have hρL : Integrable ρ := hρ.integrable_of_hasCompactSupport hρc
  have hGM := M.integrable_comp hG
  let μ : Measure X := volume
  have hpres : MeasurePreserving (fun p : X × X => (p.2, p.1 - p.2)) (μ.prod μ) (μ.prod μ) := by
    simpa only [sub_eq_neg_add] using (measurePreserving_prod_neg_add_swap μ μ)
  have hcomp : AEStronglyMeasurable (fun p : X × X => M (G (p.1 - p.2))) (μ.prod μ) :=
    hGM.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).comp hpres.quasiMeasurePreserving)
  have hK : Integrable (uncurry K) (μ.prod μ) := by
    have hmajor := (hpres.integrable_comp_of_integrable (hρL.norm.mul_prod hGM.norm)).const_mul (‖A‖ * B)
    refine hmajor.mono' ?_ (.of_forall ?_)
    · exact (hρ.measurable.comp measurable_snd).aestronglyMeasurable.mul
        (A.continuous₂.comp_aestronglyMeasurable₂ hcomp (hc.comp continuous_fst).aestronglyMeasurable)
    · intro p
      change ‖ρ p.2 * A (M (G (p.1 - p.2))) (D p.1)‖ ≤
        (‖A‖ * B) * (‖ρ p.2‖ * ‖M (G (p.1 - p.2))‖)
      rw [norm_mul]
      calc
        _ ≤ ‖ρ p.2‖ * (‖A‖ * ‖M (G (p.1 - p.2))‖ * ‖D p.1‖) :=
          mul_le_mul_of_nonneg_left (((A _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))) (norm_nonneg _)
        _ ≤ ‖ρ p.2‖ * (‖A‖ * ‖M (G (p.1 - p.2))‖ * B) := by gcongr; exact hB _
        _ = _ := by ring
  have hrow (x : X) :
      A (M (sobolevMollify ρ G x)) (D x) = ∫ y, K x y := by
    let P : (X →L[ℝ] Euclidean N) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.apply ℝ ℝ (D x)).comp A).comp M
    have hgi : Integrable (fun y => ρ y • G (x - y)) :=
      hρc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hG.locallyIntegrable x
    rw [sobolevMollify_eq_integral]
    change P (∫ y, ρ y • G (x - y)) = _
    rw [← P.integral_comp_comm hgi]
    apply integral_congr_ae
    exact .of_forall fun y => by simp [K, P]
  have hcol (y : X) : (∫ x, K x y) = 0 := by
    by_cases hys : y ∈ support ρ
    · let ψ (x : X) := φ (x + y)
      have hψ : SmoothCompactlySupportedIn (ball x₀ R) ψ := by
        refine ⟨hφ.1.comp (contDiff_id.add contDiff_const),
          hφ.2.1.comp_homeomorph (Homeomorph.addRight y), ?_⟩
        intro x hx
        have hx' : x + y ∈ ball x₀ r :=
          hφ.2.2 (by
            change x ∈ tsupport (φ ∘ Homeomorph.addRight y) at hx
            rw [tsupport_comp_eq_preimage] at hx
            exact hx)
        have hdist := dist_triangle x (x + y) x₀
        have h₁ := mem_ball.mp hx'
        have h₂ := mem_ball_zero_iff.mp (hρs hys)
        rw [dist_comm x (x + y), dist_eq_norm (x + y) x, add_sub_cancel_left] at hdist
        exact mem_ball.mpr (by linarith)
      have hdψ (x : X) : fderiv ℝ ψ x = fderiv ℝ φ (x + y) := fderiv_comp_add_right y
      let F (x : X) := A (M (G x)) (D (x + y))
      have hF : (∫ x, F x) = 0 := by
        have htest := h.integral_eq_zero hψ
        simp_rw [hdψ] at htest
        exact htest
      have hshift (x : X) : K x y = ρ y * F (x - y) := by
        simp [K, F]
      simp_rw [hshift, integral_const_mul, integral_sub_right_eq_self, hF, mul_zero]
    · have hzero := notMem_support.mp hys
      simp [K, hzero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · change (∫ x, A (M (sobolevMollify ρ G x)) (D x)) = 0
    simp_rw [hrow]
    rw [integral_integral_swap hK]
    change (∫ y, ∫ x, K x y) = 0
    simp_rw [hcol, integral_zero]
  · intro x hx
    have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hφ.2.2 (tsupport_fderiv_subset ℝ (f := φ) hx')))
    change A (M _) (M (fderiv ℝ φ x)) = 0
    rw [hz, map_zero, map_zero]

/-- On a smaller ball, differentiation of a mollified zero extension
commutes with mollification of the local weak gradient. -/
theorem HasWeakFDerivOn.fderiv_sobolevMollify_indicator {n : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {x₀ : Euclidean n} {r R ε : ℝ} (hgap : r + ε ≤ R)
    {ρ : Euclidean n → ℝ} (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ closedBall 0 ε)
    {u : Euclidean n → Y} {G : Euclidean n → Euclidean n →L[ℝ] Y}
    (hu : HasWeakFDerivOn (ball x₀ R) u G)
    (hu₀ : LocallyIntegrable ((ball x₀ R).indicator u))
    (hG₀ : LocallyIntegrable ((ball x₀ R).indicator G)) :
    EqOn (fderiv ℝ (sobolevMollify ρ ((ball x₀ R).indicator u)))
      (sobolevMollify ρ ((ball x₀ R).indicator G)) (ball x₀ r) := by
  let X := Euclidean n
  let U := ball x₀ R
  let u₀ := U.indicator u
  let G₀ := U.indicator G
  let Bs : Y →L[ℝ] ℝ →L[ℝ] Y := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let Bd : (X →L[ℝ] Y) →L[ℝ] ℝ →L[ℝ] (X →L[ℝ] Y) := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let B' := Bs.precompR X
  have hρ₁ : ContDiff ℝ 1 ρ := hρ.of_le (WithTop.coe_le_coe.mpr (by simp))
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  have hd := (hρc.hasFDerivAt_convolution_right Bs hu₀ hρ₁ x).fderiv
  have hGint := hρc.convolutionExists_right Bd hG₀ hρ.continuous x
  have huint := (hρc.fderiv ℝ).convolutionExists_right B' hu₀ (hρ₁.continuous_fderiv (by norm_num)) x
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y v
  let ψ (y : X) := ρ (x - y)
  have hψ : SmoothCompactlySupportedIn U ψ := by
    refine ⟨hρ.comp (contDiff_const.sub contDiff_id), hρc.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
    change tsupport (ρ ∘ Homeomorph.subLeft x) ⊆ U
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have hy' : ‖x - y‖ ≤ ε := mem_closedBall_zero_iff.mp (hρs hy)
    have hh := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at hh
    exact mem_ball.mpr (by have := mem_ball.mp hx; linarith)
  have hψD (y : X) : fderiv ℝ ψ y v = -fderiv ℝ ρ (x - y) v := by
    have h₁ := (hρ₁.differentiable (by norm_num) (x - y)).hasFDerivAt
    have h₂ := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have heq := (h₁.comp y h₂).fderiv
    change (fderiv ℝ (ρ ∘ (x - ·)) y) v = _
    rw [heq]
    simp
  have hGcongr (y : X) : ψ y • G₀ y v = ψ y • G y v := by
    by_cases hy : y ∈ U
    · simp [G₀, hy]
    · have hzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hψ.2.2 h))
      simp [hzero]
  have hucongr (y : X) : fderiv ℝ ψ y v • u₀ y = fderiv ℝ ψ y v • u y := by
    by_cases hy : y ∈ U
    · simp [u₀, hy]
    · have hzero : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hy (hψ.2.2 (tsupport_fderiv_subset ℝ h)))
      simp [hzero]
  have hw := hu.2.2 ψ hψ v
  simp_rw [← hGcongr, ← hucongr, hψD, neg_smul, integral_neg, neg_neg] at hw
  change (∫ y, ρ (x - y) • G₀ y v) = ∫ y, fderiv ℝ ρ (x - y) v • u₀ y at hw
  change (fderiv ℝ (u₀ ⋆[Bs, volume] ρ) x) v = ((G₀ ⋆[Bd, volume] ρ) x) v
  rw [hd]
  change ev (∫ y, B' (u₀ y) (fderiv ℝ ρ (x - y))) = ev (∫ y, Bd (G₀ y) (ρ (x - y)))
  rw [← ev.integral_comp_comm huint, ← ev.integral_comp_comm hGint]
  exact hw.symm

end FatSingularSets
