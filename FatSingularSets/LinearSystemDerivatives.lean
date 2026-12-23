module

public import FatSingularSets.LinearSystem
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Differentiating a smooth solution of a constant-coefficient linear system
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

theorem gradientMatrix_derivative_direction {n N : ℕ}
    {u : Euclidean n → Euclidean N} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (x d : Euclidean n) :
    fderiv ℝ (fun y => gradientMatrix (fderiv ℝ u y)) x d =
      gradientMatrix (fderiv ℝ (fun y => fderiv ℝ u y d) x) := by
  let M := gradientMatrixCLM n N
  let ev : (Euclidean n →L[ℝ] Euclidean N) →L[ℝ] Euclidean N :=
    ContinuousLinearMap.apply ℝ (Euclidean N) d
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by norm_num) x
  have hc := (M.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have he := (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ (M ∘ fderiv ℝ u) x d =
    M (fderiv ℝ (ev ∘ fderiv ℝ u) x)
  rw [hc, he]
  change M (fderiv ℝ (fderiv ℝ u) x d) =
    M (ev.comp (fderiv ℝ (fderiv ℝ u) x))
  congr 1
  apply ContinuousLinearMap.ext
  intro q
  exact hu.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) d q

private theorem integrable_bilin_of_continuous_hasCompactSupport
    {X E F : Type*} [TopologicalSpace X] [MeasureSpace X] [OpensMeasurableSpace X]
     [IsFiniteMeasureOnCompacts (volume : Measure X)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {f : X → E} {g : X → F}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => B (f x) (g x)) := by
  apply Continuous.integrable_of_hasCompactSupport (B.continuous₂.comp (hf.prodMk hg))
  apply hc.mono
  intro x hx
  by_contra hn
  exact hx (by simp [notMem_support.mp hn])

/-- Every directional derivative of a globally smooth map satisfying the
constant-coefficient system on an open set satisfies the same system there. -/
theorem SolvesLinearSystem.directionalDerivative {n N : ℕ}
    {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {U : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (h : SolvesLinearSystem A U (fderiv ℝ u))
    (d : Euclidean n) :
    SolvesLinearSystem A U (fderiv ℝ (fun x => fderiv ℝ u x d)) := by
  intro φ hφ
  let M := gradientMatrixCLM n N
  let f := M ∘ fderiv ℝ u
  let g := M ∘ fderiv ℝ φ
  let ψ (x : Euclidean n) := fderiv ℝ φ x d
  have hψ : SmoothCompactlySupportedIn U ψ := ⟨
    (ContinuousLinearMap.apply ℝ (Euclidean N) d).contDiff.comp (hφ.1.fderiv_right (by simp)),
    hφ.2.1.fderiv_apply ℝ d, (tsupport_fderiv_apply_subset ℝ d).trans hφ.2.2⟩
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := M.contDiff.comp (hu.fderiv_right (by simp))
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := M.contDiff.comp (hφ.1.fderiv_right (by simp))
  have hgc : HasCompactSupport g := by
    apply (hφ.2.1.fderiv ℝ).mono
    intro x hx
    by_contra hn
    exact hx (by simp [g, notMem_support.mp hn])
  let Df (x : Euclidean n) := fderiv ℝ f x d
  let Dg (x : Euclidean n) := fderiv ℝ g x d
  have hDf : Continuous Df := (ContinuousLinearMap.apply ℝ _ d).continuous.comp
    (hf.continuous_fderiv (by simp))
  have hDg : Continuous Dg := (ContinuousLinearMap.apply ℝ _ d).continuous.comp
    (hg.continuous_fderiv (by simp))
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (v := d) (B := A)
    (integrable_bilin_of_continuous_hasCompactSupport A hDf hg.continuous hgc)
    (integrable_bilin_of_continuous_hasCompactSupport A hf.continuous hDg (hgc.fderiv_apply ℝ d))
    (integrable_bilin_of_continuous_hasCompactSupport A hf.continuous hg.continuous hgc)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  have he₁ (x : Euclidean n) : Df x = M (fderiv ℝ (fun y => fderiv ℝ u y d) x) :=
    gradientMatrix_derivative_direction hu x d
  have he₂ (x : Euclidean n) : Dg x = M (fderiv ℝ ψ x) :=
    gradientMatrix_derivative_direction hφ.1 x d
  change (∫ x, A (f x) (Dg x)) = -∫ x, A (Df x) (g x) at hparts
  simp_rw [he₁, he₂] at hparts
  have hzero : (∫ x, A (f x) (M (fderiv ℝ ψ x))) = 0 := h.integral_eq_zero hψ
  rw [hzero, eq_comm, neg_eq_zero] at hparts
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hparts
  · intro x hx
    have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hφ.2.2 (tsupport_fderiv_subset ℝ (f := φ) hx')))
    change A (M _) (M (fderiv ℝ φ x)) = 0
    rw [hz, map_zero, map_zero]

end FatSingularSets
