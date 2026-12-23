module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-!
# Weak derivatives on open Euclidean domains

The domains, weak derivatives, and Dirichlet tests used for the functionals
in (1.1) of *Fat singular sets of minima of uniformly convex integrals*.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace FatSingularSets

section TestFunctions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function with compact support in the domain. -/
def SmoothCompactlySupportedIn (Ω : Set E) (φ : E → F) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

end TestFunctions

section Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Distributional gradient, tested against scalar smooth test functions in each direction.
The Bochner integrals over the ambient space only see the support of the test function. -/
def HasWeakFDerivOn (Ω : Set E) (u : E → F) (G : E → E →L[ℝ] F) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn G Ω ∧
  ∀ (φ : E → ℝ), SmoothCompactlySupportedIn Ω φ → ∀ v : E,
    (∫ x, φ x • G x v) = -(∫ x, (fderiv ℝ φ x v) • u x)

/-- A (W^{1,p}) function with its weak gradient supplied. -/
def HasW1pGradient (p : ℝ≥0∞) (Ω : Set E) (u : E → F) (G : E → E →L[ℝ] F) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω) ∧ HasWeakFDerivOn Ω u G

/-- (W^{2,p}) membership, expressed using two successive weak derivatives. -/
def MemW2p (p : ℝ≥0∞) (Ω : Set E) (u : E → F) : Prop :=
  ∃ (G : E → E →L[ℝ] F) (H : E → E →L[ℝ] (E →L[ℝ] F)),
    HasW1pGradient p Ω u G ∧ HasW1pGradient p Ω G H

/-- Membership of (W^{1,p}_0) with the weak gradient supplied. Smooth compactly
supported tests approximate the function and its gradient in the Sobolev norm. -/
def HasW1pZeroGradient (p : ℝ≥0∞) (Ω : Set E) (u : E → F)
    (G : E → E →L[ℝ] F) : Prop :=
  HasW1pGradient p Ω u G ∧
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ φ : E → F, SmoothCompactlySupportedIn Ω φ ∧
        eLpNorm (φ - u) p (volume.restrict Ω) < ε ∧
        eLpNorm (fderiv ℝ φ - G) p (volume.restrict Ω) < ε

omit [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- Weak differentiation is local on the domain. -/
theorem HasWeakFDerivOn.mono {Ω U : Set E} {u : E → F} {G : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn Ω u G) (hU : U ⊆ Ω) : HasWeakFDerivOn U u G := by
  refine ⟨h.1.mono_set hU, h.2.1.mono_set hU, ?_⟩
  intro φ hφ v
  exact h.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hU⟩ v

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- Local integrability suffices for integrability after multiplying by a
continuous test function with compact support in the domain. -/
theorem integrable_test_smul {Ω : Set E} {f : E → F} (hf : LocallyIntegrableOn f Ω)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) : Integrable (fun x => φ x • f x) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hf.integrableOn_compact_subset hφΩ hφc).smul_of_top_right
      (hφ.memLp_top_of_hasCompactSupport hφc _)
  · intro x hx
    by_contra hn
    exact hx (by simp only [image_eq_zero_of_notMem_tsupport hn, zero_smul])

/-- The distributional gradient is unique up to equality almost everywhere. -/
theorem HasWeakFDerivOn.ae_eq {Ω : Set E} (hΩ : IsOpen Ω) {u : E → F}
    {G H : E → E →L[ℝ] F} (hG : HasWeakFDerivOn Ω u G) (hH : HasWeakFDerivOn Ω u H) :
    G =ᵐ[volume.restrict Ω] H := by
  let b := Module.finBasis ℝ E
  have heval (j : Fin (Module.finrank ℝ E)) :
      (fun x => G x (b j)) =ᵐ[volume.restrict Ω] (fun x => H x (b j)) := by
    let eval := ContinuousLinearMap.apply ℝ F (b j)
    have hGl : LocallyIntegrableOn (fun x => G x (b j)) Ω :=
      eval.locallyIntegrableOn_comp hG.2.1
    have hHl : LocallyIntegrableOn (fun x => H x (b j)) Ω :=
      eval.locallyIntegrableOn_comp hH.2.1
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hGl.sub hHl) (by
      intro φ hφ hφc hφΩ
      change ∫ x, φ x • (G x (b j) - H x (b j)) = _
      simp_rw [smul_sub]
      rw [integral_sub (integrable_test_smul hGl hφ.continuous hφc hφΩ)
        (integrable_test_smul hHl hφ.continuous hφc hφΩ),
        hG.2.2 φ ⟨hφ, hφc, hφΩ⟩ (b j), hH.2.2 φ ⟨hφ, hφc, hφΩ⟩ (b j), sub_self])
    filter_upwards [hz] with x hx hxΩ
    exact sub_eq_zero.mp (hx hxΩ)
  filter_upwards [ae_all_iff.mpr heval] with x hx
  apply ContinuousLinearMap.coe_injective
  exact b.ext hx

omit [CompleteSpace F] in
/-- On an open set where the function is continuously differentiable, its
classical differential is a weak differential. -/
theorem HasWeakFDerivOn.of_contDiffOn [Measure.IsAddHaarMeasure (volume : Measure E)]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → F} (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakFDerivOn Ω u (fderiv ℝ u) := by
  have hud := hu.differentiableOn_one
  have hgc : ContinuousOn (fderiv ℝ u) Ω :=
    (hu.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).congr
      (fun x hx => (fderivWithin_of_isOpen hΩ hx).symm)
  have hul : LocallyIntegrableOn u Ω := hu.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have hgl : LocallyIntegrableOn (fderiv ℝ u) Ω :=
    hgc.locallyIntegrableOn hΩ.measurableSet
  refine ⟨hul, hgl, ?_⟩
  rintro φ ⟨hφ, hφc, hφΩ⟩ v
  have hφ₀ : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv hφ₀)
  have hdφc := hφc.fderiv_apply ℝ v
  have hv : LocallyIntegrableOn (fun x => fderiv ℝ u x v) Ω :=
    (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hgl
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (integrable_test_smul hul hdφ hdφc ((tsupport_fderiv_apply_subset ℝ v).trans hφΩ))
    (integrable_test_smul hv hφ.continuous hφc hφΩ)
    (integrable_test_smul hul hφ.continuous hφc hφΩ)
    (fun x _ => hφ.differentiable hφ₀ x)
    (fun x hx => (hud x (hφΩ hx)).differentiableAt (hΩ.mem_nhds (hφΩ hx)))

/-- The weak gradient and classical gradient agree almost everywhere on any
open subset where the function is continuously differentiable. -/
theorem HasWeakFDerivOn.ae_eq_fderiv_on [Measure.IsAddHaarMeasure (volume : Measure E)]
    {Ω U : Set E} {u : E → F} {G : E → E →L[ℝ] F} (h : HasWeakFDerivOn Ω u G)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hu : ContDiffOn ℝ 1 u U) :
    G =ᵐ[volume.restrict U] fderiv ℝ u :=
  (h.mono hUΩ).ae_eq hU (of_contDiffOn hU hu)

omit [FiniteDimensional ℝ E] in
/-- Composing a Sobolev map with a continuous linear map commutes with weak differentiation. -/
theorem HasWeakFDerivOn.clm_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {Ω : Set E} {u : E → F} {G : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn Ω u G) (A : F →L[ℝ] W) :
    HasWeakFDerivOn Ω (A ∘ u) (fun x => A.comp (G x)) := by
  refine ⟨A.locallyIntegrableOn_comp h.1,
    (ContinuousLinearMap.compL ℝ E F W A).locallyIntegrableOn_comp h.2.1, ?_⟩
  rintro φ ⟨hφ, hφc, hφΩ⟩ v
  have hφ₀ : (↑(⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv hφ₀)
  have hv : LocallyIntegrableOn (fun x => G x v) Ω :=
    (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp h.2.1
  have h₁ := integrable_test_smul hv hφ.continuous hφc hφΩ
  have h₂ := integrable_test_smul h.1 hdφ (hφc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hφΩ)
  calc
    (∫ x, φ x • (A.comp (G x)) v) = A (∫ x, φ x • G x v) := by
      simpa only [map_smul, ContinuousLinearMap.comp_apply] using A.integral_comp_comm h₁
    _ = -(A (∫ x, fderiv ℝ φ x v • u x)) := by
      rw [h.2.2 φ ⟨hφ, hφc, hφΩ⟩ v, map_neg]
    _ = -(∫ x, fderiv ℝ φ x v • (A ∘ u) x) := by
      rw [← A.integral_comp_comm h₂]
      simp only [map_smul, Function.comp_apply]

end Sobolev

end FatSingularSets
