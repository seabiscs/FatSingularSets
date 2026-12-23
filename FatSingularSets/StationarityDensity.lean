module

public import FatSingularSets.EnergyGap
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-!
# Extension of stationarity to zero-trace tests

The density argument after (EL-n) in the proof of Theorem 1.1 uses the
continuous pairing of two `L²` fields.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace FatSingularSets

/-- A matrix-valued derivative paired with an `L²` coefficient field defines
a continuous functional on the space of linear-map-valued gradients. If it
vanishes on smooth compactly supported tests, it vanishes on zero-trace
Sobolev variations. -/
theorem stationary_on_W12Zero_of_smooth {n N : ℕ} {Ω : Set (Euclidean n)}
    {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (hQ : MemLp Q 2 (volume.restrict Ω))
    (hs : ∀ ψ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω ψ →
      (∫ x in Ω, Q x (gradientMatrix (fderiv ℝ ψ x))) = 0)
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pZeroGradient 2 Ω φ H) :
    (∫ x in Ω, Q x (gradientMatrix (H x))) = 0 := by
  let μ := volume.restrict Ω
  let V := Euclidean n →L[ℝ] Euclidean N
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
      (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let B : (GradientMatrix N n →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ).comp (gradientMatrixCLM n N)).flip
  let A : Lp V 2 μ →L[ℝ] ℝ := B.lpPairing μ 2 2 (hQ.toLp Q)
  have hA (K : Euclidean n → V) (hK : MemLp K 2 μ) :
      A (hK.toLp K) = ∫ x, Q x (gradientMatrix (K x)) ∂μ := by
    change B.lpPairing μ 2 2 (hQ.toLp Q) (hK.toLp K) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hQ.coeFn_toLp, hK.coeFn_toLp] with x hxQ hxK
    rw [hxQ, hxK]
    rfl
  have hH : MemLp H 2 μ := hφ.1.2.1
  let S : Set (Lp V 2 μ) := {K | A K = 0}
  have hclosed : IsClosed S := isClosed_eq A.continuous continuous_const
  have hcl : hH.toLp H ∈ closure S := by
    apply EMetric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨ψ, hψ, _, happrox⟩ := hφ.2 ε hε
    have hKvol : MemLp (fderiv ℝ ψ) 2 (volume : Measure (Euclidean n)) :=
      (hψ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        (hψ.2.1.fderiv (𝕜 := ℝ))
    have hK : MemLp (fderiv ℝ ψ) 2 μ := hKvol.mono_measure Measure.restrict_le_self
    have hmem : hK.toLp (fderiv ℝ ψ) ∈ S := (hA _ hK).trans (hs ψ hψ)
    refine ⟨hK.toLp (fderiv ℝ ψ), hmem, ?_⟩
    rw [edist_comm, Lp.edist_toLp_toLp _ _ hK hH]
    exact happrox
  have hstationary : A (hH.toLp H) = 0 := by
    change hH.toLp H ∈ S
    rwa [hclosed.closure_eq] at hcl
  exact (hA H hH).symm.trans hstationary

/-- The extension of the Euler–Lagrange equation from smooth tests to
`W^{1,2}_0` for the normalized uniformly convex integrands of the paper. -/
theorem integrand_stationary_on_W12Zero_of_smooth {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0) {Ω : Set (Euclidean n)}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : MemLp G 2 (volume.restrict Ω))
    (hs : ∀ ψ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω ψ →
      (∫ x in Ω, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ ψ x))) = 0)
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pZeroGradient 2 Ω φ H) :
    (∫ x in Ω, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (H x))) = 0 := by
  exact stationary_on_W12Zero_of_smooth
    (normalized_integrand_fderiv_memLp hF hzero hder_zero
      (hG.continuousLinearMap_comp (gradientMatrixCLM n N))) hs hφ

end FatSingularSets
