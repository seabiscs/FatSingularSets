module

public import FatSingularSets.EnergyGap
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-!
# Local minimality of Dirichlet minimizers

A relatively compact zero-trace variation can be extended by zero to the
Dirichlet domain. Its energy difference is unchanged by this extension.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace FatSingularSets

private theorem lpPairing_toLp_eq_integral
    {X E D R : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
    [ENNReal.HolderConjugate (2 : ℝ≥0∞) 2] [Fact (1 ≤ (2 : ℝ≥0∞))]
    (B : E →L[ℝ] D →L[ℝ] R) {f : X → E} {g : X → D}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    B.lpPairing μ 2 2 (hf.toLp f) (hg.toLp g) = ∫ x, B (f x) (g x) ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Simultaneous global `L²` approximation of a function and its proposed gradient
by smooth compactly supported functions and their classical gradients forces
the proposed gradient to be its weak gradient. -/
theorem hasWeakFDerivOn_univ_of_global_approximation {n N : ℕ}
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : MemLp u 2 volume) (hG : MemLp G 2 volume)
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ w : Euclidean n → Euclidean N, SmoothCompactlySupportedIn univ w ∧
        eLpNorm (w - u) 2 volume < ε ∧ eLpNorm (fderiv ℝ w - G) 2 volume < ε) :
    HasWeakFDerivOn univ u G := by
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine ⟨(hu.locallyIntegrable htwo).locallyIntegrableOn _,
    (hG.locallyIntegrable htwo).locallyIntegrableOn _, ?_⟩
  intro ψ hψ v
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
      (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨htwo⟩
  let V := Euclidean n →L[ℝ] Euclidean N
  let Dψ (x : Euclidean n) := fderiv ℝ ψ x v
  let B₂ : ℝ →L[ℝ] Euclidean N →L[ℝ] Euclidean N := ContinuousLinearMap.lsmul ℝ ℝ
  let ev : V →L[ℝ] Euclidean N := ContinuousLinearMap.apply ℝ (Euclidean N) v
  let B₁ : ℝ →L[ℝ] V →L[ℝ] Euclidean N :=
    ContinuousLinearMap.toSpanSingleton ℝ ev
  have hψLp : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hDψCont : Continuous Dψ :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hψ.1.continuous_fderiv (by simp))
  have hDψLp : MemLp Dψ 2 volume :=
    hDψCont.memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ v)
  let A₁ : Lp V 2 (volume : Measure (Euclidean n)) →L[ℝ] Euclidean N :=
    B₁.lpPairing volume 2 2 (hψLp.toLp ψ)
  let A₂ : Lp (Euclidean N) 2 (volume : Measure (Euclidean n)) →L[ℝ] Euclidean N :=
    B₂.lpPairing volume 2 2 (hDψLp.toLp Dψ)
  have hA₁ {K : Euclidean n → V} (hK : MemLp K 2 volume) :
      A₁ (hK.toLp K) = ∫ x, ψ x • K x v :=
    lpPairing_toLp_eq_integral B₁ hψLp hK
  have hA₂ {w : Euclidean n → Euclidean N} (hw : MemLp w 2 volume) :
      A₂ (hw.toLp w) = ∫ x, Dψ x • w x :=
    lpPairing_toLp_eq_integral B₂ hDψLp hw
  let S : Set (Lp (Euclidean N) 2 (volume : Measure (Euclidean n)) ×
      Lp V 2 (volume : Measure (Euclidean n))) := {p | A₁ p.2 = -A₂ p.1}
  have hclosed : IsClosed S :=
    isClosed_eq (A₁.continuous.comp continuous_snd) (A₂.continuous.comp continuous_fst).neg
  have hcl : (hu.toLp u, hG.toLp G) ∈ closure S := by
    apply EMetric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨w, hw, hwu, hwG⟩ := happrox ε hε
    have hwLp : MemLp w 2 volume := hw.1.continuous.memLp_of_hasCompactSupport hw.2.1
    have hw'Lp : MemLp (fderiv ℝ w) 2 volume :=
      (hw.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        (hw.2.1.fderiv (𝕜 := ℝ))
    have hwC1 : ContDiff ℝ 1 w := hw.1.of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hwWeak := HasWeakFDerivOn.of_contDiffOn isOpen_univ hwC1.contDiffOn
    have hmem : (hwLp.toLp w, hw'Lp.toLp (fderiv ℝ w)) ∈ S := by
      change A₁ (hw'Lp.toLp (fderiv ℝ w)) = -A₂ (hwLp.toLp w)
      rw [hA₁ hw'Lp, hA₂ hwLp]
      exact hwWeak.2.2 ψ hψ v
    refine ⟨_, hmem, ?_⟩
    rw [edist_comm, Prod.edist_eq, Lp.edist_toLp_toLp _ _ hwLp hu,
      Lp.edist_toLp_toLp _ _ hw'Lp hG]
    exact max_lt hwu hwG
  rw [hclosed.closure_eq] at hcl
  change A₁ (hG.toLp G) = -A₂ (hu.toLp u) at hcl
  rw [hA₁ hG, hA₂ hu] at hcl
  exact hcl

private theorem indicator_eq_of_tsupport_subset {E F : Type*} [TopologicalSpace E] [Zero F]
    {U : Set E} {f : E → F} (h : tsupport f ⊆ U) : U.indicator f = f := by
  classical
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (fun hxf => hx (h hxf))).symm

private theorem eLpNorm_sub_indicator_eq_of_tsupport_subset {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {U : Set (Euclidean n)} (hU : MeasurableSet U)
    {w f : Euclidean n → F} (hw : tsupport w ⊆ U) {p : ℝ≥0∞} :
    eLpNorm (w - U.indicator f) p volume = eLpNorm (w - f) p (volume.restrict U) := by
  classical
  have heq : w - U.indicator f = U.indicator (w - f) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · have hzero : w x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hw h))
      simp [hx, hzero]
  rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]

private theorem zeroExtension_approximation {n N : ℕ} {U : Set (Euclidean n)}
    (hU : MeasurableSet U) {φ : Euclidean n → Euclidean N}
    {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pZeroGradient 2 U φ H) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ψ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn U ψ ∧
        eLpNorm (ψ - U.indicator φ) 2 volume < ε ∧
        eLpNorm (fderiv ℝ ψ - U.indicator H) 2 volume < ε := by
  obtain ⟨ψ, hψ, hψφ, hψH⟩ := hφ.2 ε hε
  have hdψ : tsupport (fderiv ℝ ψ) ⊆ U :=
    (tsupport_fderiv_subset ℝ (f := ψ)).trans hψ.2.2
  have he₁ := eLpNorm_sub_indicator_eq_of_tsupport_subset hU (w := ψ) (f := φ) (p := 2)
    hψ.2.2
  have he₂ := eLpNorm_sub_indicator_eq_of_tsupport_subset hU
    (w := fderiv ℝ ψ) (f := H) (p := 2) hdψ
  exact ⟨ψ, hψ, he₁.trans_lt hψφ, he₂.trans_lt hψH⟩

private theorem zeroExtension_hasW1pGradient_univ {n N : ℕ} {U : Set (Euclidean n)}
    (hU : MeasurableSet U)
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pZeroGradient 2 U φ H) :
    HasW1pGradient 2 univ (U.indicator φ) (U.indicator H) := by
  have hφLp : MemLp (U.indicator φ) 2 volume :=
    (memLp_indicator_iff_restrict (p := 2) (μ := volume) (f := φ) hU.nullMeasurableSet).mpr hφ.1.1
  have hHLp : MemLp (U.indicator H) 2 volume :=
    (memLp_indicator_iff_restrict (p := 2) (μ := volume) (f := H) hU.nullMeasurableSet).mpr hφ.1.2.1
  have happ (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ ψ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn univ ψ ∧
        eLpNorm (ψ - U.indicator φ) 2 volume < ε ∧
        eLpNorm (fderiv ℝ ψ - U.indicator H) 2 volume < ε := by
    obtain ⟨ψ, hψ, hψφ, hψH⟩ :=
      zeroExtension_approximation hU (φ := φ) (H := H) hφ hε
    exact ⟨ψ, ⟨hψ.1, hψ.2.1, subset_univ _⟩, hψφ, hψH⟩
  have hweak := hasWeakFDerivOn_univ_of_global_approximation (n := n) (N := N)
    (u := U.indicator φ) (G := U.indicator H) hφLp hHLp happ
  exact ⟨hφLp.restrict univ, hHLp.restrict univ, hweak⟩

private theorem w1pGradient_mono {n N : ℕ} {p : ℝ≥0∞} {U Ω : Set (Euclidean n)}
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pGradient p Ω φ H) (hUΩ : U ⊆ Ω) : HasW1pGradient p U φ H := by
  have hm := Measure.restrict_mono hUΩ
    (le_rfl : (volume : Measure (Euclidean n)) ≤ volume)
  exact ⟨hφ.1.mono_measure hm, hφ.2.1.mono_measure hm, hφ.2.2.mono hUΩ⟩

/-- Extending a zero-trace Sobolev variation and its gradient by zero gives
a zero-trace variation on the larger domain. -/
theorem HasW1pZeroGradient.zeroExtension {n N : ℕ} {U Ω : Set (Euclidean n)}
    (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pZeroGradient 2 U φ H) :
    HasW1pZeroGradient 2 Ω (U.indicator φ) (U.indicator H) := by
  have hgrad := w1pGradient_mono (zeroExtension_hasW1pGradient_univ hU hφ) (subset_univ Ω)
  refine ⟨hgrad, ?_⟩
  intro ε hε
  obtain ⟨ψ, hψ, hψφ, hψH⟩ := zeroExtension_approximation hU hφ hε
  have hm : volume.restrict Ω ≤ volume := Measure.restrict_le_self
  refine ⟨ψ, ⟨hψ.1, hψ.2.1, hψ.2.2.trans hUΩ⟩, ?_, ?_⟩
  · exact (eLpNorm_mono_measure (ψ - U.indicator φ) hm).trans_lt hψφ
  · exact (eLpNorm_mono_measure (fderiv ℝ ψ - U.indicator H) hm).trans_lt hψH

private theorem energy_integrableOn {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0)
    {Ω : Set (Euclidean n)} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : MemLp G 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => F (gradientMatrix (G x))) Ω := by
  let Z (x : Euclidean n) := gradientMatrix (G x)
  have hZ : MemLp Z 2 (volume.restrict Ω) :=
    hG.continuousLinearMap_comp (gradientMatrixCLM n N)
  exact integrable_integrand_of_memLp hF hzero hder_zero (Z := Z) hZ

private theorem energy_subdomain_add_sdiff {n N : ℕ} (F : GradientMatrix N n → ℝ)
    {Ω U : Set (Euclidean n)} (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hInt : IntegrableOn (fun x => F (gradientMatrix (G x))) Ω) :
    energy F U G + energy F (Ω \ U) G = energy F Ω G := by
  simpa only [inter_eq_right.mpr hUΩ, energy] using
    integral_inter_add_sdiff (s := Ω) (t := U) hU hInt

/-- A zero-extended variation has the same energy difference on the larger
domain as its original energy difference on the subdomain. -/
theorem energy_difference_zeroExtension {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0)
    {Ω U : Set (Euclidean n)} (hΩ : MeasurableSet Ω) (hU : MeasurableSet U) (hUΩ : U ⊆ Ω)
    {G H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : MemLp G 2 (volume.restrict Ω)) (hH : MemLp H 2 (volume.restrict U)) :
    energy F Ω (G + U.indicator H) - energy F Ω G = energy F U (G + H) - energy F U G := by
  have hextVol : MemLp (U.indicator H) 2 volume :=
    (memLp_indicator_iff_restrict (p := 2) (μ := volume) (f := H) hU.nullMeasurableSet).mpr hH
  have hext : MemLp (U.indicator H) 2 (volume.restrict Ω) := hextVol.restrict Ω
  have hnew : MemLp (G + U.indicator H) 2 (volume.restrict Ω) :=
    MemLp.add (f := G) (g := U.indicator H) hG hext
  have hsplitG := energy_subdomain_add_sdiff F hU hUΩ (G := G)
    (energy_integrableOn hF hzero hder_zero hG)
  have hsplitNew := energy_subdomain_add_sdiff F hU hUΩ (G := G + U.indicator H)
    (energy_integrableOn hF hzero hder_zero hnew)
  have hsame_out : energy F (Ω \ U) (G + U.indicator H) = energy F (Ω \ U) G := by
    unfold energy
    apply setIntegral_congr_fun (hΩ.diff hU)
    intro x hx
    simp only [Pi.add_apply, indicator_of_notMem hx.2, add_zero]
  have hsame_in : energy F U (G + U.indicator H) = energy F U (G + H) := by
    unfold energy
    apply setIntegral_congr_fun hU
    intro x hx
    simp only [Pi.add_apply, indicator_of_mem hx]
  rw [← hsplitG, ← hsplitNew, hsame_out, hsame_in]
  ring

/-- A minimizer in the full Dirichlet class of the normalized, uniformly convex
integrand is also a local minimizer on every relatively compact open subset. -/
theorem IsUniqueDirichletMinimizer.isLocalMinimizer {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hzero : F 0 = 0) (hder_zero : fderiv ℝ F 0 = 0)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (h : IsUniqueDirichletMinimizer F Ω u G) : IsLocalMinimizer F Ω u G := by
  refine ⟨⟨h.1.2.2, ?_⟩, ?_⟩
  · intro K _ hK
    have hm := Measure.restrict_mono hK (le_rfl : (volume : Measure (Euclidean n)) ≤ volume)
    exact ⟨h.1.1.mono_measure hm, h.1.2.1.mono_measure hm⟩
  · intro U hU _ hcl φ H hφ
    have hUΩ : U ⊆ Ω := subset_closure.trans hcl
    have hφext := hφ.zeroExtension hU.measurableSet hUΩ
    have hmin := (h.2 (U.indicator φ) (U.indicator H) hφext).1
    have hgap := energy_difference_zeroExtension hF hzero hder_zero hΩ.measurableSet
      hU.measurableSet hUΩ h.1.2.1 hφ.1.2.1
    linarith only [hmin, hgap]

end FatSingularSets
