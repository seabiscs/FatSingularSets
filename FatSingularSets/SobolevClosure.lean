module

public import FatSingularSets.WeakDerivative
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Closure of weak differentiation

The weak derivative is closed under simultaneous strong `Lᵖ` approximation
of a map and its gradient. This is the closure property used for the series
of Sobolev corrections in Proposition 6.3.
-/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace FatSingularSets

private theorem lpPairing_toLp_eq_integral_at_exponents
    {X E D R : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (B : E →L[ℝ] D →L[ℝ] R) {f : X → E} {g : X → D}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    B.lpPairing μ p q (hf.toLp f) (hg.toLp g) = ∫ x, B (f x) (g x) ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem integral_test_on_domain
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    {ψ : E → ℝ} (hψ : tsupport ψ ⊆ Ω) (g : E → F) :
    (∫ x in Ω, ψ x • g x) = ∫ x, ψ x • g x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ h)), zero_smul]

section WeakDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [IsLocallyFiniteMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Simultaneous strong `Lᵖ` approximation by maps and their weak gradients
implies the weak gradient identity for the limit. The boundedness of the
compactly supported tests and their derivatives includes the endpoint `p = 1`. -/
theorem hasWeakFDerivOn_of_eLpNorm_approximation {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} {u : E → F} {G : E → E →L[ℝ] F}
    (hu : MemLp u p (volume.restrict Ω)) (hG : MemLp G p (volume.restrict Ω))
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (w : E → F) (K : E → E →L[ℝ] F), HasW1pGradient p Ω w K ∧
        eLpNorm (w - u) p (volume.restrict Ω) < ε ∧
        eLpNorm (K - G) p (volume.restrict Ω) < ε) :
    HasWeakFDerivOn Ω u G := by
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hG.locallyIntegrable hp), ?_⟩
  intro ψ hψ v
  let μ := volume.restrict Ω
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨by dsimp [q, ENNReal.conjExponent]; exact le_self_add⟩
  have : ENNReal.HolderConjugate q p := (ENNReal.HolderConjugate.conjExponent hp).symm
  let V := E →L[ℝ] F
  let Dψ (x : E) := fderiv ℝ ψ x v
  let B₂ : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let ev : V →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  let B₁ : ℝ →L[ℝ] V →L[ℝ] F :=
    ((ContinuousLinearMap.compL ℝ V F F).flip ev).comp B₂
  have hψLp : MemLp ψ q μ := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hDψCont : Continuous Dψ :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hψ.1.continuous_fderiv (by simp))
  have hDψLp : MemLp Dψ q μ :=
    hDψCont.memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ v)
  let A₁ : Lp V p μ →L[ℝ] F := B₁.lpPairing μ q p (hψLp.toLp ψ)
  let A₂ : Lp F p μ →L[ℝ] F := B₂.lpPairing μ q p (hDψLp.toLp Dψ)
  have hA₁ {K : E → V} (hK : MemLp K p μ) :
      A₁ (hK.toLp K) = ∫ x, ψ x • K x v :=
    (lpPairing_toLp_eq_integral_at_exponents B₁ hψLp hK).trans
      (integral_test_on_domain hψ.2.2 (fun x => K x v))
  have hA₂ {w : E → F} (hw : MemLp w p μ) :
      A₂ (hw.toLp w) = ∫ x, Dψ x • w x :=
    (lpPairing_toLp_eq_integral_at_exponents B₂ hDψLp hw).trans
      (integral_test_on_domain ((tsupport_fderiv_apply_subset ℝ v).trans hψ.2.2) w)
  let S : Set (Lp F p μ × Lp V p μ) := {y | A₁ y.2 = -A₂ y.1}
  have hclosed : IsClosed S :=
    isClosed_eq (A₁.continuous.comp continuous_snd) (A₂.continuous.comp continuous_fst).neg
  have hcl : (hu.toLp u, hG.toLp G) ∈ closure S := by
    apply EMetric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨w, K, ⟨hwLp, hKLp, hw⟩, hwu, hKG⟩ := happrox ε hε
    have hmem : (hwLp.toLp w, hKLp.toLp K) ∈ S := by
      change A₁ (hKLp.toLp K) = -A₂ (hwLp.toLp w)
      rw [hA₁ hKLp, hA₂ hwLp]
      exact hw.2.2 ψ hψ v
    refine ⟨_, hmem, ?_⟩
    rw [edist_comm, Prod.edist_eq, Lp.edist_toLp_toLp _ _ hwLp hu,
      Lp.edist_toLp_toLp _ _ hKLp hG]
    exact max_lt hwu hKG
  rw [hclosed.closure_eq] at hcl
  change A₁ (hG.toLp G) = -A₂ (hu.toLp u) at hcl
  rw [hA₁ hG, hA₂ hu] at hcl
  exact hcl

omit [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure (volume : Measure E)] [CompleteSpace F] in
/-- Weak differentiation respects addition of Sobolev maps. -/
theorem HasW1pGradient.add {p : ℝ≥0∞} {Ω : Set E} {u w : E → F}
    {G K : E → E →L[ℝ] F} (hu : HasW1pGradient p Ω u G)
    (hw : HasW1pGradient p Ω w K) : HasW1pGradient p Ω (u + w) (G + K) := by
  obtain ⟨huLp, hGLp, hul, hGl, huW⟩ := hu
  obtain ⟨hwLp, hKLp, hwl, hKl, hwW⟩ := hw
  have hweak : HasWeakFDerivOn Ω (u + w) (G + K) := by
    refine ⟨?_, ?_, ?_⟩
    · exact LocallyIntegrableOn.add (μ := volume) (s := Ω) (f := u) (g := w) hul hwl
    · exact LocallyIntegrableOn.add (μ := volume) (s := Ω) (f := G) (g := K) hGl hKl
    intro ψ hψ v
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
    have hDψ : Continuous (fun x => fderiv ℝ ψ x v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (hψ.1.continuous_fderiv (by simp))
    have hDψc := hψ.2.1.fderiv_apply ℝ v
    have hDψΩ := (tsupport_fderiv_apply_subset ℝ v).trans hψ.2.2
    have hG : Integrable (fun x => ψ x • G x v) :=
      integrable_test_smul (Ω := Ω) (f := fun x => G x v)
        (ev.locallyIntegrableOn_comp hGl) hψ.1.continuous hψ.2.1 hψ.2.2
    have hK : Integrable (fun x => ψ x • K x v) :=
      integrable_test_smul (Ω := Ω) (f := fun x => K x v)
        (ev.locallyIntegrableOn_comp hKl) hψ.1.continuous hψ.2.1 hψ.2.2
    have huD : Integrable (fun x => fderiv ℝ ψ x v • u x) :=
      integrable_test_smul hul hDψ hDψc hDψΩ
    have hwD : Integrable (fun x => fderiv ℝ ψ x v • w x) :=
      integrable_test_smul hwl hDψ hDψc hDψΩ
    simp only [Pi.add_apply, add_apply, smul_add]
    rw [integral_add hG hK, integral_add huD hwD, huW ψ hψ v, hwW ψ hψ v, neg_add]
  refine ⟨?_, ?_, hweak⟩
  · exact MemLp.add (μ := volume.restrict Ω) (p := p) (f := u) (g := w) huLp hwLp
  · exact MemLp.add (μ := volume.restrict Ω) (p := p) (f := G) (g := K) hGLp hKLp

omit [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure (volume : Measure E)] [CompleteSpace F] in
/-- Weak differentiation commutes with finite sums of Sobolev maps. -/
theorem HasW1pGradient.finsetSum {p : ℝ≥0∞} {Ω : Set E} {ι : Type*}
    {u : ι → E → F} {G : ι → E → E →L[ℝ] F} (s : Finset ι)
    (h : ∀ j ∈ s, HasW1pGradient p Ω (u j) (G j)) :
    HasW1pGradient p Ω (∑ j ∈ s, u j) (∑ j ∈ s, G j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hweak : HasWeakFDerivOn Ω (0 : E → F) 0 := by
      refine ⟨locallyIntegrableOn_zero (s := Ω) (μ := volume) (ε'' := F),
        locallyIntegrableOn_zero (s := Ω) (μ := volume) (ε'' := E →L[ℝ] F), ?_⟩
      intro ψ hψ v
      simp only [Pi.zero_apply, zero_apply, smul_zero, integral_zero, neg_zero]
    exact ⟨MemLp.zero (p := p) (μ := volume.restrict Ω) (ε := F),
      MemLp.zero (p := p) (μ := volume.restrict Ω) (ε := E →L[ℝ] F), hweak⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A series with summable `Lᵖ` norms converges strongly to the pointwise sum,
which is defined almost everywhere by a convergent series. -/
theorem memLp_tsum_and_tendsto_of_summable
    {X D : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup D] [CompleteSpace D] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → X → D} (hf : ∀ j, MemLp (f j) p μ)
    (hs : ∑' j, eLpNorm (f j) p μ ≠ ⊤) :
    MemLp (fun x => ∑' j, f j x) p μ ∧
      Tendsto (fun n => eLpNorm ((∑ j ∈ Finset.range n, f j) -
        (fun x => ∑' j, f j x)) p μ) atTop (𝓝 0) := by
  let fLp (j : ℕ) := (hf j).toLp (f j)
  let a := ∑' j, fLp j
  have hnorm : ∑' j, ‖fLp j‖ₑ ≠ ⊤ := by
    simpa only [fLp, Lp.enorm_toLp] using hs
  have hae : ∀ᵐ x ∂μ, ∀ j, fLp j x = f j x :=
    ae_all_iff.mpr (fun j => (hf j).coeFn_toLp)
  have hpoint : (a : X → D) =ᵐ[μ] fun x => ∑' j, f j x := by
    filter_upwards [Lp.coeFn_tsum hnorm, hae] with x hx hxe
    simpa only [hxe] using hx
  have ha : MemLp (fun x => ∑' j, f j x) p μ :=
    (memLp_congr_ae hpoint).mp (Lp.memLp a)
  refine ⟨ha, ?_⟩
  have halp : ha.toLp (fun x => ∑' j, f j x) = a :=
    Lp.ext (ha.coeFn_toLp.trans hpoint.symm)
  have hpartial (n : ℕ) : MemLp (∑ j ∈ Finset.range n, f j) p μ :=
    memLp_finsetSum' _ (fun j _ => hf j)
  have hpartialLp (n : ℕ) :
      (hpartial n).toLp (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, fLp j := by
    apply Lp.ext
    filter_upwards [(hpartial n).coeFn_toLp, Lp.coeFn_fun_finsetSum (Finset.range n) fLp, hae]
      with x hx hxsum hxe
    simp only [hx, hxsum, Finset.sum_apply, hxe]
  have hlim : Tendsto (fun n => ∑ j ∈ Finset.range n, fLp j) atTop (𝓝 a) :=
    (Summable.of_enorm hnorm).tendsto_sum_tsum_nat
  have hdist : Tendsto (fun n => edist (∑ j ∈ Finset.range n, fLp j) a) atTop (𝓝 0) := by
    simpa only [edist_self] using hlim.edist (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => a) atTop (𝓝 a))
  convert hdist using 1
  funext n
  rw [← hpartialLp n, ← halp, Lp.edist_toLp_toLp]

/-- Geometric decay of the integrals of the `p`th powers implies summability
of the `Lᵖ` norms, as in the estimates for the corrections in Proposition 6.3. -/
theorem tsum_eLpNorm_ne_top_of_geometric_lintegral_bound
    {X D : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup D] {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤)
    {f : ℕ → X → D} {C r : ℝ≥0∞} (hC : C ≠ ⊤) (hr : r < 1)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (h : ∀ j, (∫⁻ x, ‖f j x‖ₑ ^ p.toReal ∂μ) ≤ C * r ^ j) :
    ∑' j, eLpNorm (f j) p μ ≠ ⊤ := by
  let a := (p.toReal)⁻¹
  have ha : 0 < a := inv_pos.mpr (ENNReal.toReal_pos hp.ne' hpt)
  have haC : C ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le hC
  have har : r ^ a < 1 := ENNReal.rpow_lt_one hr ha
  have hbound (j : ℕ) : eLpNorm (f j) p μ ≤ C ^ a * (r ^ a) ^ j := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' hpt (hf j), one_div]
    calc
      _ ≤ (C * r ^ j) ^ a := ENNReal.rpow_le_rpow (h j) ha.le
      _ = C ^ a * (r ^ a) ^ j := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_natCast_mul,
          mul_comm (j : ℝ) a, ENNReal.rpow_mul_natCast]
  apply ne_of_lt
  refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact (ENNReal.mul_ne_top haC (tsum_geometric_lt_top.mpr har).ne).lt_top

/-- Summable `Lᵖ` norms of a series of Sobolev corrections and their first
two weak derivatives give a `W^{2,p}` pointwise sum. The successive weak
derivatives are the almost everywhere sums of the corresponding series. -/
theorem hasW2p_gradient_tsum_of_summable {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E}
    {u : ℕ → E → F} {G : ℕ → E → E →L[ℝ] F}
    {H : ℕ → E → E →L[ℝ] (E →L[ℝ] F)}
    (hu : ∀ j, HasW1pGradient p Ω (u j) (G j))
    (hG : ∀ j, HasW1pGradient p Ω (G j) (H j))
    (hsu : ∑' j, eLpNorm (u j) p (volume.restrict Ω) ≠ ⊤)
    (hsG : ∑' j, eLpNorm (G j) p (volume.restrict Ω) ≠ ⊤)
    (hsH : ∑' j, eLpNorm (H j) p (volume.restrict Ω) ≠ ⊤) :
    HasW1pGradient p Ω (fun x => ∑' j, u j x) (fun x => ∑' j, G j x) ∧
    HasW1pGradient p Ω (fun x => ∑' j, G j x) (fun x => ∑' j, H j x) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨huLp, huLim⟩ := memLp_tsum_and_tendsto_of_summable (fun j => (hu j).1) hsu
  obtain ⟨hGLp, hGLim⟩ := memLp_tsum_and_tendsto_of_summable (fun j => (hG j).1) hsG
  obtain ⟨hHLp, hHLim⟩ := memLp_tsum_and_tendsto_of_summable (fun j => (hG j).2.1) hsH
  refine ⟨⟨huLp, hGLp, hasWeakFDerivOn_of_eLpNorm_approximation hp huLp hGLp ?_⟩,
    ⟨hGLp, hHLp, hasWeakFDerivOn_of_eLpNorm_approximation hp hGLp hHLp ?_⟩⟩
  · intro ε hε
    have huf := huLim.eventually (gt_mem_nhds hε)
    have hGf := hGLim.eventually (gt_mem_nhds hε)
    obtain ⟨n, hn₁, hn₂⟩ := (huf.and hGf).exists
    exact ⟨_, _, HasW1pGradient.finsetSum _ (fun j _ => hu j), hn₁, hn₂⟩
  · intro ε hε
    have hGf := hGLim.eventually (gt_mem_nhds hε)
    have hHf := hHLim.eventually (gt_mem_nhds hε)
    obtain ⟨n, hn₁, hn₂⟩ := (hGf.and hHf).exists
    exact ⟨_, _, HasW1pGradient.finsetSum _ (fun j _ => hG j), hn₁, hn₂⟩

/-- Summability criterion for the `W^{2,p}` series of Proposition 6.3. -/
theorem memW2p_tsum_of_summable {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E}
    {u : ℕ → E → F} {G : ℕ → E → E →L[ℝ] F}
    {H : ℕ → E → E →L[ℝ] (E →L[ℝ] F)}
    (hu : ∀ j, HasW1pGradient p Ω (u j) (G j))
    (hG : ∀ j, HasW1pGradient p Ω (G j) (H j))
    (hsu : ∑' j, eLpNorm (u j) p (volume.restrict Ω) ≠ ⊤)
    (hsG : ∑' j, eLpNorm (G j) p (volume.restrict Ω) ≠ ⊤)
    (hsH : ∑' j, eLpNorm (H j) p (volume.restrict Ω) ≠ ⊤) :
    MemW2p p Ω (fun x => ∑' j, u j x) :=
  ⟨_, _, hasW2p_gradient_tsum_of_summable hp hu hG hsu hsG hsH⟩

end WeakDerivative

end FatSingularSets
