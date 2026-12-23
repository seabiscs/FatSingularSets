module

public import FatSingularSets.Variational
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Identification of the singular set from the classical gradient's
blow-up on the smooth complement. -/

open Metric Set Filter MeasureTheory
open scoped Topology

namespace FatSingularSets

/-- A closed singularity candidate of measure zero has dense complement
relative to every open domain. -/
theorem subset_closure_sdiff_of_volume_zero {n : ℕ} {Ω S : Set (Euclidean n)}
    (hΩ : IsOpen Ω) (hS : volume S = 0) : Ω ⊆ closure (Ω \ S) := by
  intro x hx
  by_contra hn
  let V := Ω ∩ (closure (Ω \ S))ᶜ
  have hV : IsOpen V := hΩ.inter isClosed_closure.isOpen_compl
  have hV₀ : V.Nonempty := ⟨x, hx, hn⟩
  have hVS : V ⊆ S := by
    intro y hy
    by_contra hyS
    exact hy.2 (subset_closure ⟨hy.1, hyS⟩)
  exact (hV.measure_pos volume hV₀).ne' (measure_mono_null hVS hS)

/-- Neither an arbitrary representative of a weak gradient nor a different
continuous representative can remove the pointwise blow-up on the smooth
complement. -/
theorem singularSet_eq_of_fderiv_blowup {n N : ℕ} {Ω S : Set (Euclidean n)}
    (hΩ : IsOpen Ω) (hS : volume S = 0) (hSΩ : S ⊆ Ω) (hU : IsOpen (Ω \ S))
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : HasWeakFDerivOn Ω u G) (hu : ContDiffOn ℝ 1 u (Ω \ S))
    (hblow : ∀ x ∈ S, Tendsto (fun y => ‖fderiv ℝ u y‖) (𝓝[Ω \ S] x) atTop) :
    singularSet Ω G = S := by
  apply le_antisymm (singularSet_subset_of_contDiffOn hU hG hu)
  intro x hx
  refine ⟨hSΩ hx, ?_⟩
  rintro ⟨V, hV, hxV, _, H, hH, hHG⟩
  let W := V ∩ (Ω \ S)
  have hW : IsOpen W := hV.inter hU
  have hfd : ContinuousOn (fderiv ℝ u) (Ω \ S) :=
    (hu.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
      (fun y hy => (fderivWithin_of_isOpen hU hy).symm)
  have hWfd : H =ᵐ[volume.restrict W] fderiv ℝ u := by
    exact (hHG.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
      ((hG.ae_eq_fderiv_on hU sdiff_subset hu).filter_mono
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)))
  have heq : EqOn H (fderiv ℝ u) W :=
    Measure.eqOn_open_of_ae_eq hWfd hW (hH.mono inter_subset_left) (hfd.mono inter_subset_right)
  have hcont : ContinuousAt H x := hH.continuousAt (hV.mem_nhds hxV)
  have hxcl : x ∈ closure (Ω \ S) := subset_closure_sdiff_of_volume_zero hΩ hS (hSΩ hx)
  let _ : (𝓝[Ω \ S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hHbound : ∀ᶠ y in 𝓝[Ω \ S] x, ‖H y‖ < ‖H x‖ + 1 :=
    (hcont.norm.tendsto.eventually_lt_const (by linarith)).filter_mono nhdsWithin_le_nhds
  have hVmem : ∀ᶠ y in 𝓝[Ω \ S] x, y ∈ V :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)
  have hWmem : ∀ᶠ y in 𝓝[Ω \ S] x, y ∈ W := hVmem.and self_mem_nhdsWithin
  obtain ⟨y, hy₁, hy₂, hy₃⟩ :=
    (hHbound.and (hWmem.and (tendsto_atTop.1 (hblow x hx) (‖H x‖ + 1)))).exists
  rw [← heq hy₂] at hy₃
  exact hy₁.not_ge hy₃

/-- A positive inverse-distance power on the smooth complement forces
norm blow-up in the relative neighborhood filter of each singular point. -/
theorem tendsto_norm_of_inv_infDist_bound {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {Ω S : Set (Euclidean n)} (hS : IsClosed S) (hS₀ : S.Nonempty)
    {α c d₀ : ℝ} (hα : 0 < α) (hc : 0 < c) (hd₀ : 0 < d₀)
    {g : Euclidean n → Y}
    (hbound : ∀ x ∈ Ω, 0 < infDist x S → infDist x S ≤ d₀ →
      1 / (c * infDist x S ^ α) ≤ ‖g x‖) {x : Euclidean n} (hx : x ∈ S) :
    Tendsto (fun z => ‖g z‖) (𝓝[Ω \ S] x) atTop := by
  let d := fun z => infDist z S
  have hd : Tendsto d (𝓝[Ω \ S] x) (𝓝 0) := by
    have h : Tendsto d (𝓝[Ω \ S] x) (𝓝 (d x)) :=
      (continuous_infDist_pt (s := S)).continuousAt.continuousWithinAt
    have hz : d x = 0 := infDist_zero_of_mem hx
    rwa [hz] at h
  have hmem : ∀ᶠ z in 𝓝[Ω \ S] x, z ∈ Ω \ S := self_mem_nhdsWithin
  have he : ∀ᶠ z in 𝓝[Ω \ S] x, d z ∈ Ioi 0 :=
    hmem.mono fun _ hz => (hS.notMem_iff_infDist_pos hS₀).1 hz.2
  have hd' := tendsto_nhdsWithin_iff.mpr ⟨hd, he⟩
  have ht := ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hα)).comp hd').const_mul_atTop
    (inv_pos.mpr hc)
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 ht b, hd.eventually_le_const hd₀, self_mem_nhdsWithin] with z h1 h2 h3
  have hpos : 0 < d z := (hS.notMem_iff_infDist_pos hS₀).1 h3.2
  have h := hbound z h3.1 hpos h2
  change b ≤ c⁻¹ * d z ^ (-α) at h1
  rw [Real.rpow_neg hpos.le, ← mul_inv, ← one_div] at h1
  exact h1.trans h

end FatSingularSets
