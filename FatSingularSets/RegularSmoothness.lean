module

public import FatSingularSets.AutonomousBootstrap
public import FatSingularSets.RegularHolder
public import FatSingularSets.SchauderFlux
public import FatSingularSets.UniformRatio

@[expose] public section

/-! # Smoothness on the regular set of any local minimizer

The representative is a single function on the ambient space. It agrees
with the Sobolev map almost everywhere on the whole domain. On the regular
set it is smooth and has the prescribed weak gradient almost everywhere.
-/

open Filter MeasureTheory Metric Function Set
open scoped ENNReal NNReal ContDiff Topology

namespace FatSingularSets

theorem interior_schauder {n N : ℕ} (hn : 2 ≤ n) : InteriorBootstrap.Schauder n N := by
  intro Ω hΩ A f w G hw hs ν hν hell x hx hA hf
  exact exists_holder_of_stationaryFlux hn hΩ hw hs hν hell hx hA hf

private theorem continuousOn_of_holder {X Y : Type} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {U : Set X} {g : X → Y} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist (g x) (g y) ≤ C * dist x y ^ β) : ContinuousOn g U := by
  have hh : HolderOnWith (NNReal.mk C hC) (Real.toNNReal β) g U := by
    intro x hx y hy
    have hb := ENNReal.ofReal_le_ofReal (h x hx y hy)
    rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le,
      ← edist_dist, ← edist_dist, ENNReal.ofReal_eq_coe_nnreal hC] at hb
    simpa only [Real.coe_toNNReal _ hβ.le] using hb
  exact hh.continuousOn (Real.toNNReal_pos.mpr hβ)

/-- The regular-set assertions of the introduction for n ≥ 2. -/
theorem IsLocalMinimizer.smooth_regularSet {n N : ℕ} (hn : 2 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    IsOpen (regularSet Ω G) ∧ volume (singularSet Ω G) = 0 ∧
    ∃ v : Euclidean n → Euclidean N, v =ᵐ[volume.restrict Ω] u ∧
      ContDiffOn ℝ ∞ v (regularSet Ω G) ∧
      fderiv ℝ v =ᵐ[volume.restrict (regularSet Ω G)] G := by
  let S := regularSet Ω G
  have ho : IsOpen S := isOpen_regularSet Ω G
  have hsub : S ⊆ Ω := by
    rintro x ⟨U, _, hx, hs, _⟩
    exact hs hx
  obtain ⟨v, hv, hc, he⟩ := hmin.1.exists_contDiffOn_one_regularSet
  refine ⟨ho, hmin.volume_singularSet_eq_zero hn hF hΩ, v, hv, ?_, he⟩
  have hd : ContinuousOn (fderiv ℝ v) S :=
    (hc.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn
  have hbase (x) (hx : x ∈ S) : LocalHolder (fderiv ℝ v) x := by
    obtain ⟨U, H, hU, hxu, _, heq, β, C, hβ, hC, hmod⟩ :=
      hmin.exists_holder_gradient_of_mem_regularSet hn hF hΩ hx
    have hh := continuousOn_of_holder hC hβ hmod
    have hHU : fderiv ℝ v =ᵐ[volume.restrict (S ∩ U)] H :=
      EventuallyEq.trans (g := G) (ae_restrict_of_ae_restrict_of_subset inter_subset_left he)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right heq.symm)
    have h := Measure.eqOn_open_of_ae_eq hHU (ho.inter hU)
      (hd.mono inter_subset_left) (hh.mono inter_subset_right)
    refine ⟨hd.continuousAt (ho.mem_nhds hx), S ∩ U, (ho.inter hU).mem_nhds ⟨hx,hxu⟩,
      β, C, hβ, hC, ?_⟩
    intro y hy z hz
    rw [h hy, h hz]
    exact hmod y hy.2 z hz.2
  have hs : StationaryFlux Ω (fun x => fderiv ℝ F (gradientMatrix (G x))) :=
    fun _ hφ => hmin.stationary hF hΩ hφ
  have ht : StationaryFlux S (fun x => fderiv ℝ F (gradientMatrix (fderiv ℝ v x))) := by
    refine (hs.mono hsub).congr ho ?_
    filter_upwards [he] with x hx
    rw [hx]
  refine InteriorBootstrap.autonomous (interior_schauder hn) hF ho hc hbase ht ?_
  intro x hx
  obtain ⟨R, hR, _, H, _, hH⟩ := hmin.exists_ball_hasW22Gradient hF hΩ (hsub hx)
  exact InteriorBootstrap.local_second ho hc he hx hR hH

/-- If the supplied map is already continuous on the regular set it is
itself smooth there. -/
theorem IsLocalMinimizer.contDiffOn_regularSet {n N : ℕ} (hn : 2 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) (hc : ContinuousOn u (regularSet Ω G)) :
    ContDiffOn ℝ ∞ u (regularSet Ω G) := by
  obtain ⟨ho, _, v, hv, hsm, _⟩ := hmin.smooth_regularSet hn hF hΩ
  have hsub : regularSet Ω G ⊆ Ω := by
    rintro x ⟨U, _, hx, hs, _⟩
    exact hs hx
  exact hsm.congr (Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hsub hv.symm) ho hc hsm.continuousOn)

end FatSingularSets
