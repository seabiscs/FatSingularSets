module

public import FatSingularSets.AllDimensionsConstruction

@[expose] public section

/-!
# Sharpness and limiting parameters of the singular examples

The Sobolev threshold yields examples at all the positive blow-up exponents
admissible for a prescribed integrability exponent above two.
-/

open Filter Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

/-- At the exponent two, the exact Sobolev threshold is the range of
blow-up rates in the main theorem. -/
theorem sobolev_threshold_two_iff {s α : ℝ} (hα : 0 ≤ α) :
    (2 : ℝ) < (3 - s) / (1 + α) ↔ s + 2 * α < 1 := by
  rw [lt_div_iff₀ (by positivity : 0 < 1 + α)]
  constructor <;> intro h <;> linarith only [h]

/-- A positive blow-up exponent forces a Sobolev exponent satisfying the
exact threshold to be strictly below the codimension. -/
theorem lt_codimension_of_lt_sobolev_threshold {s α q : ℝ} (hα : 0 ≤ α) (hq : 0 ≤ q)
    (h : q < (3 - s) / (1 + α)) : q < 3 - s := by
  have hlarge : q ≤ q * (1 + α) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (a := (1 : ℝ)) hα) hq
  exact hlarge.trans_lt ((lt_div_iff₀ (by positivity : 0 < 1 + α)).mp h)

/-- For every `2 < q < 3 − s` and every positive exponent
`α < (3 − s − q) / q`, the examples belong to `W^{2,q}` and have singular
set of dimension `n − 3 + s` with the two-sided gradient bound. -/
theorem exists_fat_singular_minimizer_memW2q {s α q : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hq : 2 < q) (hq' : q < 3 - s)
    (hα : 0 < α) (hαq : α < (3 - s - q) / q) :
    ∃ (N : ℕ) (ν L c d₀ : ℝ), 0 < N ∧ 0 < ν ∧ ν ≤ L ∧ 1 ≤ c ∧ 0 < d₀ ∧ d₀ < 1 ∧
      1 / (1 - s) ≤ N ∧ 1 / (1 - s) ≤ L / ν ∧
      ∀ (n : ℕ) (hn : 3 ≤ n),
        ∃ (F : GradientMatrix N n → ℝ) (C : Set (Euclidean 3)) (u : Euclidean n → Euclidean N)
          (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
          let Ω := ball (0 : Euclidean n) 2
          IsUniformlyConvexIntegrand ν L F ∧ IsUniqueDirichletMinimizer F Ω u G ∧
          C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
          C ⊆ ball (0 : Euclidean 3) 1 ∧
          singularSet Ω G = Ω ∩ firstThree hn ⁻¹' C ∧
          dimH (singularSet Ω G) = ENNReal.ofReal ((n : ℝ) - 3 + s) ∧
          MemW2p (ENNReal.ofReal q) Ω u ∧
          (∀ x ∈ Ω, let r := infDist (firstThree hn x) C
            0 < r → r ≤ d₀ → 1 / (c * r ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
              ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c / r ^ α) := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hprod := (lt_div_iff₀ hq₀).mp hαq
  have hub : q < (3 - s) / (1 + α) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1 + α)).mpr
    linarith only [hprod]
  have hhalf : (3 - s - q) / q ≤ (3 - s - q) / 2 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hq'.le) (by norm_num) hq.le
  have hα' : α < (1 - s) / 2 := hαq.trans_le (hhalf.trans (by linarith only [hq]))
  obtain ⟨N, ν, L, c, d₀, hN, hν, hνL, hc, hd₀, hd₁, hNbound, hratio, hex⟩ :=
    exists_quantitative_fat_singular_minimizer s α hs hs₁ hα hα'
  refine ⟨N, ν, L, c, d₀, hN, hν, hνL, hc, hd₀, hd₁, hNbound, hratio, fun n hn => ?_⟩
  obtain ⟨F, C, u, G, _, hF, _, _, hC, hcomp, hp, ht, hCb, _, _, hmin, hS,
    _, _, hdim, _, _, hpow, hmem, _⟩ := hex n hn
  refine ⟨F, C, u, G, hF, hmin, hC, hcomp, hp, ht, hCb, hS, ?_, ?_, hpow⟩
  · rw [hS]
    exact hdim
  · exact hmem q (by linarith only [hq]) hub

/-- The admissibility bound makes the blow-up exponent approach zero
whenever the Cantor dimension approaches one from below. -/
theorem tendsto_blowup_exponent_zero {ι : Type*} {l : Filter ι} {s α : ι → ℝ}
    (hs : Tendsto s l (𝓝[<] 1)) (hα : ∀ᶠ i in l, 0 ≤ α i ∧ α i ≤ (1 - s i) / 2) :
    Tendsto α l (𝓝 0) := by
  have hs₀ : Tendsto s l (𝓝 1) := hs.mono_right nhdsWithin_le_nhds
  have hlim : Tendsto (fun i => (1 - s i) / 2) l (𝓝 0) := by
    simpa only [sub_self, zero_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hs₀).div_const (2 : ℝ)
  exact squeeze_zero' (hα.mono fun _ h => h.1) (hα.mono fun _ h => h.2) hlim

/-- With the quantitative lower bounds from the construction, approaching
Cantor dimension one forces both the target dimension and the ellipticity
ratio to diverge. -/
theorem tendsto_target_and_ellipticity_ratio_atTop {ι : Type*} {l : Filter ι}
    {s ν L : ι → ℝ} {N : ι → ℕ} (hs : Tendsto s l (𝓝[<] 1))
    (hN : ∀ᶠ i in l, 1 / (1 - s i) ≤ (N i : ℝ))
    (hL : ∀ᶠ i in l, 1 / (1 - s i) ≤ L i / ν i) :
    Tendsto N l atTop ∧ Tendsto (fun i => L i / ν i) l atTop := by
  obtain ⟨hs₀, hs₁⟩ := tendsto_nhdsWithin_iff.mp hs
  have hs' : Tendsto (fun i => 1 - s i) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hs₁.mono fun _ hi => sub_pos.mpr hi⟩
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hs₀
  have htop : Tendsto (fun i => 1 / (1 - s i)) l atTop := by
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp hs'
  exact ⟨(tendsto_natCast_atTop_iff (R := ℝ)).mp (tendsto_atTop_mono' l hN htop),
    tendsto_atTop_mono' l hL htop⟩

end FatSingularSets
