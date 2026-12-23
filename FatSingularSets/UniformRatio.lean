module

public import FatSingularSets.PlanarRegularity
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Uniform gaps under bounds on the target dimension and ellipticity ratio
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace FatSingularSets

private theorem IsUniformlyConvexIntegrand.div_ellipticity {n N : ℕ} {ν L M : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (hM : 1 ≤ M) (hLM : L / ν ≤ M) :
    IsUniformlyConvexIntegrand 1 M (fun Z => ν⁻¹ * F Z) := by
  have hν := hF.1
  refine ⟨zero_lt_one, hM, hF.2.2.1.const_smul ν⁻¹, ?_⟩
  intro z ξ
  have hdiff : ContDiff ℝ 2 F := hF.2.2.1.of_le (by simp)
  have he := iteratedFDeriv_const_smul_apply' (a := ν⁻¹) (x := z) hdiff.contDiffAt
  change iteratedFDeriv ℝ 2 (fun z => ν⁻¹ * F z) z = ν⁻¹ • iteratedFDeriv ℝ 2 F z at he
  rw [he, smul_apply, smul_eq_mul, one_mul]
  obtain ⟨h₁, h₂⟩ := hF.2.2.2 z ξ
  constructor
  · have hh := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hν.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul] at hh
  · calc
      _ ≤ ν⁻¹ * (L * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hν.le)
      _ = (L / ν) * ‖ξ‖ ^ 2 := by rw [← mul_assoc, div_eq_mul_inv, mul_comm ν⁻¹ L]
      _ ≤ M * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hLM (sq_nonneg _)

private theorem IsLocalMinimizer.mul_integrand {n N : ℕ} {F : GradientMatrix N n → ℝ}
    {Ω : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) {c : ℝ} (hc : 0 ≤ c) :
    IsLocalMinimizer (fun Z => c * F Z) Ω u G := by
  refine ⟨hmin.1, ?_⟩
  intro U hU hUc hUΩ φ H hφ
  simp only [energy, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hmin.2 U hU hUc hUΩ φ H hφ) hc

/-- A bound on the target dimension and the ellipticity ratio gives a uniform
positive gap from the Hausdorff dimension threshold. -/
theorem exists_uniform_singularSet_dimension_gap_of_ratio
    (n N₀ : ℕ) (hn : 3 ≤ n) {M : ℝ} (hM : 1 ≤ M) :
    ∃ δ > (0 : ℝ), ∀ N ≤ N₀,
      ∀ {ν L : ℝ} {F : GradientMatrix N n → ℝ},
        IsUniformlyConvexIntegrand ν L F → L / ν ≤ M →
        ∀ {Ω : Set (Euclidean n)}, IsOpen Ω →
        ∀ {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
          IsLocalMinimizer F Ω u G →
          dimH (singularSet Ω G) ≤ ENNReal.ofReal ((n : ℝ) - 2 - δ) := by
  classical
  choose d hd hbound using fun N : ℕ =>
    exists_uniform_singularSet_dimension_gap n N hn (ν := 1) (L := M) zero_lt_one hM
  let S := Finset.range (N₀ + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
  let δ := S.inf' hS d
  have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr (fun N _ => hd N)
  refine ⟨δ, hδ, ?_⟩
  intro N hN ν L F hF hratio Ω hΩ u G hmin
  have hNmem : N ∈ S := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hN)
  have hle : δ ≤ d N := Finset.inf'_le d hNmem
  exact (hbound N (hF.div_ellipticity hM hratio) hΩ
    (hmin.mul_integrand (inv_nonneg.mpr hF.1.le))).trans
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left hle _))

/-- When singular-set dimensions approach the codimension-two threshold,
the target dimension and ellipticity ratio eventually escape any pair of
simultaneous upper bounds. -/
theorem eventually_dim_or_ratio_gt_of_tendsto_dimH_singularSet
    {n : ℕ} (hn : 3 ≤ n) {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {ν L : ι → ℝ} {F : ∀ i, GradientMatrix (N i) n → ℝ}
    {Ω : ι → Set (Euclidean n)} {u : ∀ i, Euclidean n → Euclidean (N i)}
    {G : ∀ i, Euclidean n → Euclidean n →L[ℝ] Euclidean (N i)}
    (hF : ∀ i, IsUniformlyConvexIntegrand (ν i) (L i) (F i))
    (hΩ : ∀ i, IsOpen (Ω i)) (hmin : ∀ i, IsLocalMinimizer (F i) (Ω i) (u i) (G i))
    (hlim : Tendsto (fun i => dimH (singularSet (Ω i) (G i))) l
      (𝓝 (ENNReal.ofReal ((n : ℝ) - 2))))
    (N₀ : ℕ) (M : ℝ) :
    ∀ᶠ i in l, N₀ < N i ∨ M < L i / ν i := by
  obtain ⟨δ, hδ, hgap⟩ :=
    exists_uniform_singularSet_dimension_gap_of_ratio n N₀ hn (le_max_left 1 M)
  have hnR : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hb : ENNReal.ofReal ((n : ℝ) - 2 - δ) < ENNReal.ofReal ((n : ℝ) - 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hnR)).mpr (sub_lt_self _ hδ)
  filter_upwards [hlim.eventually (Ioi_mem_nhds hb)] with i hi
  by_contra! h
  exact (not_lt_of_ge (hgap (N i) h.1 (hF i) (h.2.trans (le_max_right 1 M))
    (hΩ i) (hmin i))) hi

/-- The singular set of a local minimizer has Lebesgue measure zero in every
source dimension of the manuscript. -/
theorem IsLocalMinimizer.volume_singularSet_eq_zero {n N : ℕ} (hn : 2 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    volume (singularSet Ω G) = 0 := by
  by_cases hn' : 3 ≤ n
  · have hdim : dimH (singularSet Ω G) < (n : ℝ≥0∞) := by
      refine (hmin.dimH_singularSet_lt hn' hF hΩ).trans_le ?_
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by norm_num))
    have hzero : (μH[(n : ℝ≥0)] : Measure (Euclidean n)) (singularSet Ω G) = 0 :=
      hausdorffMeasure_of_dimH_lt (by exact_mod_cast hdim)
    let m : Measure (Euclidean n) := μH[Module.finrank ℝ (Euclidean n)]
    have hm : m (singularSet Ω G) = 0 := by
      change (μH[(Module.finrank ℝ (Euclidean n) : ℕ)] : Measure (Euclidean n))
        (singularSet Ω G) = 0
      rw [finrank_euclideanSpace_fin]
      exact hzero
    exact Measure.absolutelyContinuous_isAddHaarMeasure volume m hm
  · have h₂ : n = 2 := by omega
    subst n
    have hzero : singularSet Ω G = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.2 (hmin.mem_regularSet_planar hF hΩ hx.1)
    rw [hzero, measure_empty]

end FatSingularSets
