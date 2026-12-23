module

public import FatSingularSets.NonlinearExcess
public import FatSingularSets.InteriorExcessPower
public import FatSingularSets.MatrixPowerGain
public import FatSingularSets.LocalHigherDifferentiability

@[expose] public section

/-!
# Partial regularity and the strict singular-set dimension bound
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

/-- A point with convergent dyadic gradient averages and vanishing dyadic
excess has a neighborhood with a continuous representative of the gradient. -/
theorem IsLocalMinimizer.mem_regularSet_of_dyadic_excess {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) {x : Euclidean n} (hx : x ∈ Ω)
    (hmean : ∃ a, Tendsto (dyadicBallAverage volume G x) atTop (𝓝 a))
    (hsmall : Tendsto (dyadicBallExcess volume G x) atTop (𝓝 0)) :
    x ∈ regularSet Ω G := by
  let : NeZero n := ⟨by omega⟩
  have hn₂ : 2 < n := by omega
  obtain ⟨R, hR, hRΩ, D, hu, hG⟩ := hmin.exists_ball_hasW22Gradient hF hΩ hx
  let U := ball x (R / 2)
  have hU : IsOpen U := isOpen_ball
  have hxU : x ∈ U := mem_ball_self (by positivity)
  have hUR : U ⊆ ball x R := ball_subset_ball (by linarith)
  have hclosure : closure U ⊆ Ω := by
    change closure (ball x (R / 2)) ⊆ Ω
    rw [closure_ball _ (by positivity : 0 < R / 2).ne']
    exact (closedBall_subset_ball (by linarith)).trans hRΩ
  have hGU : MemLp G 2 (volume.restrict U) :=
    hG.1.mono_measure (Measure.restrict_mono hUR le_rfl)
  let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
  have hnR : 2 < (n : ℝ) := by exact_mod_cast hn₂
  have hs : 2 < s := (lt_div_iff₀ (sub_pos.mpr hnR)).mpr (by ring_nf; linarith)
  obtain ⟨Cnorm, hCnorm, hgain⟩ := hmin.shifted_sobolev_gradient hn₂ hF hΩ
  obtain ⟨C, hC, havg⟩ := exists_normalized_interior_power_of_eLpNorm hn₂ Cnorm hCnorm
  obtain ⟨Cmat, hCmat, hgmat⟩ :=
    exists_matrixPowerGain_of_operatorPowerGain (n := n) (N := N) (s := s)
      (by linarith) hC
  apply mem_regularSet_of_matrix_singleScale hU (subset_closure.trans hclosure)
      hGU ?_ hxU hmean hsmall
  apply hmin.hasMatrixBallExcess_of_interior_power_bound hn hF hΩ hclosure
      (η := 1 / 2) (by norm_num) (by norm_num) hs hCmat
  intro f y r hr hsub
  have hyR : ball y r ⊆ ball x R := hsub.trans hUR
  have huy : HasW1pGradient 2 (ball y r) u G :=
    ⟨hu.1.mono_measure (Measure.restrict_mono hyR le_rfl),
      hu.2.1.mono_measure (Measure.restrict_mono hyR le_rfl), hu.2.2.mono hyR⟩
  have hGy : HasW1pGradient 2 (ball y r) G D :=
    ⟨hG.1.mono_measure (Measure.restrict_mono hyR le_rfl),
      hG.2.1.mono_measure (Measure.restrict_mono hyR le_rfl), hG.2.2.mono hyR⟩
  let T := ballAverage volume G y r
  let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball y r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hD : MemLp (fun z => G z - T) 2 (volume.restrict (ball y r)) :=
    hGy.1.sub (memLp_const T)
  have hscale : 2 * ((1 / 2 : ℝ) * r) = r := by ring
  have hraw := hgain y (r := (1 / 2) * r) (by positivity)
    (by simpa only [hscale] using hyR.trans hRΩ)
    (by simpa only [hscale] using huy) (by simpa only [hscale] using hGy) T
  refine hgmat (G := G) (η := 1 / 2) hr (by norm_num) hGy.1 (havg hr hD ?_)
  simpa only [hscale] using hraw

/-- For fixed source and target dimensions and ellipticity constants, the
strict gap in the Hausdorff bound is uniform across local minimizers. -/
theorem exists_uniform_singularSet_dimension_gap (n N : ℕ) (hn : 3 ≤ n)
    {ν L : ℝ} (hν : 0 < ν) (hνL : ν ≤ L) :
    ∃ δ > (0 : ℝ),
      ∀ {F : GradientMatrix N n → ℝ}, IsUniformlyConvexIntegrand ν L F →
      ∀ {Ω : Set (Euclidean n)}, IsOpen Ω →
      ∀ {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
      IsLocalMinimizer F Ω u G →
        dimH (singularSet Ω G) ≤ ENNReal.ofReal ((n : ℝ) - 2 - δ) := by
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_uniform_dimH_singularSet_le_of_dyadic_criterion n N (by omega) hν hνL
  refine ⟨δ, hδ, ?_⟩
  intro F hF Ω hΩ u G hmin
  exact hbound hF hΩ hmin (fun _ hx => hmin.mem_regularSet_of_dyadic_excess hn hF hΩ hx)

/-- The singular set of any local minimizer in the manuscript has
Hausdorff dimension strictly below the codimension-two threshold. -/
theorem IsLocalMinimizer.dimH_singularSet_lt {n N : ℕ} (hn : 3 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    dimH (singularSet Ω G) < ENNReal.ofReal ((n : ℝ) - 2) := by
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_singularSet_dimension_gap n N hn hF.1 hF.2.1
  have hnR : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact (hbound hF hΩ hmin).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hnR)).mpr (by linarith))

end FatSingularSets
