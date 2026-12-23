module

public import FatSingularSets.ProjectionLift
public import FatSingularSets.EnergyGap
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section

/-!
# Lebesgue points of the weak gradient on the singular cylinder

The lower blow-up estimate in Theorem 1.1 makes the averages of the
Frobenius distance from any fixed matrix diverge at each cylinder point.
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

set_option maxHeartbeats 800000 in
/-- The lower gradient blow-up estimate holds on the smooth complement and
passes almost everywhere to the actual weak gradient. It forces divergence
of the ball averages of the distance from every fixed reference gradient. -/
theorem tendsto_average_norm_sub_weakGradient_cantorCylinder {n N : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {C : Set (Euclidean 3)} (hC : IsClosed C)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 Ω u G)
    (hnull : volume (Ω ∩ firstThree hn ⁻¹' C) = 0)
    (hsmooth : ContDiffOn ℝ 1 u (Ω \ (Ω ∩ firstThree hn ⁻¹' C)))
    {α c d₀ : ℝ} (hα : 0 < α) (hc : 0 < c) (hd₀ : 0 < d₀)
    (hblow : ∀ y ∈ Ω, 0 < infDist (firstThree hn y) C → infDist (firstThree hn y) C ≤ d₀ →
      1 / (c * infDist (firstThree hn y) C ^ α) ≤ ‖gradientMatrix (fderiv ℝ u y)‖)
    {x : Euclidean n} (hx : x ∈ Ω ∩ firstThree hn ⁻¹' C) (A : GradientMatrix N n) :
    Tendsto (fun r : ℝ => ⨍ y in ball x r, ‖gradientMatrix (G y) - A‖ ∂volume)
      (𝓝[>] (0 : ℝ)) atTop := by
  let E := Euclidean n
  let S : Set E := Ω ∩ firstThree hn ⁻¹' C
  have hxC : firstThree hn x ∈ C := hx.2
  have hC₀ : C.Nonempty := ⟨firstThree hn x, hxC⟩
  have hOpen : IsOpen (Ω \ S) := by
    have heq : Ω \ S = Ω \ (firstThree hn ⁻¹' C) := by
      ext y
      change (y ∈ Ω ∧ ¬ (y ∈ Ω ∧ firstThree hn y ∈ C)) ↔
        (y ∈ Ω ∧ firstThree hn y ∉ C)
      tauto
    rw [heq]
    exact hΩ.sdiff (hC.preimage (lipschitzWith_firstThree hn).continuous)
  have hSae : ∀ᵐ y ∂(volume : Measure E), y ∉ S :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using (show volume S = 0 from hnull))
  have heq : (volume : Measure E).restrict (Ω \ S) = volume.restrict Ω := by
    apply Measure.restrict_congr_set
    filter_upwards [hSae] with y hy
    change (y ∈ Ω \ S) = (y ∈ Ω)
    simp [hy]
  have hG := hu.2.2.ae_eq_fderiv_on hOpen sdiff_subset hsmooth
  rw [heq] at hG
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx.1
  refine tendsto_atTop.2 fun L => ?_
  let W := max 1 (L + ‖A‖)
  have hW : 0 < W := zero_lt_one.trans_le (le_max_left _ _)
  let ρ := (1 / (c * W)) ^ (1 / α)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hρα : ρ ^ α = 1 / (c * W) := by
    dsimp [ρ]
    rw [← Real.rpow_mul (by positivity)]
    rw [show 1 / α * α = 1 from div_mul_cancel₀ _ hα.ne', Real.rpow_one]
  let R := min ε (min d₀ ρ)
  have hR : 0 < R := lt_min hε (lt_min hd₀ hρ)
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrε : r ≤ ε := (hr.2.le.trans (min_le_left _ _))
  have hrd₀ : r ≤ d₀ := hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrρ : r ≤ ρ := hr.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hballΩ : ball x r ⊆ Ω := (ball_subset_ball hrε).trans hεΩ
  have hμ : (volume : Measure E).restrict (ball x r) ≤ volume.restrict Ω :=
    Measure.restrict_mono hballΩ le_rfl
  let Z (y : E) := gradientMatrix (G y)
  have hpoint : ∀ᵐ y ∂(volume : Measure E).restrict (ball x r), L ≤ ‖Z y - A‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_mono hμ hG,
      ae_mono Measure.restrict_le_self hSae] with y hy hGy hyS
    have hyΩ := hballΩ hy
    have hyC : firstThree hn y ∉ C := fun hyC => hyS ⟨hyΩ, hyC⟩
    have hpos : 0 < infDist (firstThree hn y) C :=
      (infDist_pos_iff_notMem_closure hC₀).1 (by simpa only [hC.closure_eq] using hyC)
    have hlip : dist (firstThree hn y) (firstThree hn x) ≤ dist y x := by
      simpa using (lipschitzWith_firstThree hn).dist_le_mul y x
    have hdist : dist y x < r := hy
    have hle : infDist (firstThree hn y) C ≤ r :=
      (infDist_le_dist_of_mem hxC).trans (hlip.trans hdist.le)
    have hproduct : W * (c * infDist (firstThree hn y) C ^ α) ≤ 1 := by
      calc
        _ ≤ W * (c * ρ ^ α) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hpos.le (hle.trans hrρ) hα.le) hc.le) hW.le
        _ = 1 := by rw [hρα]; field_simp [hc.ne', hW.ne']
    have hWZ : W ≤ ‖Z y‖ := by
      change W ≤ ‖gradientMatrix (G y)‖
      rw [hGy]
      exact ((le_div_iff₀ (mul_pos hc (Real.rpow_pos_of_pos hpos _))).2 hproduct).trans
        (hblow y hyΩ hpos (hle.trans hrd₀))
    have htri : ‖Z y‖ ≤ ‖Z y - A‖ + ‖A‖ := by
      calc
        ‖Z y‖ = ‖(Z y - A) + A‖ := by rw [sub_add_cancel]
        _ ≤ ‖Z y - A‖ + ‖A‖ := norm_add_le _ _
    linarith [(le_max_right 1 (L + ‖A‖)).trans (hWZ.trans htri)]
  have hvol : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr.1).ne'
  have hfin : volume (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure E).restrict (ball x r)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin.lt_top⟩
  have hZLp : MemLp Z 2 (volume.restrict (ball x r)) :=
    (hu.2.1.continuousLinearMap_comp (gradientMatrixCLM n N)).mono_measure hμ
  have hZi : IntegrableOn (fun y => ‖Z y - A‖) (ball x r) :=
    ((hZLp.sub (memLp_const A)).integrable (by norm_num)).norm
  have hLi : IntegrableOn (fun _ : E => L) (ball x r) := integrableOn_const hfin
  change L ≤ ⨍ y in ball x r, ‖Z y - A‖ ∂volume
  rw [← setAverage_const hvol hfin L, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hLi hZi hpoint)
    (inv_nonneg.mpr measureReal_nonneg)

/-- No point of the singular cylinder is a Lebesgue point of the weak
gradient. The statement allows an arbitrary choice of the reference value
at that point. -/
theorem not_tendsto_average_norm_sub_weakGradient_cantorCylinder {n N : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {C : Set (Euclidean 3)} (hC : IsClosed C)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 Ω u G)
    (hdim : dimH (Ω ∩ firstThree hn ⁻¹' C) < n)
    (hsmooth : ContDiffOn ℝ 1 u (Ω \ (Ω ∩ firstThree hn ⁻¹' C)))
    {α c d₀ : ℝ} (hα : 0 < α) (hc : 0 < c) (hd₀ : 0 < d₀)
    (hblow : ∀ y ∈ Ω, 0 < infDist (firstThree hn y) C → infDist (firstThree hn y) C ≤ d₀ →
      1 / (c * infDist (firstThree hn y) C ^ α) ≤ ‖gradientMatrix (fderiv ℝ u y)‖)
    {x : Euclidean n} (hx : x ∈ Ω ∩ firstThree hn ⁻¹' C) (A : GradientMatrix N n) :
    ¬ Tendsto (fun r : ℝ => ⨍ y in ball x r, ‖gradientMatrix (G y) - A‖ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hdiv := tendsto_average_norm_sub_weakGradient_cantorCylinder hn hΩ hC hu
    (volume_eq_zero_of_dimH_lt hdim) hsmooth hα hc hd₀ hblow hx A
  intro hlim
  exact not_le_of_gt one_pos (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (tendsto_atTop.1 hdiv 1))

end FatSingularSets
