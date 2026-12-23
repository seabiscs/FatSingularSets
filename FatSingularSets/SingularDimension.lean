module

public import FatSingularSets.CampanatoRepresentative
public import FatSingularSets.BallPoincare
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

/-!
# Dimension bound for the singular set from local higher differentiability
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace FatSingularSets

variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem sqrt_integral_norm_sq_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → Y} (hf : MemLp f 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hf.aestronglyMeasurable.norm.pow 2), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have heq : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ :=
    lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq]

omit [CompleteSpace Y] in
private theorem norm_integral_le_eLpNorm_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → Y} (hf : Integrable f μ) :
    ‖∫ x, f x ∂μ‖ ≤ (eLpNorm f 1 μ).toReal := by
  apply (norm_integral_le_integral_norm f).trans
  rw [eLpNorm_one_eq_lintegral_enorm hf.1, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => norm_nonneg _) hf.norm.1]
  simp only [ofReal_norm, le_refl]

private theorem ballExcess_le_normalized_eLpNorm {f : Euclidean n → Y}
    {x : Euclidean n} {r p : ℝ} (hr : 0 < r) (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball x r))) (a : Y) :
    ballExcess volume f x r ≤ 2 *
      (eLpNorm (fun z => f z - a) (ENNReal.ofReal p)
        ((volume (ball x r))⁻¹ • volume.restrict (ball x r))).toReal := by
  let B := ball x r
  let ν : Measure (Euclidean n) := (volume B)⁻¹ • volume.restrict B
  have hB₀ : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBtop : volume B ≠ ⊤ := measure_ball_ne_top
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hB₀ hBtop]⟩
  let m := ballAverage volume f x r
  have hm : m = ∫ z, f z ∂ν := setAverage_eq' volume f B
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by exact_mod_cast ENNReal.ofReal_le_ofReal hp
  have hν := hf.smul_measure (ENNReal.inv_ne_top.mpr hB₀)
  have h2 := hν.mono_exponent h2p
  have h1 := h2.integrable (by norm_num)
  let v (z : Euclidean n) := f z - a
  let c (z : Euclidean n) := a - m
  have hv := h2.sub (memLp_const (μ := ν) a)
  have hvc := hν.sub (memLp_const (μ := ν) a)
  have hcomp (q : ℝ≥0∞) (hq : q ≤ ENNReal.ofReal p) :
      (eLpNorm v q ν).toReal ≤ (eLpNorm v (ENNReal.ofReal p) ν).toReal :=
    ENNReal.toReal_mono hvc.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq)
  have hmean : ‖a - m‖ ≤ (eLpNorm v 1 ν).toReal := by
    have hv1 := Integrable.sub h1 (integrable_const a)
    have h := norm_integral_le_eLpNorm_one hv1
    change ‖∫ z, f z - a ∂ν‖ ≤ (eLpNorm v 1 ν).toReal at h
    rw [integral_sub h1 (integrable_const a), integral_const, probReal_univ, one_smul,
      ← hm] at h
    rwa [norm_sub_rev]
  have hc : MemLp c 2 ν := memLp_const _
  have htriangle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hv.eLpNorm_ne_top, hc.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (μ := ν) (f := v) (g := c) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  rw [ENNReal.toReal_add hv.eLpNorm_ne_top hc.eLpNorm_ne_top] at htriangle
  have hnormc : (eLpNorm c 2 ν).toReal = ‖a - m‖ := by
    change (eLpNorm (fun _ : Euclidean n => a - m) 2 ν).toReal = _
    rw [eLpNorm_const' _ (by norm_num) (by simp), measure_univ, ENNReal.one_rpow, mul_one]
    exact toReal_enorm _
  have hsum : (fun z => f z - m) = v + c := by
    funext z
    exact (sub_add_sub_cancel (f z) a m).symm
  calc
    _ = (eLpNorm (fun z => f z - m) 2 ν).toReal := by
      unfold ballExcess
      rw [setAverage_eq']
      exact sqrt_integral_norm_sq_eq (h2.sub (memLp_const m))
    _ ≤ (eLpNorm v 2 ν).toReal + ‖a - m‖ := by rw [hsum, ← hnormc]; exact htriangle
    _ ≤ (eLpNorm v (ENNReal.ofReal p) ν).toReal +
        (eLpNorm v (ENNReal.ofReal p) ν).toReal :=
      add_le_add (hcomp 2 h2p) (hmean.trans (hcomp 1 ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2p)))
    _ = _ := by ring

/-- The absolutely continuous measure with density equal to the (p)-energy of
the weak derivative on the local region. -/
noncomputable def localGradientEnergyMeasure {U : Set (Euclidean n)}
    (D : Euclidean n → Euclidean n →L[ℝ] Y) (p : ℝ) : Measure (Euclidean n) :=
  (volume.restrict U).withDensity (fun x => ‖D x‖ₑ ^ p)

omit [CompleteSpace Y] in
private theorem localGradientEnergyMeasure_finite {U : Set (Euclidean n)} {p : ℝ}
    (hp : 0 < p) {D : Euclidean n → Euclidean n →L[ℝ] Y}
    (hD : MemLp D (ENNReal.ofReal p) (volume.restrict U)) :
    IsFiniteMeasure (localGradientEnergyMeasure (U := U) D p) := by
  apply isFiniteMeasure_withDensity
  have h := hD.enorm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  have hfin := h.eLpNorm_ne_top
  rw [eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable] at hfin
  simpa only [ENNReal.toReal_ofReal hp.le, enorm_eq_self] using hfin

/-- Uniform local Poincaré control in exactly the form needed for the
Hausdorff dimension estimate from density. -/
theorem exists_ballExcess_le_of_hasW1pGradient [FiniteDimensional ℝ Y]
    (hn : 0 < n) {U : Set (Euclidean n)} {p : ℝ} (hp : 2 ≤ p)
    {f : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y}
    (hf : HasW1pGradient (ENNReal.ofReal p) U f D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euclidean n, ∀ {r : ℝ}, 0 < r → ball x r ⊆ U →
      ballExcess volume f x r ≤
        C * (r ^ (-((n : ℝ) - p)) *
          ((localGradientEnergyMeasure (U := U) D p) (ball x r)).toReal) ^ (1 / p) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hP⟩ := DeGiorgi.poincare_ball_vector_ofFatHasW1pGradient (d := n) Y
  let b := (volume : Measure (Euclidean n)).real (ball 0 1)
  have hb : 0 < b := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_ne_top
  refine ⟨2 * C.toReal * b ^ (-(1 / p)), by positivity, ?_⟩
  intro x r hr hsub
  let B := ball x r
  let ν : Measure (Euclidean n) := volume.restrict B
  have hB₀ : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBtop : volume B ≠ ⊤ := measure_ball_ne_top
  have hfB : HasW1pGradient (ENNReal.ofReal p) B f D :=
    ⟨hf.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      hf.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), hf.2.2.mono hsub⟩
  obtain ⟨a, ha⟩ := hP (by linarith only [hp] : 1 ≤ p) hr hfB
  have hscale : (eLpNorm (fun z => f z - a) (ENNReal.ofReal p) ((volume B)⁻¹ • ν)).toReal =
      ((volume : Measure (Euclidean n)).real B) ^ (-(1 / p)) *
      (eLpNorm (fun z => f z - a) (ENNReal.ofReal p) ν).toReal := by
    have hmeas : AEStronglyMeasurable (fun z => f z - a) ν :=
      hfB.1.aestronglyMeasurable.sub aestronglyMeasurable_const
    rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top _ _ hmeas, smul_eq_mul,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hp0.le, Real.inv_rpow ENNReal.toReal_nonneg, measureReal_def, Real.rpow_neg ENNReal.toReal_nonneg]
  have hD : (eLpNorm D (ENNReal.ofReal p) ν).toReal =
      ((localGradientEnergyMeasure (U := U) D p) B).toReal ^ (1 / p) := by
    rw [localGradientEnergyMeasure, withDensity_apply _ measurableSet_ball,
      Measure.restrict_restrict_of_subset hsub, eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hfB.2.1.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
  have hP' := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hfB.2.1.eLpNorm_ne_top) ha
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] at hP'
  have hvol : (volume : Measure (Euclidean n)).real B = r ^ (n : ℝ) * b := by
    have h := congrArg ENNReal.toReal (Measure.addHaar_ball_of_pos volume x hr)
    simpa only [B, b, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
      finrank_euclideanSpace_fin, Real.rpow_natCast] using h
  have hR : r ^ ((n : ℝ) * -(1 / p)) * r = r ^ (-((n : ℝ) - p) * (1 / p)) := by
    calc
      _ = r ^ ((n : ℝ) * -(1 / p)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hr]
        congr 1
        field_simp [hp0.ne']
        ring
  calc
    _ ≤ 2 * (eLpNorm (fun z => f z - a) (ENNReal.ofReal p) ((volume B)⁻¹ • ν)).toReal :=
      ballExcess_le_normalized_eLpNorm hr hp hfB.1 a
    _ ≤ 2 * (((volume : Measure (Euclidean n)).real B) ^ (-(1 / p)) *
            (C.toReal * r * (eLpNorm D (ENNReal.ofReal p) ν).toReal)) := by
      rw [hscale]
      gcongr
    _ = _ := by
      rw [hvol, Real.mul_rpow (Real.rpow_nonneg hr.le _) hb.le,
        ← Real.rpow_mul hr.le, hD, Real.mul_rpow (Real.rpow_nonneg hr.le _) ENNReal.toReal_nonneg,
        ← Real.rpow_mul hr.le]
      calc
        _ = 2 * C.toReal * b ^ (-(1 / p)) *
            ((r ^ ((n : ℝ) * -(1 / p)) * r) *
              ((localGradientEnergyMeasure (U := U) D p) B).toReal ^ (1 / p)) := by ring
        _ = _ := by rw [hR]

/-- Dyadic balls at an interior point eventually lie in the open set. -/
theorem eventually_dyadicBall_subset {U : Set (Euclidean n)} (hU : IsOpen U)
    {x : Euclidean n} (hx : x ∈ U) :
    ∀ᶠ k in atTop, ball x (dyadicRadius k) ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  filter_upwards [tendsto_dyadicRadius.eventually (gt_mem_nhds hr)] with k hk
  exact (ball_subset_ball hk.le).trans hball

set_option synthInstance.maxHeartbeats 100000 in
/-- Local bound for the points where converging averages and vanishing excess
would contradict singularity. -/
theorem dimH_singularSet_inter_le_of_hasW1pGradient {N : ℕ} (hn : 0 < n)
    {Ω U : Set (Euclidean n)} (hU : IsOpen U)
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {D : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)}
    {p : ℝ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (hG : HasW1pGradient (ENNReal.ofReal p) U G D)
    (hregular : ∀ x ∈ Ω, (∃ a, Tendsto (dyadicBallAverage volume G x) atTop (𝓝 a)) →
      Tendsto (dyadicBallExcess volume G x) atTop (𝓝 0) → x ∈ regularSet Ω G) :
    dimH (singularSet Ω G ∩ U) ≤ ENNReal.ofReal ((n : ℝ) - p) := by
  have hp0 : 0 < p := by linarith
  let d := Real.toNNReal ((n : ℝ) - p)
  have hd : (d : ℝ) = (n : ℝ) - p := Real.coe_toNNReal _ (sub_nonneg.mpr hpn)
  have hd' : (d : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) - p) := rfl
  let μ := localGradientEnergyMeasure (U := U) D p
  let : IsFiniteMeasure μ := localGradientEnergyMeasure_finite hp0 hG.2.1
  obtain ⟨C, hC, hbound⟩ := exists_ballExcess_le_of_hasW1pGradient hn hp hG
  rw [← hd']
  refine dimH_le_of_dyadicBallExcess_bound volume μ (singularSet Ω G ∩ U) d hp0 G
    (fun x hx h => hx.1.2 (hregular x hx.1.1 h.1 h.2)) ?_ ?_
  · intro x hx
    filter_upwards [eventually_dyadicBall_subset hU hx.2] with k hk
    have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by exact_mod_cast ENNReal.ofReal_le_ofReal hp
    let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x (dyadicRadius k))) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact (hG.1.mono_measure (Measure.restrict_mono hk le_rfl)).mono_exponent h2p
  · intro x hx
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_dyadicBall_subset hU hx.2] with k hk
    simpa only [dyadicBallExcess, dyadicBallAverage, ballExcess, ballAverage, hd, μ] using
      hbound x (dyadicRadius_pos k) hk

/-- A fixed exponent of local higher differentiability yields the global upper
bound by a countable open subcover. -/
theorem dimH_singularSet_le_of_locally_hasW1pGradient {N : ℕ} (hn : 0 < n)
    {Ω : Set (Euclidean n)} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {p : ℝ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (hG : ∀ x ∈ Ω, ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧
      ∃ D, HasW1pGradient (ENNReal.ofReal p) U G D)
    (hregular : ∀ x ∈ Ω, (∃ a, Tendsto (dyadicBallAverage volume G x) atTop (𝓝 a)) →
      Tendsto (dyadicBallExcess volume G x) atTop (𝓝 0) → x ∈ regularSet Ω G) :
    dimH (singularSet Ω G) ≤ ENNReal.ofReal ((n : ℝ) - p) := by
  choose U hU hUx D hUD using fun x : Ω => hG x x.2
  obtain ⟨s, hs, hcov⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hUx ⟨x, hx⟩⟩)
  have hc : singularSet Ω G ⊆ ⋃ x ∈ s, singularSet Ω G ∩ U x := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx.1)
    obtain ⟨hjs, hjx⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, hx, hjx⟩⟩
  apply (dimH_mono hc).trans
  rw [dimH_bUnion hs]
  exact iSup_le fun x => iSup_le fun _ =>
    dimH_singularSet_inter_le_of_hasW1pGradient hn (hU x) hp hpn (hUD x) hregular

set_option synthInstance.maxHeartbeats 100000 in
/-- Single-scale improvement supplies the regularity criterion for the dimension
bound when the gradient is locally Sobolev with a uniform exponent. -/
theorem dimH_singularSet_le_of_singleScale {N : ℕ} (hn : 0 < n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {p : ℝ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (hG : ∀ x ∈ Ω, ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧
      ∃ D, HasW1pGradient (ENNReal.ofReal p) U G D)
    (himprove : ∀ M > 0, ∃ R ε θ κ : ℝ, 0 < R ∧ 0 < ε ∧ 0 < θ ∧ θ < 1 ∧
      0 ≤ κ ∧ κ < 1 ∧ HasBallExcessImprovement volume G Ω R M ε θ κ) :
    dimH (singularSet Ω G) ≤ ENNReal.ofReal ((n : ℝ) - p) := by
  refine dimH_singularSet_le_of_locally_hasW1pGradient hn hp hpn hG ?_
  rintro x hx ⟨a, ha⟩ hE
  obtain ⟨U, hU, hxU, D, hD⟩ := hG x hx
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by exact_mod_cast ENNReal.ofReal_le_ofReal hp
  have hloc : ∀ᶠ k in atTop, ball x (dyadicRadius k) ⊆ Ω ∧
      MemLp G 2 (volume.restrict (ball x (dyadicRadius k))) := by
    filter_upwards [eventually_dyadicBall_subset hΩ hx, eventually_dyadicBall_subset hU hxU]
      with k hko hku
    let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x (dyadicRadius k))) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact ⟨hko, (hD.1.mono_measure (Measure.restrict_mono hku le_rfl)).mono_exponent h2p⟩
  obtain ⟨r, hr, hsub, g, hgc, hgf⟩ :=
    exists_continuousOn_ae_eq_of_dyadicBallExcess volume hloc ha hE himprove
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hsub, g, hgc, hgf⟩

end FatSingularSets
