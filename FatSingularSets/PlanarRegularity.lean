module

public import FatSingularSets.AllRadii

@[expose] public section

/-!
# Planar regularity from higher integrability of the weak Hessian
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
private theorem exists_planar_hessian_norm_bound (N : ℕ)
    {ν L : ℝ} (hν : 0 < ν) (hνL : ν ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {F : GradientMatrix N 2 → ℝ}, IsUniformlyConvexIntegrand ν L F →
      ∀ {Ω : Set (Euclidean 2)}, IsOpen Ω →
      ∀ {u : Euclidean 2 → Euclidean N} {G : Euclidean 2 → Euclidean 2 →L[ℝ] Euclidean N},
        IsLocalMinimizer F Ω u G →
      ∀ (y : Euclidean 2) {r : ℝ}, 0 < r → ball y (2 * r) ⊆ Ω →
      ∀ {H : Euclidean 2 → Euclidean 2 →L[ℝ] (Euclidean 2 →L[ℝ] Euclidean N)},
        HasW1pGradient 2 (ball y (2 * r)) u G →
        HasW1pGradient 2 (ball y (2 * r)) G H →
        eLpNorm H 2 (volume.restrict (ball y r)) ≤ C * ENNReal.ofReal r⁻¹ *
          (volume (ball y (2 * r))) ^ (1 / 4 : ℝ) *
          eLpNorm H (ENNReal.ofReal (4 / 3)) (volume.restrict (ball y (2 * r))) := by
  obtain ⟨C, hC, hc⟩ := exists_uniform_caccioppoli_hessian_eLpNorm 2 N hν hνL
  obtain ⟨P, hP, hp⟩ := sobolev_poincare_ball (n := 2) (p := 4 / 3)
    (by norm_num) (by norm_num) (Euclidean 2 →L[ℝ] Euclidean N)
  refine ⟨C * P, ENNReal.mul_ne_top hC hP, ?_⟩
  intro F hF Ω hΩ u G hmin y r hr hΩ' H hu hH
  let B := ball y (2 * r)
  let μ : Measure (Euclidean 2) := volume.restrict B
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hqp : ENNReal.ofReal (4 / 3) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hHq : HasW1pGradient (ENNReal.ofReal (4 / 3)) B G H :=
    ⟨hH.1.mono_exponent hqp, hH.2.1.mono_exponent hqp, hH.2.2⟩
  obtain ⟨a, ha⟩ := hp (show 0 < 2 * r by positivity) hHq
  norm_num [ENNReal.ofReal_ofNat] at ha
  have hm : μ univ = volume B := Measure.restrict_apply_univ B
  have hmeas : AEStronglyMeasurable (fun z => G z - a) μ :=
    hH.1.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hcmp : eLpNorm (fun z => G z - a) 2 μ ≤
      eLpNorm (fun z => G z - a) 4 μ * (volume B) ^ (1 / 4 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4) (by norm_num) hmeas
    simpa only [hm, ENNReal.toReal_ofNat,
      show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using h
  calc
    _ ≤ C * ENNReal.ofReal r⁻¹ * eLpNorm (fun z => G z - a) 2 μ :=
      hc hF hΩ hmin y hr hΩ' hu hH a
    _ ≤ C * ENNReal.ofReal r⁻¹ *
        ((P * eLpNorm H (ENNReal.ofReal (4 / 3)) μ) * (volume B) ^ (1 / 4 : ℝ)) :=
      mul_le_mul' le_rfl (hcmp.trans (mul_le_mul' ha le_rfl))
    _ = _ := by dsimp only [B, μ]; ac_rfl

private theorem planar_integral_norm_rpow {X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X}
    {f : X → Y} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  rw [ENNReal.toReal_rpow, ← DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow hp hf,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) p)
      ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hf.norm)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

set_option maxHeartbeats 1000000 in
private theorem exists_planar_normalized_hessian_bound (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] (y : Euclidean 2) {r : ℝ}, 0 < r →
        ∀ {H : Euclidean 2 → Y}, MemLp H 2 (volume.restrict (ball y (2 * r))) →
        eLpNorm H 2 (volume.restrict (ball y r)) ≤ C * ENNReal.ofReal r⁻¹ *
          (volume (ball y (2 * r))) ^ (1 / 4 : ℝ) *
          eLpNorm H (ENNReal.ofReal (4 / 3)) (volume.restrict (ball y (2 * r))) →
        (ballAverage volume (fun z => (‖H z‖ ^ (4 / 3 : ℝ)) ^ (2 / (4 / 3 : ℝ))) y r) ^
            (1 / (2 / (4 / 3 : ℝ))) ≤
          K * ballAverage volume (fun z => ‖H z‖ ^ (4 / 3 : ℝ)) y (2 * r) := by
  let V := (volume : Measure (Euclidean 2)).real (ball 0 1)
  let A := C.toReal ^ 2 * (16 * V)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨max 1 (A ^ (2 / 3 : ℝ)), le_max_left _ _, ?_⟩
  intro Y _ y r hr H hH hraw
  let μ₁ : Measure (Euclidean 2) := volume.restrict (ball y r)
  let μ₂ : Measure (Euclidean 2) := volume.restrict (ball y (2 * r))
  let m₁ := (volume : Measure (Euclidean 2)).real (ball y r)
  let m₂ := (volume : Measure (Euclidean 2)).real (ball y (2 * r))
  have hm₁ : 0 < m₁ := ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_ne_top
  have hm₂ : 0 < m₂ := ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne' measure_ball_ne_top
  have hμ : IsFiniteMeasure μ₂ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hq₂ : ENNReal.ofReal (4 / 3) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hH₁ : MemLp H 2 μ₁ :=
    hH.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
  have hHq : MemLp H (ENNReal.ofReal (4 / 3)) μ₂ := hH.mono_exponent hq₂
  have hrpowFin : (volume (ball y (2 * r))) ^ (1 / 4 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_ne_top
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hrpowFin)
    hHq.eLpNorm_ne_top) hraw
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le), ← ENNReal.toReal_rpow] at hreal
  let I₁ := ∫ z, ‖H z‖ ^ (2 : ℝ) ∂μ₁
  let I₂ := ∫ z, ‖H z‖ ^ (4 / 3 : ℝ) ∂μ₂
  have hI₁ : (eLpNorm H 2 μ₁).toReal ^ 2 = I₁ := by
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_two, I₁] using
      planar_integral_norm_rpow (p := 2) (by norm_num) hH₁.aestronglyMeasurable
  have hI₂ : (eLpNorm H (ENNReal.ofReal (4 / 3)) μ₂).toReal ^ 2 = I₂ ^ (3 / 2 : ℝ) := by
    change _ = (∫ z, ‖H z‖ ^ (4 / 3 : ℝ) ∂μ₂) ^ (3 / 2 : ℝ)
    rw [← planar_integral_norm_rpow (by norm_num : (0 : ℝ) < 4 / 3) hHq.aestronglyMeasurable,
      ← Real.rpow_mul ENNReal.toReal_nonneg, show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num,
      Real.rpow_two]
  have hm₂pow : (m₂ ^ (1 / 4 : ℝ)) ^ 2 = m₂ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hm₂.le]
    norm_num
  have hI : I₁ ≤ (C.toReal * r⁻¹) ^ 2 * m₂ ^ (1 / 2 : ℝ) * I₂ ^ (3 / 2 : ℝ) := by
    have h := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    change (eLpNorm H 2 μ₁).toReal ^ 2 ≤
        (C.toReal * r⁻¹ * m₂ ^ (1 / 4 : ℝ) *
          (eLpNorm H (ENNReal.ofReal (4 / 3)) μ₂).toReal) ^ 2 at h
    rw [hI₁, mul_pow, mul_pow (C.toReal * r⁻¹), hm₂pow, hI₂] at h
    exact h
  have hvol (s : ℝ) (hs : 0 < s) :
      (volume : Measure (Euclidean 2)).real (ball y s) = s ^ 2 * V := by
    have h := congrArg ENNReal.toReal (Measure.addHaar_ball_of_pos volume y hs)
    simpa only [V, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.le _), finrank_euclideanSpace_fin] using h
  have hm₁eq : m₁ = r ^ 2 * V := hvol r hr
  have hm₂eq : m₂ = (2 * r) ^ 2 * V := hvol (2 * r) (by positivity)
  have hscale : (C.toReal * r⁻¹) ^ 2 * m₂ ^ 2 = A * m₁ := by
    rw [hm₁eq, hm₂eq]
    dsimp [A]
    field_simp
    ring
  have hI₁₀ : 0 ≤ I₁ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hI₂₀ : 0 ≤ I₂ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hI₂scale : I₂ ^ (3 / 2 : ℝ) = (I₂ / m₂) ^ (3 / 2 : ℝ) * m₂ ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (div_nonneg hI₂₀ hm₂.le) hm₂.le, div_mul_cancel₀ _ hm₂.ne']
  have hpow : m₂ ^ (1 / 2 : ℝ) * m₂ ^ (3 / 2 : ℝ) = m₂ ^ 2 := by
    rw [← Real.rpow_add hm₂, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
  have havg : I₁ / m₁ ≤ A * (I₂ / m₂) ^ (3 / 2 : ℝ) := by
    apply (div_le_iff₀ hm₁).mpr
    calc
      _ ≤ (C.toReal * r⁻¹) ^ 2 * m₂ ^ (1 / 2 : ℝ) * I₂ ^ (3 / 2 : ℝ) := hI
      _ = ((C.toReal * r⁻¹) ^ 2 * (m₂ ^ (1 / 2 : ℝ) * m₂ ^ (3 / 2 : ℝ))) *
          (I₂ / m₂) ^ (3 / 2 : ℝ) := by rw [hI₂scale]; ac_rfl
      _ = (A * (I₂ / m₂) ^ (3 / 2 : ℝ)) * m₁ := by rw [hpow, hscale]; ac_rfl
  have he (z : Euclidean 2) : (‖H z‖ ^ (4 / 3 : ℝ)) ^ (2 / (4 / 3 : ℝ)) =
      ‖H z‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  simp_rw [he, ballAverage, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
  rw [show (1 / (2 / (4 / 3 : ℝ))) = 2 / 3 by norm_num]
  change (I₁ / m₁) ^ (2 / 3 : ℝ) ≤ max 1 (A ^ (2 / 3 : ℝ)) * (I₂ / m₂)
  calc
    _ ≤ (A * (I₂ / m₂) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg hI₁₀ hm₁.le) havg (by norm_num)
    _ = A ^ (2 / 3 : ℝ) * (I₂ / m₂) := by
      have h := div_nonneg hI₂₀ hm₂.le
      rw [Real.mul_rpow hA (Real.rpow_nonneg h _), ← Real.rpow_mul h,
        show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hI₂₀ hm₂.le)

set_option maxHeartbeats 900000 in
private theorem planar_gradient_gehring {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
    {x : Euclidean 2} {r : ℝ} (hr : 0 < r)
    {f : Euclidean 2 → Y} {D : Euclidean 2 → Euclidean 2 →L[ℝ] Y}
    (hf : HasW1pGradient 2 (ball x r) f D)
    {K : ℝ} (hK : 1 ≤ K)
    (hRH : HasNormalizedReverseHolderOnBall (fun y => ‖D y‖ ^ (4 / 3 : ℝ)) x r
      (2 / (4 / 3 : ℝ)) K) :
    ∃ p > (2 : ℝ), HasW1pGradient (ENNReal.ofReal p) (ball x (r / 2)) f D := by
  let q : ℝ := 4 / 3
  obtain ⟨δ, hδ, hδ₁, hscalar⟩ :=
    exists_integrableOn_rpow_add_of_normalized_reverseHolder (n := 2) (p := 2 / q)
      (by dsimp [q]; norm_num) hK
  let B := ball x r
  let B' := ball x (r / 2)
  let μ : Measure (Euclidean 2) := volume.restrict B
  let μ' : Measure (Euclidean 2) := volume.restrict B'
  let v (z : Euclidean 2) := ‖D z‖ ^ q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let : IsFiniteMeasure μ' := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hvmeas : AEMeasurable v μ :=
    hf.2.1.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const
  let g (z : Euclidean 2) := max 0 (hvmeas.mk v z)
  have hg : Measurable g := measurable_const.max hvmeas.measurable_mk
  have hgv : g =ᵐ[μ] v := by
    filter_upwards [hvmeas.ae_eq_mk] with z hz
    change max 0 (hvmeas.mk v z) = v z
    rw [← hz, max_eq_right (Real.rpow_nonneg (norm_nonneg _) _)]
  have hv1 : IntegrableOn v B :=
    integrable_norm_rpow_of_le (p := q) (q := 2) hf.2.1.aestronglyMeasurable (by dsimp [q]; norm_num)
      (by norm_num) (by dsimp [q]; norm_num)
      (by simpa only [Real.rpow_two] using hf.2.1.integrable_norm_pow (p := 2) (by decide))
  have hvpow (z : Euclidean 2) : v z ^ (2 / q) = ‖D z‖ ^ (2 : ℕ) := by
    change (‖D z‖ ^ q) ^ (2 / q) = _
    rw [← Real.rpow_mul (norm_nonneg _), show q * (2 / q) = 2 by dsimp [q]; norm_num,
      Real.rpow_two]
  have hv2 : IntegrableOn (fun z => v z ^ (2 / q)) B := by
    simp_rw [hvpow]
    exact hf.2.1.integrable_norm_pow (p := 2) (by decide)
  have hgvpow (s : ℝ) : (fun z => g z ^ s) =ᵐ[μ] (fun z => v z ^ s) :=
    hgv.fun_comp (fun t : ℝ => t ^ s)
  have hgRH : HasNormalizedReverseHolderOnBall g x r (2 / q) K := by
    intro y s hs hsub
    have hsmall : ball y s ⊆ B :=
      (ball_subset_ball (show s ≤ 2 * s by linarith)).trans hsub
    have ha : ballAverage volume g y (2 * s) = ballAverage volume v y (2 * s) :=
      average_congr (hgv.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
    have hb : ballAverage volume (fun z => g z ^ (2 / q)) y s =
        ballAverage volume (fun z => v z ^ (2 / q)) y s :=
      average_congr ((hgvpow _).filter_mono (ae_mono (Measure.restrict_mono hsmall le_rfl)))
    rw [ha, hb]
    exact hRH y hs hsub
  have hgain := hscalar hr hg (fun z => le_max_left 0 _) (hv1.congr hgv.symm)
    (hv2.congr (hgvpow _).symm) hgRH
  have hsub : B' ⊆ B := ball_subset_ball (by linarith)
  have hμsub : μ' ≤ μ := Measure.restrict_mono hsub le_rfl
  have hgain' : IntegrableOn (fun z => v z ^ (2 / q + δ)) B' :=
    hgain.congr ((hgvpow _).filter_mono (ae_mono hμsub))
  let p := 2 + q * δ
  have hp : 2 < p := lt_add_of_pos_right _ (mul_pos (by dsimp [q]; norm_num) hδ)
  have hp₀ : 0 < p := zero_lt_two.trans hp
  have hp₄ : p ≤ 4 := by dsimp [p, q]; linarith
  have hp_eq : q * (2 / q + δ) = p := by dsimp [q, p]; ring
  have hp_pow (z : Euclidean 2) : v z ^ (2 / q + δ) = ‖D z‖ ^ p := by
    dsimp [v]
    rw [← Real.rpow_mul (norm_nonneg _), hp_eq]
  simp_rw [hp_pow] at hgain'
  have hHLp : MemLp D (ENNReal.ofReal p) μ' := by
    have h := integrable_norm_rpow_iff (hf.2.1.mono_measure hμsub).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp₀.le] at h
    exact h.mp hgain'
  have hqp : ENNReal.ofReal q ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by dsimp [q]; norm_num)
  have hhq : HasW1pGradient (ENNReal.ofReal q) B' f D :=
    ⟨(hf.1.mono_measure hμsub).mono_exponent hqp,
      (hf.2.1.mono_measure hμsub).mono_exponent hqp, hf.2.2.mono hsub⟩
  have hG₄ : MemLp f 4 μ' := by
    have h := hhq.memLp_sobolev_conjugate_on_ball (by dsimp [q]; norm_num)
      (by dsimp [q]; norm_num) (by positivity : 0 < r / 2)
    norm_num [q, ENNReal.ofReal_ofNat] at h
    exact h
  refine ⟨p, hp, ⟨hG₄.mono_exponent ?_, hHLp, hf.2.2.mono hsub⟩⟩
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal hp₄

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The weak gradient has a local Sobolev exponent greater than two in the plane. -/
theorem IsLocalMinimizer.exists_planar_higher_gradient
    {N : ℕ} {ν L : ℝ} {F : GradientMatrix N 2 → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean 2)} (hΩ : IsOpen Ω) {u : Euclidean 2 → Euclidean N}
    {G : Euclidean 2 → Euclidean 2 →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {x : Euclidean 2} (hx : x ∈ Ω) :
    ∃ R > (0 : ℝ), ball x R ⊆ Ω ∧ ∃ p > (2 : ℝ),
      ∃ D, HasW1pGradient (ENNReal.ofReal p) (ball x R) G D := by
  obtain ⟨R, hR, hRΩ, D, hu, hG⟩ := hmin.exists_ball_hasW22Gradient hF hΩ hx
  obtain ⟨C, hC, hCacc⟩ := exists_planar_hessian_norm_bound N hF.1 hF.2.1
  obtain ⟨K, hK, hnorm⟩ := exists_planar_normalized_hessian_bound C hC
  have hRH : HasNormalizedReverseHolderOnBall (fun z => ‖D z‖ ^ (4 / 3 : ℝ)) x R
      (2 / (4 / 3 : ℝ)) K := by
    intro y r hr hB
    have hu' : HasW1pGradient 2 (ball y (2 * r)) u G :=
      ⟨hu.1.mono_measure (Measure.restrict_mono hB le_rfl),
        hu.2.1.mono_measure (Measure.restrict_mono hB le_rfl), hu.2.2.mono hB⟩
    have hG' : HasW1pGradient 2 (ball y (2 * r)) G D :=
      ⟨hG.1.mono_measure (Measure.restrict_mono hB le_rfl),
        hG.2.1.mono_measure (Measure.restrict_mono hB le_rfl), hG.2.2.mono hB⟩
    exact hnorm y hr hG'.2.1 (hCacc hF hΩ hmin y hr (hB.trans hRΩ) hu' hG')
  obtain ⟨p, hp, hGp⟩ := planar_gradient_gehring hR hG hK hRH
  exact ⟨R / 2, by positivity, (ball_subset_ball (by linarith)).trans hRΩ, p, hp, D, hGp⟩

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- A planar local minimizer has a continuous gradient representative near
every point of its open domain. -/
theorem IsLocalMinimizer.mem_regularSet_planar
    {N : ℕ} {ν L : ℝ} {F : GradientMatrix N 2 → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean 2)} (hΩ : IsOpen Ω) {u : Euclidean 2 → Euclidean N}
    {G : Euclidean 2 → Euclidean 2 →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {x : Euclidean 2} (hx : x ∈ Ω) :
    x ∈ regularSet Ω G := by
  obtain ⟨R, hR, hRΩ, p, hp, D, hG⟩ := hmin.exists_planar_higher_gradient hF hΩ hx
  let T := ball x R
  let s := R / 2
  let U := ball x s
  let μ := localGradientEnergyMeasure (U := T) D p
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_withDensity
    have h := hG.2.1.enorm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_two.trans hp))
      ENNReal.ofReal_ne_top
    have hfin := h.eLpNorm_ne_top
    rw [eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable] at hfin
    simpa only [ENNReal.toReal_ofReal (zero_le_two.trans hp.le), enorm_eq_self] using hfin
  have hμtop := measure_ne_top μ univ
  obtain ⟨C, hC, hbound⟩ :=
    exists_ballExcess_le_of_hasW1pGradient (n := 2) (by omega) hp.le hG
  let a := (p - 2) / p
  let θ : ℝ := 1 / 2
  let κ := θ ^ a
  let E := C * s ^ a * (μ univ).toReal ^ (1 / p)
  have hs : 0 < s := by positivity
  have hθ : 0 < θ := by norm_num [θ]
  have hθ₁ : θ < 1 := by norm_num [θ]
  have ha : 0 < a := div_pos (sub_pos.mpr hp) (zero_lt_two.trans hp)
  have hκ : 0 ≤ κ := Real.rpow_nonneg hθ.le _
  have hκ₁ : κ < 1 := Real.rpow_lt_one hθ.le hθ₁ ha
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hUT (y : Euclidean 2) (hy : y ∈ U) : ball y s ⊆ T := by
    intro z hz
    change dist z x < R
    exact (dist_triangle z y x).trans_lt (by
      have hzy := mem_ball.mp hz
      have hyx := mem_ball.mp hy
      dsimp [s] at hzy hyx
      linarith)
  have hdecay (y : Euclidean 2) (hy : y ∈ U) (k : ℕ) :
      ballExcess volume G y (θ ^ k * s) ≤ E * κ ^ k := by
    let t := θ ^ k * s
    have ht : 0 < t := mul_pos (pow_pos hθ _) hs
    have ht_le : t ≤ s :=
      mul_le_of_le_one_left hs.le (pow_le_one₀ hθ.le hθ₁.le)
    have h := hbound y ht ((ball_subset_ball ht_le).trans (hUT y hy))
    have hmeasure : (μ (ball y t)).toReal ≤ (μ univ).toReal :=
      ENNReal.toReal_mono hμtop (measure_mono (subset_univ _))
    have hscale : t ^ a = s ^ a * κ ^ k := by
      dsimp [t, κ]
      rw [Real.mul_rpow (pow_nonneg hθ.le _) hs.le,
        ← Real.rpow_natCast_mul hθ.le, mul_comm (k : ℝ) a, Real.rpow_mul_natCast hθ.le,
        mul_comm]
    have hrew : (t ^ (-((2 : ℝ) - p)) * (μ (ball y t)).toReal) ^ (1 / p) =
        t ^ a * (μ (ball y t)).toReal ^ (1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg,
        ← Real.rpow_mul ht.le]
      congr 2
      dsimp [a]
      ring
    change ballExcess volume G y t ≤ C *
      (t ^ (-((2 : ℝ) - p)) * (μ (ball y t)).toReal) ^ (1 / p) at h
    rw [hrew] at h
    calc
      _ ≤ C * (t ^ a * (μ (ball y t)).toReal ^ (1 / p)) := h
      _ ≤ C * (t ^ a * (μ univ).toReal ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hmeasure (by positivity))
          (Real.rpow_nonneg ht.le _)) hC
      _ = _ := by rw [hscale]; dsimp [E]; ac_rfl
  let : IsFiniteMeasure ((volume : Measure (Euclidean 2)).restrict T) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hG₂ : MemLp G 2 (volume.restrict T) := hG.1.mono_exponent (by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp.le)
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_ae_eq_of_ballExcess_decay volume
    measurableSet_ball measure_ball_ne_top measurableSet_ball hs hθ hθ₁ hκ hκ₁ hE hUT hG₂ hdecay
  exact ⟨U, isOpen_ball, mem_ball_self hs, (ball_subset_ball (by dsimp [s]; linarith)).trans hRΩ,
    g, hg, hge⟩

/-- The all-radii characterization in every source dimension of the manuscript. -/
theorem IsLocalMinimizer.singularSet_eq_all_radii
    {n N : ℕ} (hn : 2 ≤ n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hmin : IsLocalMinimizer F Ω u G) :
    singularSet Ω G =
      {x ∈ Ω | 0 < Filter.liminf (fun r => ENNReal.ofReal
        (⨍ y in ball x r, ‖gradientMatrix (G y) -
          ballAverage volume (fun z => gradientMatrix (G z)) x r‖ ^ 2 ∂volume))
        (𝓝[>] (0 : ℝ))} ∪
      {x ∈ Ω | Filter.limsup (fun r => ENNReal.ofReal
        ‖ballAverage volume (fun z => gradientMatrix (G z)) x r‖)
        (𝓝[>] (0 : ℝ)) = ⊤} := by
  by_cases hn' : 3 ≤ n
  · exact hmin.singularSet_eq_liminf_excess_union_limsup_average hn' hF hΩ
  have hn₂ : n = 2 := by omega
  subst n
  ext x
  constructor
  · intro hx
    exact (hx.2 (hmin.mem_regularSet_planar hF hΩ hx.1)).elim
  · intro hx
    have hxΩ : x ∈ Ω := hx.elim And.left And.left
    obtain ⟨he, hm⟩ :=
      all_radii_limits_of_mem_regularSet hmin.1 (hmin.mem_regularSet_planar hF hΩ hxΩ)
    exact (hx.elim (fun h => h.2.ne' he) (fun h => hm h.2)).elim

end FatSingularSets
