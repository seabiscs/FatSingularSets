module

public import FatSingularSets.BallPoincare

@[expose] public section

/-! # Normalizing shifted power estimates -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

private theorem integral_norm_rpow_eq {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {f : X → Y} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    (∫ y, ‖f y‖ ^ p ∂μ) = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
    ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hf.norm)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow hp hf, ← ENNReal.toReal_rpow]

private theorem sobolev_normalization {n : ℕ} (hn : 2 < n) {r v : ℝ}
    (hr : 0 < r) (hv : 0 < v) :
    let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
    let V := r ^ (n : ℝ) * v
    r⁻¹ ^ s * V ^ (s / 2) = v ^ (s / 2 - 1) * V := by
  intro s V
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hexp : -(s : ℝ) + (n : ℝ) * (s / 2) = n := by
    dsimp [s]
    field_simp [sub_ne_zero.mpr hn'.ne']
    ring
  dsimp only [V]
  calc
    _ = r ^ (n : ℝ) * v ^ (s / 2) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hv.le, ← Real.rpow_mul hr.le,
        Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← mul_assoc, ← Real.rpow_add hr, hexp]
    _ = v ^ (s / 2 - 1) * (r ^ (n : ℝ) * v) := by
      have h : v ^ (s / 2) = v ^ (s / 2 - 1) * v := by
        calc
          _ = v ^ ((s / 2 - 1) + 1) := by rw [sub_add_cancel]
          _ = _ := by rw [Real.rpow_add hv, Real.rpow_one]
      rw [h]
      ring

/-- At the Sobolev conjugate of two, a relative Lebesgue-norm estimate on
the half-ball gives the normalized higher-power bound. -/
theorem exists_normalized_interior_power_of_eLpNorm {n : ℕ} (hn : 2 < n)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    ∃ C' ≥ (0 : ℝ), ∀ {Y : Type*} [NormedAddCommGroup Y]
      {f : Euclidean n → Y} {x : Euclidean n} {r : ℝ}, 0 < r →
      MemLp f 2 (volume.restrict (ball x r)) →
      (let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
       eLpNorm f (ENNReal.ofReal s) (volume.restrict (ball x ((1 / 2) * r))) ≤
        C * ENNReal.ofReal (((1 / 2 : ℝ) * r)⁻¹) * eLpNorm f 2 (volume.restrict (ball x r))) →
      let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
      let V := (volume : Measure (Euclidean n)).real (ball x r)
      IntegrableOn (fun y => ‖f y‖ ^ s) (ball x ((1 / 2) * r)) ∧
        (∫ y in ball x ((1 / 2) * r), ‖f y‖ ^ s) ≤
          C' * V * ((V⁻¹ * ∫ z in ball x r, ‖f z‖ ^ 2) ^ (1 / 2 : ℝ)) ^ s := by
  let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
  let v := (volume : Measure (Euclidean n)).real (ball 0 1)
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hs : 2 < s := (lt_div_iff₀ (sub_pos.mpr hn')).mpr (by ring_nf; linarith)
  have hs₀ : 0 < s := by linarith
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  let C' := (2 * C.toReal) ^ s * v ^ (s / 2 - 1)
  refine ⟨C', by positivity, ?_⟩
  intro Y _ f x r hr hf hnorm
  let r' := (1 / 2 : ℝ) * r
  let B := ball x r
  let B' := ball x r'
  let V := (volume : Measure (Euclidean n)).real B
  let J := ∫ z in B, ‖f z‖ ^ (2 : ℕ)
  let E := (V⁻¹ * J) ^ (1 / 2 : ℝ)
  have hr' : 0 < r' := by positivity
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_ne_top
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hfs : MemLp f (ENNReal.ofReal s) (volume.restrict B') :=
    hnorm.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top) hf.eLpNorm_lt_top)
  refine ⟨?_, ?_⟩
  · have h := hfs.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hs₀) ENNReal.ofReal_ne_top
    change Integrable (fun y => ‖f y‖ ^ s) ((volume : Measure (Euclidean n)).restrict B')
    simpa only [ENNReal.toReal_ofReal hs₀.le] using h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hf.eLpNorm_ne_top) hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hr'.le)] at hreal
  have hnorm₂ : (eLpNorm f 2 (volume.restrict B)).toReal = J ^ (1 / 2 : ℝ) := by
    have h := integral_norm_rpow_eq (by norm_num : (0 : ℝ) < 2) hf.aestronglyMeasurable
    simp only [ENNReal.ofReal_ofNat, Real.rpow_two] at h
    change J = _ at h
    rw [← Real.sqrt_eq_rpow, h, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hroot : J ^ (1 / 2 : ℝ) = V ^ (1 / 2 : ℝ) * E := by
    dsimp only [E]
    rw [← Real.mul_rpow hV.le (mul_nonneg (inv_nonneg.mpr hV.le) hJ), ← mul_assoc,
      mul_inv_cancel₀ hV.ne', one_mul]
  have hvol : V = r ^ (n : ℝ) * v := by
    have h := congrArg ENNReal.toReal (Measure.addHaar_ball_of_pos volume x hr)
    simpa only [V, B, v, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace_fin, Real.rpow_natCast] using h
  have hscale : r⁻¹ ^ s * V ^ (s / 2) = v ^ (s / 2 - 1) * V := by
    rw [hvol]
    exact sobolev_normalization hn hr hv
  change (∫ y in B', ‖f y‖ ^ s) ≤ C' * V * E ^ s
  rw [integral_norm_rpow_eq hs₀ hfs.aestronglyMeasurable]
  calc
    _ ≤ (C.toReal * (r')⁻¹ * (eLpNorm f 2 (volume.restrict B)).toReal) ^ s :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hreal hs₀.le
    _ = _ := by
      rw [hnorm₂, hroot, show r'⁻¹ = 2 * r⁻¹ by dsimp [r']; ring_nf]
      have hfactor :
          C.toReal * (2 * r⁻¹) * (V ^ (1 / 2 : ℝ) * E) =
            (2 * C.toReal) * (r⁻¹ * V ^ (1 / 2 : ℝ)) * E := by ring
      have hinput : 0 ≤ r⁻¹ * V ^ (1 / 2 : ℝ) := by positivity
      have hout : 0 ≤ 2 * C.toReal := by positivity
      have hE : 0 ≤ E := Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hV.le) hJ) _
      have hpow : (r⁻¹ * V ^ (1 / 2 : ℝ)) ^ s = v ^ (s / 2 - 1) * V := by
        rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (Real.rpow_nonneg hV.le _), ← Real.rpow_mul hV.le,
          show (1 / 2 : ℝ) * s = s / 2 by ring, hscale]
      rw [hfactor, Real.mul_rpow (mul_nonneg hout hinput) hE, Real.mul_rpow hout hinput, hpow]
      dsimp [C']
      ring

end FatSingularSets
