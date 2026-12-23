module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Truncation estimates for Gehring self-improvement
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace FatSingularSets

variable {X : Type*} [MeasurableSpace X]

private theorem measurable_tailMeasure (μ : Measure X) (f : X → ℝ) :
    Measurable (fun t : ℝ => μ {x | t < f x}) := by
  apply Antitone.measurable
  intro t s hts
  exact measure_mono fun _ hx => hts.trans_lt hx

/-- Layer-cake integration of the tail estimate up to the truncation level.
The two measures allow the powers of the function to be incorporated as
densities in the application. -/
theorem lintegral_truncated_rpow_le_of_tail
    (μ ν : Measure X) {g : X → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {p δ t₀ T C k : ℝ} (hp : 1 < p) (hδ : 0 < δ) (ht₀ : 0 < t₀) (hk : 1 ≤ k)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (htail : ∀ t ≥ t₀, μ {x | t < g x} ≤
      ENNReal.ofReal (C * t ^ (p - 1)) * ν {x | t < k * g x}) :
    (∫⁻ x, ENNReal.ofReal (min (g x) T ^ δ) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (min (min (g x) T) t₀ ^ δ) ∂μ) +
        ENNReal.ofReal (C * δ / (p + δ - 1)) *
          ∫⁻ x, ENNReal.ofReal (min (k * g x) T ^ (p + δ - 1)) ∂ν := by
  let f (x : X) := min (g x) T
  let l (x : X) := min (f x) t₀
  let j (x : X) := min (k * g x) T
  let e := p + δ - 1
  have he : 0 < e := by dsimp [e]; linarith
  have hmf : Measurable f := hg.min measurable_const
  have hml : Measurable l := hmf.min measurable_const
  have hmj : Measurable j := (measurable_const.mul hg).min measurable_const
  have hf₀ (x : X) : 0 ≤ f x := le_min (hg₀ x) hT
  have hl₀ (x : X) : 0 ≤ l x := le_min (hf₀ x) ht₀.le
  have hj₀ (x : X) : 0 ≤ j x := le_min (mul_nonneg (by linarith : 0 ≤ k) (hg₀ x)) hT
  let F (t : ℝ) := μ {x | t < f x} * ENNReal.ofReal (t ^ (δ - 1))
  let L (t : ℝ) := μ {x | t < l x} * ENNReal.ofReal (t ^ (δ - 1))
  let J (t : ℝ) := ν {x | t < j x} * ENNReal.ofReal (t ^ (e - 1))
  have hmfL : Measurable L := (measurable_tailMeasure μ l).mul
    ((measurable_id.pow measurable_const).ennreal_ofReal)
  have hc : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), F t ≤ L t + ENNReal.ofReal C * J t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := ht
    by_cases hlt : t < t₀
    · have hset : {x | t < l x} = {x | t < f x} := by
        ext x
        simp [l, hlt]
      rw [show F t = L t by simp only [F, L, hset]]
      exact le_add_right le_rfl
    · by_cases htT : t < T
      · have hf : {x | t < f x} = {x | t < g x} := by
          ext x; simp [f, htT]
        have hj : {x | t < j x} = {x | t < k * g x} := by
          ext x; simp [j, htT]
        calc
          F t ≤ (ENNReal.ofReal (C * t ^ (p - 1)) * ν {x | t < k * g x}) *
              ENNReal.ofReal (t ^ (δ - 1)) := by
            unfold F
            rw [hf]
            gcongr
            exact htail t (le_of_not_gt hlt)
          _ = ENNReal.ofReal C * J t := by
            rw [ENNReal.ofReal_mul hC]
            unfold J
            rw [hj, ← show (p - 1) + (δ - 1) = e - 1 by dsimp [e]; ring,
              Real.rpow_add htpos, ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le _)]
            ac_rfl
          _ ≤ _ := le_add_left le_rfl
      · have hf : {x | t < f x} = ∅ := by
          ext x; simp [f, htT]
        simp only [F, hf, measure_empty, zero_mul, zero_le]
  have hi : (∫⁻ t in Ioi (0 : ℝ), F t) ≤
      (∫⁻ t in Ioi (0 : ℝ), L t) + ENNReal.ofReal C * ∫⁻ t in Ioi (0 : ℝ), J t := by
    have hh := lintegral_mono_ae hc
    rw [lintegral_add_left hmfL, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
    exact hh
  have hfEq := lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hf₀)
    hmf.aemeasurable hδ
  have hlEq := lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hl₀)
    hml.aemeasurable hδ
  have hjEq := lintegral_rpow_eq_lintegral_meas_lt_mul ν (Eventually.of_forall hj₀)
    hmj.aemeasurable he
  change (∫⁻ x, ENNReal.ofReal (f x ^ δ) ∂μ) ≤
    (∫⁻ x, ENNReal.ofReal (l x ^ δ) ∂μ) + ENNReal.ofReal (C * δ / e) *
      ∫⁻ x, ENNReal.ofReal (j x ^ e) ∂ν
  rw [hfEq, hlEq, hjEq]
  change ENNReal.ofReal δ * (∫⁻ t in Ioi (0 : ℝ), F t) ≤
    ENNReal.ofReal δ * (∫⁻ t in Ioi (0 : ℝ), L t) +
      ENNReal.ofReal (C * δ / e) * (ENNReal.ofReal e * ∫⁻ t in Ioi (0 : ℝ), J t)
  calc
    _ ≤ ENNReal.ofReal δ *
        ((∫⁻ t in Ioi (0 : ℝ), L t) + ENNReal.ofReal C * ∫⁻ t in Ioi (0 : ℝ), J t) :=
      by gcongr
    _ = _ := by
      have hce : ENNReal.ofReal (C * δ / e) * ENNReal.ofReal e =
          ENNReal.ofReal (C * δ) := by
        rw [ENNReal.ofReal_div_of_pos he,
          ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr he) ENNReal.ofReal_ne_top]
      simp only [mul_add, ← mul_assoc, hce, ENNReal.ofReal_mul hC]
      ac_rfl

private theorem weighted_truncation_le {z p δ T k : ℝ} (hz : 0 ≤ z)
    (hp : 1 < p) (hδ : 0 < δ) (hT : 0 ≤ T) (hk : 1 ≤ k) :
    z * min (k * z) T ^ (p + δ - 1) ≤
      k ^ (p + δ - 1) * (z ^ p * min z T ^ δ) := by
  let e := p + δ - 1
  let m := min z T
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hm : 0 ≤ m := le_min hz hT
  have hmin : min (k * z) T ≤ k * m := by
    rcases le_total z T with h | h
    · exact (min_le_left _ _).trans (by rw [show m = z from min_eq_left h])
    · have h' : m = T := min_eq_right h
      rw [h']
      exact (min_le_right _ _).trans (le_mul_of_one_le_left hT hk)
  change z * min (k * z) T ^ e ≤ k ^ e * (z ^ p * m ^ δ)
  rcases hz.eq_or_lt with hzero | hz'
  · rw [← hzero, zero_mul, Real.zero_rpow (by linarith : p ≠ 0), zero_mul, mul_zero]
  · have hzp : z * z ^ (p - 1) = z ^ p := by
      calc
        _ = z ^ (1 : ℝ) * z ^ (p - 1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hz']; congr 1; ring
    calc
      _ ≤ z * (k * m) ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min (mul_nonneg hk₀ hz) hT) hmin he) hz
      _ = k ^ e * (z * m ^ (p - 1) * m ^ δ) := by
        rw [Real.mul_rpow hk₀ hm,
          show e = p - 1 + δ by dsimp [e]; ring, Real.rpow_add' hm (by linarith)]
        ring
      _ ≤ _ := by
        rw [← hzp]
        gcongr
        exact min_le_left _ _

/-- The Gehring truncation estimate on the inner and outer regions of the tail bound. -/
theorem integral_truncated_rpow_le_of_tail
    (μ : Measure X) {U V : Set X} (hUV : U ⊆ V)
    {g : X → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {p δ t₀ T C k : ℝ} (hp : 1 < p) (hδ : 0 < δ) (ht₀ : 0 < t₀) (hk : 1 ≤ k)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hg₁ : IntegrableOn g V μ) (hgp : IntegrableOn (fun x => g x ^ p) V μ)
    (htail : ∀ t ≥ t₀, (∫ x in U ∩ {x | t < g x}, g x ^ p ∂μ) ≤
      C * t ^ (p - 1) * (∫ x in V ∩ {x | t / k < g x}, g x ∂μ)) :
    (∫ x in U, g x ^ p * min (g x) T ^ δ ∂μ) ≤
      t₀ ^ δ * (∫ x in U, g x ^ p ∂μ) +
        (C * δ * k ^ (p + δ - 1) / (p + δ - 1)) *
          ∫ x in V, g x ^ p * min (g x) T ^ δ ∂μ := by
  let e := p + δ - 1
  have he : 0 < e := by dsimp [e]; linarith
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  let q (x : X) := g x ^ p
  let f (x : X) := min (g x) T
  let l (x : X) := min (f x) t₀
  let j (x : X) := min (k * g x) T
  let μp := (μ.restrict U).withDensity (fun x => ENNReal.ofReal (q x))
  let μ₁ := (μ.restrict V).withDensity (fun x => ENNReal.ofReal (g x))
  have hq : Measurable q := hg.pow measurable_const
  have hf : Measurable f := hg.min measurable_const
  have hl : Measurable l := hf.min measurable_const
  have hj : Measurable j := (measurable_const.mul hg).min measurable_const
  have hq₀ (x : X) : 0 ≤ q x := Real.rpow_nonneg (hg₀ x) _
  have hf₀ (x : X) : 0 ≤ f x := le_min (hg₀ x) hT
  have ht (t : ℝ) (ht : t₀ ≤ t) : μp {x | t < g x} ≤
      ENNReal.ofReal (C * t ^ (p - 1)) * μ₁ {x | t < k * g x} := by
    have hset : {x | t < k * g x} = {x | t / k < g x} := by
      ext x
      change (t < k * g x) ↔ (t / k < g x)
      rw [div_lt_iff₀ (zero_lt_one.trans_le hk)]
      rw [mul_comm (g x)]
    have hmt : MeasurableSet {x | t < g x} := measurableSet_lt measurable_const hg
    have hmt' : MeasurableSet {x | t / k < g x} := measurableSet_lt measurable_const hg
    dsimp only [μp, μ₁]
    rw [hset, withDensity_apply _ hmt, withDensity_apply _ hmt',
      Measure.restrict_restrict hmt, Measure.restrict_restrict hmt',
      inter_comm _ U, inter_comm _ V,
      ← ofReal_integral_eq_lintegral_ofReal (hgp.mono_set (inter_subset_left.trans hUV))
        (Eventually.of_forall hq₀),
      ← ofReal_integral_eq_lintegral_ofReal (hg₁.mono_set inter_subset_left)
        (Eventually.of_forall hg₀),
      ← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (ht₀.le.trans ht) _))]
    exact ENNReal.ofReal_le_ofReal (htail t ht)
  have hc := lintegral_truncated_rpow_le_of_tail μp μ₁ hg hg₀ hp hδ ht₀ hk hT hC ht
  change (∫⁻ x, ENNReal.ofReal (f x ^ δ) ∂μp) ≤
    (∫⁻ x, ENNReal.ofReal (l x ^ δ) ∂μp) +
      ENNReal.ofReal (C * δ / e) * ∫⁻ x, ENNReal.ofReal (j x ^ e) ∂μ₁ at hc
  rw [lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal
      (hf.pow measurable_const).ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal
      (hl.pow measurable_const).ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal
      (hj.pow measurable_const).ennreal_ofReal] at hc
  have hsmall : (∫⁻ x in U, ENNReal.ofReal (q x) * ENNReal.ofReal (l x ^ δ) ∂μ) ≤
      ENNReal.ofReal (t₀ ^ δ) * ∫⁻ x in U, ENNReal.ofReal (q x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (q x) * ENNReal.ofReal (l x ^ δ) ≤
      ENNReal.ofReal (t₀ ^ δ) * ENNReal.ofReal (q x)
    rw [mul_comm (ENNReal.ofReal (q x))]
    have hpw : ENNReal.ofReal (l x ^ δ) ≤ ENNReal.ofReal (t₀ ^ δ) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (hf₀ x) ht₀.le) (min_le_right _ _) hδ.le)
    gcongr
  have hlarge : (∫⁻ x in V, ENNReal.ofReal (g x) * ENNReal.ofReal (j x ^ e) ∂μ) ≤
      ENNReal.ofReal (k ^ e) * ∫⁻ x in V, ENNReal.ofReal (q x * f x ^ δ) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (g x) * ENNReal.ofReal (j x ^ e) ≤
      ENNReal.ofReal (k ^ e) * ENNReal.ofReal (q x * f x ^ δ)
    rw [← ENNReal.ofReal_mul (hg₀ x), ← ENNReal.ofReal_mul (by positivity : 0 ≤ k ^ e)]
    exact ENNReal.ofReal_le_ofReal (weighted_truncation_le (hg₀ x) hp hδ hT hk)
  have hfinal : (∫⁻ x in U, ENNReal.ofReal (q x * f x ^ δ) ∂μ) ≤
      ENNReal.ofReal (t₀ ^ δ) * (∫⁻ x in U, ENNReal.ofReal (q x) ∂μ) +
        ENNReal.ofReal (C * δ * k ^ e / e) *
          ∫⁻ x in V, ENNReal.ofReal (q x * f x ^ δ) ∂μ := by
    have hfprod (x : X) : ENNReal.ofReal (q x) * ENNReal.ofReal (f x ^ δ) =
        ENNReal.ofReal (q x * f x ^ δ) := (ENNReal.ofReal_mul (hq₀ x)).symm
    simp only [Pi.mul_apply, hfprod] at hc
    have hhigh : ENNReal.ofReal (C * δ / e) *
        (∫⁻ x in V, ENNReal.ofReal (g x) * ENNReal.ofReal (j x ^ e) ∂μ) ≤
        ENNReal.ofReal (C * δ / e) * (ENNReal.ofReal (k ^ e) *
          ∫⁻ x in V, ENNReal.ofReal (q x * f x ^ δ) ∂μ) := by
      gcongr
    refine hc.trans ((add_le_add hsmall hhigh).trans_eq ?_)
    have hcoeff : (C * δ / e) * k ^ e = C * δ * k ^ e / e := by ring
    rw [← mul_assoc (ENNReal.ofReal (C * δ / e)), ← ENNReal.ofReal_mul
      (by positivity : 0 ≤ C * δ / e), hcoeff]
  have hqp : (∫⁻ x in U, ENNReal.ofReal (q x) ∂μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hgp.mono_set hUV) (Eventually.of_forall hq₀)]
    exact ENNReal.ofReal_ne_top
  have hqpV : (∫⁻ x in V, ENNReal.ofReal (q x) ∂μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgp (Eventually.of_forall hq₀)]
    exact ENNReal.ofReal_ne_top
  have hfp : (∫⁻ x in V, ENNReal.ofReal (q x * f x ^ δ) ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqpV)
    rw [← lintegral_const_mul' (ENNReal.ofReal (T ^ δ)) _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (q x * f x ^ δ) ≤
      ENNReal.ofReal (T ^ δ) * ENNReal.ofReal (q x)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT _), mul_comm (T ^ δ)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hf₀ x) (min_le_right _ _) hδ.le) (hq₀ x))
  have hleft : ENNReal.ofReal (t₀ ^ δ) * (∫⁻ x in U, ENNReal.ofReal (q x) ∂μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqp
  have hright : ENNReal.ofReal (C * δ * k ^ e / e) *
      (∫⁻ x in V, ENNReal.ofReal (q x * f x ^ δ) ∂μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfp
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hleft, hright⟩) hfinal
  rw [ENNReal.toReal_add hleft hright,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht₀.le _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ C * δ * k ^ e / e)] at hreal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
    mul_nonneg (hq₀ x) (Real.rpow_nonneg (hf₀ x) _))
      (hq.mul (hf.pow measurable_const)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hq₀) hq.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
      mul_nonneg (hq₀ x) (Real.rpow_nonneg (hf₀ x) _))
      (hq.mul (hf.pow measurable_const)).aestronglyMeasurable]
  exact hreal

/-- Each finite truncation is integrable when the original power is integrable. -/
theorem integrableOn_truncated_rpow (μ : Measure X) {U : Set X} {g : X → ℝ}
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {p δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hgp : IntegrableOn (fun x => g x ^ p) U μ) :
    IntegrableOn (fun x => g x ^ p * min (g x) T ^ δ) U μ := by
  apply Integrable.mono' (hgp.mul_const (T ^ δ))
    (((hg.pow measurable_const).mul ((hg.min measurable_const).pow measurable_const)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  have hp₀ : 0 ≤ g x ^ p := Real.rpow_nonneg (hg₀ x) _
  have hm : 0 ≤ min (g x) T := le_min (hg₀ x) hT
  change ‖g x ^ p * min (g x) T ^ δ‖ ≤ g x ^ p * T ^ δ
  rw [Real.norm_of_nonneg (mul_nonneg hp₀ (Real.rpow_nonneg hm _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm (min_le_right _ _) hδ) hp₀

/-- A uniform real-integral bound on all truncations implies integrability at
the improved exponent, by monotone convergence. -/
theorem integrableOn_rpow_add_of_truncations (μ : Measure X) {U : Set X} {g : X → ℝ}
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {p δ A : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (hgp : IntegrableOn (fun x => g x ^ p) U μ)
    (hbound : ∀ T ≥ 0, (∫ x in U, g x ^ p * min (g x) T ^ δ ∂μ) ≤ A) :
    IntegrableOn (fun x => g x ^ (p + δ)) U μ := by
  let F (k : ℕ) (x : X) := ENNReal.ofReal (g x ^ p * min (g x) (k : ℝ) ^ δ)
  have hmf (k : ℕ) : Measurable (F k) :=
    ((hg.pow measurable_const).mul ((hg.min measurable_const).pow measurable_const)).ennreal_ofReal
  have hF (x : X) (k : ℕ) : 0 ≤ g x ^ p * min (g x) (k : ℝ) ^ δ :=
    mul_nonneg (Real.rpow_nonneg (hg₀ x) _) (Real.rpow_nonneg (le_min (hg₀ x) (Nat.cast_nonneg _)) _)
  have hpoint (x : X) (t : ℝ) (ht : 0 ≤ t) :
      g x ^ p * min (g x) t ^ δ ≤ g x ^ (p + δ) := by
    rw [Real.rpow_add' (hg₀ x) (by linarith : p + δ ≠ 0)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_min (hg₀ x) ht) (min_le_left _ _) hδ.le) (Real.rpow_nonneg (hg₀ x) _)
  have hmono : Monotone F := by
    intro k j hkj x
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_min (hg₀ x) (Nat.cast_nonneg _))
        (min_le_min_left _ (Nat.cast_le.mpr hkj)) hδ.le) (Real.rpow_nonneg (hg₀ x) _))
  have hs : ∀ x, ENNReal.ofReal (g x ^ (p + δ)) = ⨆ k : ℕ, F k x := by
    intro x
    have hu : ∀ k, F k x ≤ ENNReal.ofReal (g x ^ (p + δ)) :=
      fun k => ENNReal.ofReal_le_ofReal (hpoint x k (Nat.cast_nonneg _))
    refine le_antisymm ?_ (iSup_le hu)
    obtain ⟨k, hk⟩ := exists_nat_ge (g x)
    refine (le_of_eq ?_).trans (le_iSup (fun k : ℕ => F k x) k)
    change ENNReal.ofReal (g x ^ (p + δ)) = ENNReal.ofReal (g x ^ p * min (g x) (k : ℝ) ^ δ)
    rw [min_eq_left hk, Real.rpow_add' (hg₀ x) (by linarith : p + δ ≠ 0)]
  have htrunc (k : ℕ) : (∫⁻ x in U, F k x ∂μ) ≤ ENNReal.ofReal A := by
    have h := integrableOn_truncated_rpow μ hg hg₀ hδ.le (Nat.cast_nonneg k) hgp
    rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun x => hF x k)]
    exact ENNReal.ofReal_le_ofReal (hbound k (Nat.cast_nonneg _))
  have hlim : (∫⁻ x in U, ENNReal.ofReal (g x ^ (p + δ)) ∂μ) ≤ ENNReal.ofReal A := by
    simp_rw [hs]
    rw [lintegral_iSup hmf hmono]
    exact iSup_le htrunc
  refine ⟨(hg.pow measurable_const).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact (lintegral_congr (fun x => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg₀ x) _)])).trans_lt
    (hlim.trans_lt ENNReal.ofReal_lt_top)

end FatSingularSets
