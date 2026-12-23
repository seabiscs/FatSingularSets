module

public import FatSingularSets.ReverseHolder
public import FatSingularSets.ExcessIteration

@[expose] public section

/-!
# Raising the Sobolev exponent of a weak gradient
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

/-- On a Euclidean ball, a Sobolev map at exponent two whose derivative has higher
integrability is Sobolev at the improved exponent up to the Sobolev conjugate of two. -/
theorem HasW1pGradient.of_integrable_norm_rpow_derivative {n : ℕ} (hn : 2 < n)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] {x : Euclidean n} {r : ℝ} (hr : 0 < r)
    {f : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y}
    (hf : HasW1pGradient 2 (ball x r) f D)
    {p : ℝ} (hp : 0 < p) (hpn : p ≤ (n : ℝ) * 2 / ((n : ℝ) - 2))
    (hD : IntegrableOn (fun y => ‖D y‖ ^ p) (ball x r)) :
    HasW1pGradient (ENNReal.ofReal p) (ball x r) f D := by
  let : NeZero n := ⟨by omega⟩
  let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hf' : HasW1pGradient (ENNReal.ofReal 2) (ball x r) f D := by simpa using hf
  have hD' := integrable_norm_rpow_iff hf.2.1.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hD'
  exact ⟨(hf'.memLp_sobolev_conjugate_on_ball (by norm_num) hn' hr).mono_exponent
    (ENNReal.ofReal_le_ofReal hpn), hD'.mp hD, hf.2.2⟩

/-- The Gehring gain for the qth power of a derivative norm becomes a
uniform exponent between two and the ambient dimension for the weak gradient. -/
theorem exists_hasW1pGradient_of_integrable_rpow_norm_power {n : ℕ} (hn : 2 < n)
    {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    ∃ p : ℝ, 2 < p ∧ p ≤ n ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [FiniteDimensional ℝ Y] {x : Euclidean n} {r : ℝ}
        {f : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y},
        0 < r → HasW1pGradient 2 (ball x r) f D →
        IntegrableOn (fun y => (‖D y‖ ^ q) ^ (2 / q + δ)) (ball x r) →
        HasW1pGradient (ENNReal.ofReal p) (ball x r) f D := by
  let Q := 2 + q * δ
  let pstar := (n : ℝ) * 2 / ((n : ℝ) - 2)
  let p := min Q (min (n : ℝ) pstar)
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hQ : 2 < Q := lt_add_of_pos_right _ (mul_pos hq hδ)
  have hpstar : 2 < pstar := by
    exact (lt_div_iff₀ (sub_pos.mpr hn')).mpr (by ring_nf; linarith)
  have hp : 2 < p := lt_min hQ (lt_min hn' hpstar)
  have hpn : p ≤ (n : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hps : p ≤ pstar := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨p, hp, hpn, ?_⟩
  intro Y _ _ _ _ x r f D hr hf hD
  let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hpow (y : Euclidean n) : (‖D y‖ ^ q) ^ (2 / q + δ) = ‖D y‖ ^ Q := by
    rw [← Real.rpow_mul (norm_nonneg _), show q * (2 / q + δ) = Q by dsimp [Q]; field_simp [hq.ne']]
  simp_rw [hpow] at hD
  have hp₀ : 0 < p := by linarith
  have hDQ : IntegrableOn (fun y => ‖D y‖ ^ p) (ball x r) :=
    integrable_norm_rpow_of_le hf.2.1.aestronglyMeasurable
      hp₀.le (by linarith) (min_le_left Q _) hD
  exact hf.of_integrable_norm_rpow_derivative hn hr hp₀ hps hDQ

/-- The normalized estimate on the norm of the actual weak derivative.
The doubled ball specifies where the lower-power average is taken. -/
def HasNormalizedReverseHolderOnBall {n : ℕ} (g : Euclidean n → ℝ)
    (x : Euclidean n) (R p K : ℝ) : Prop :=
  ∀ y : Euclidean n, ∀ {r : ℝ}, 0 < r → ball y (2 * r) ⊆ ball x R →
    (ballAverage volume (fun z => g z ^ p) y r) ^ (1 / p) ≤
      K * ballAverage volume g y (2 * r)

/-- Transfer scalar Gehring improvement to the weak gradient, using a
nonnegative measurable representative of the lower power of its norm. -/
theorem exists_hasW1pGradient_of_scalar_reverseHolder {n : ℕ} (hn : 2 < n)
    {q K δ : ℝ} (hq : 0 < q) (hq₂ : q < 2) (hδ : 0 < δ)
    (hscalar : ∀ {g : Euclidean n → ℝ} {x : Euclidean n} {R : ℝ},
      0 < R → Measurable g → (∀ z, 0 ≤ g z) →
      IntegrableOn g (ball x R) → IntegrableOn (fun y => g y ^ (2 / q)) (ball x R) →
      HasNormalizedReverseHolderOnBall g x R (2 / q) K →
      IntegrableOn (fun y => g y ^ (2 / q + δ)) (ball x (R / 2))) :
    ∃ p : ℝ, 2 < p ∧ p ≤ n ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [FiniteDimensional ℝ Y] {x : Euclidean n} {r : ℝ}
        {f : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y},
        0 < r → HasW1pGradient 2 (ball x r) f D →
        HasNormalizedReverseHolderOnBall (fun y => ‖D y‖ ^ q) x r (2 / q) K →
        HasW1pGradient (ENNReal.ofReal p) (ball x (r / 2)) f D := by
  obtain ⟨p, hp, hpn, hup⟩ := exists_hasW1pGradient_of_integrable_rpow_norm_power hn hq hδ
  refine ⟨p, hp, hpn, ?_⟩
  intro Y _ _ _ _ x r f D hr hf hRH
  let B := ball x r
  let B' := ball x (r / 2)
  let μ : Measure (Euclidean n) := volume.restrict B
  let v (z : Euclidean n) := ‖D z‖ ^ q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hvmeas : AEMeasurable v μ :=
    hf.2.1.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const
  let g (z : Euclidean n) := max 0 (hvmeas.mk v z)
  have hg : Measurable g := measurable_const.max hvmeas.measurable_mk
  have hg₀ (z : Euclidean n) : 0 ≤ g z := le_max_left _ _
  have hv₀ (z : Euclidean n) : 0 ≤ v z := Real.rpow_nonneg (norm_nonneg _) _
  have hgv : g =ᵐ[μ] v := by
    filter_upwards [hvmeas.ae_eq_mk] with z hz
    change max 0 (hvmeas.mk v z) = v z
    rw [← hz, max_eq_right (hv₀ z)]
  have hv1 : IntegrableOn v B :=
    integrable_norm_rpow_of_le hf.2.1.aestronglyMeasurable hq.le (by norm_num) hq₂.le
      (by simpa only [Real.rpow_two] using hf.2.1.integrable_norm_pow (p := 2) (by decide))
  have hvpow (z : Euclidean n) : v z ^ (2 / q) = ‖D z‖ ^ (2 : ℕ) := by
    change (‖D z‖ ^ q) ^ (2 / q) = _
    rw [← Real.rpow_mul (norm_nonneg _), show q * (2 / q) = 2 by field_simp [hq.ne'],
      Real.rpow_two]
  have hv2 : IntegrableOn (fun z => v z ^ (2 / q)) B := by
    rw [show (fun z => v z ^ (2 / q)) = (fun z => ‖D z‖ ^ (2 : ℕ)) from funext hvpow]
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
  have hgain := hscalar hr hg hg₀ (hv1.congr hgv.symm) (hv2.congr (hgvpow _).symm) hgRH
  have hsub : B' ⊆ B := ball_subset_ball (by linarith)
  have hgain' : IntegrableOn (fun z => v z ^ (2 / q + δ)) B' :=
    hgain.congr ((hgvpow _).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hf' : HasW1pGradient 2 B' f D :=
    ⟨hf.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      hf.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), hf.2.2.mono hsub⟩
  exact hup (by positivity : 0 < r / 2) hf' hgain'

end FatSingularSets
