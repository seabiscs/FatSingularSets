module

public import FatSingularSets.GehringGradient
public import FatSingularSets.GehringImprovement
public import FatSingularSets.GehringTail

@[expose] public section

/-!
# Gehring self-improvement for normalized reverse Hölder inequalities
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

/-- Scalar Gehring self-improvement on a ball with a uniform exponent. -/
theorem exists_integrableOn_rpow_add_of_normalized_reverseHolder {n : ℕ}
    {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧
      ∀ {g : Euclidean n → ℝ} {x : Euclidean n} {R : ℝ},
        0 < R → Measurable g → (∀ y, 0 ≤ g y) →
        IntegrableOn g (ball x R) → IntegrableOn (fun y => g y ^ p) (ball x R) →
        HasNormalizedReverseHolderOnBall g x R p K →
        IntegrableOn (fun y => g y ^ (p + δ)) (ball x (R / 2)) := by
  obtain ⟨δ, hδ, hδ₁, h⟩ :=
    exists_integrableOn_rpow_add_of_reverseHolder_volume_tail (n := n) hp hK
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro g x R hR hg hg₀ hg1 hgp hRH
  refine h hR hg hg₀ hg1 hgp ?_
  intro a b ha hab hb t ht hthreshold
  exact volume_reverseHolder_tail hg hg₀ hp hK hg1 hgp hRH
    (show 0 < a by linarith) hab hb ht hthreshold

/-- The Gehring gain for the Hessian norm yields a higher Sobolev exponent
for the weak gradient on the ball of half the radius. -/
theorem exists_hasW1pGradient_of_reverseHolder_norm_power {n : ℕ} (hn : 2 < n)
    {q K : ℝ} (hq : 0 < q) (hq₂ : q < 2) (hK : 1 ≤ K) :
    ∃ p : ℝ, 2 < p ∧ p ≤ n ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [FiniteDimensional ℝ Y] {x : Euclidean n} {r : ℝ}
        {f : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y},
        0 < r → HasW1pGradient 2 (ball x r) f D →
        HasNormalizedReverseHolderOnBall (fun y => ‖D y‖ ^ q) x r (2 / q) K →
        HasW1pGradient (ENNReal.ofReal p) (ball x (r / 2)) f D := by
  have hp : 1 < 2 / q := (lt_div_iff₀ hq).mpr (by simpa using hq₂)
  obtain ⟨δ, hδ, _, hscalar⟩ := exists_integrableOn_rpow_add_of_normalized_reverseHolder
    (n := n) hp hK
  exact exists_hasW1pGradient_of_scalar_reverseHolder hn hq hq₂ hδ hscalar

set_option synthInstance.maxHeartbeats 100000 in
/-- A normalized reverse Hölder inequality for the weak Hessian gives a
uniform second-order Sobolev exponent above two on the smaller ball. -/
theorem exists_memW2p_of_reverseHolder_norm_power {n : ℕ} (hn : 2 < n)
    {q K : ℝ} (hq : 0 < q) (hq₂ : q < 2) (hK : 1 ≤ K) :
    ∃ p : ℝ, 2 < p ∧ p ≤ n ∧
      ∀ {N : ℕ} {x : Euclidean n} {r : ℝ}
        {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
        {D : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)},
        0 < r → HasW1pGradient 2 (ball x r) u G → HasW1pGradient 2 (ball x r) G D →
        HasNormalizedReverseHolderOnBall (fun y => ‖D y‖ ^ q) x r (2 / q) K →
        MemW2p (ENNReal.ofReal p) (ball x (r / 2)) u := by
  obtain ⟨p, hp, hpn, hgrad⟩ := exists_hasW1pGradient_of_reverseHolder_norm_power hn hq hq₂ hK
  let s := (n : ℝ) * 2 / ((n : ℝ) - 2)
  let p' := min p s
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hs : 2 < s := (lt_div_iff₀ (sub_pos.mpr hn')).mpr (by ring_nf; linarith)
  refine ⟨p', lt_min hp hs, (min_le_left _ _).trans hpn, ?_⟩
  intro N x r u G D hr hu hG hRH
  let : NeZero n := ⟨by omega⟩
  let B := ball x (r / 2)
  let : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hsub : B ⊆ ball x r := ball_subset_ball (by linarith)
  have hu' : HasW1pGradient 2 B u G :=
    ⟨hu.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      hu.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), hu.2.2.mono hsub⟩
  have hG' : HasW1pGradient 2 B G D :=
    ⟨hG.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      hG.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), hG.2.2.mono hsub⟩
  exact memW2p_of_hessian_memLp_on_ball hn (by positivity : 0 < r / 2) hu' hG'
    (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    ((hgrad hr hG hRH).2.1.mono_exponent (ENNReal.ofReal_le_ofReal (min_le_left _ _)))

end FatSingularSets
