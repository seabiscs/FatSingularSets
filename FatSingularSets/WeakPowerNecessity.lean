module

public import FatSingularSets.CantorNecessity

@[expose] public section

/-!
# Sharpness for weak gradients

The two-sided power bounds need only hold almost everywhere. The proof uses
a representative of the norm of the weak gradient and the Poincaré
inequality for the matrix field.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

/-- The necessity estimate on the Cantor cylinder for a Sobolev field.
A change on a null set puts the scalar norm in the required interval
throughout the distance window, preserving all the integral estimates. -/
theorem sharp_exponent_of_cantor_cylinder_ae_power
    {n : ℕ} (hn : 3 ≤ n) {C : Set (Euclidean 3)}
    (hC : C ⊆ closedBall (0 : Euclidean 3) (2 / 3))
    (hline : C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))))
    {s c α d₀ q : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hα : 0 < α)
    (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ 1) (hq : 1 ≤ q)
    {A : Set (Euclidean n)} (hA : IsCompact A) (hnul : volume A = 0)
    (hpos : 0 < μH[(n - 3 : ℕ) + s] A)
    (hgeom : ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] {F : Euclidean n → Y} {K : Euclidean n → Euclidean n →L[ℝ] Y}
    (hK : HasW1pGradient (ENNReal.ofReal q) (ball 0 2) F K)
    (hpow : ∀ᵐ x ∂volume.restrict (ball (0 : Euclidean n) 2),
      let r := infDist (firstThree hn x) C
      0 < r → r ≤ d₀ → 1 / (c * r ^ α) ≤ ‖F x‖ ∧ ‖F x‖ ≤ c / r ^ α) :
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  let B := ball (0 : Euclidean n) 2
  let r (x : Euclidean n) := infDist (firstThree hn x) C
  let g (x : Euclidean n) := if 0 < r x ∧ r x ≤ d₀ then
    min (c / r x ^ α) (max (1 / (c * r x ^ α)) ‖F x‖) else ‖F x‖
  have heq : g =ᵐ[volume.restrict B] (fun x => ‖F x‖) := by
    filter_upwards [hpow] with x hx
    by_cases hr : 0 < r x ∧ r x ≤ d₀
    · obtain ⟨hl, hu⟩ := hx hr.1 hr.2
      exact (ite_eq_left hr).trans (by rw [max_eq_right hl, min_eq_right hu])
    · exact ite_eq_right hr
  have hb (x : Euclidean n) (_ : x ∈ B) (hr : 0 < r x) (hd : r x ≤ d₀) :
      1 / (c * r x ^ α) ≤ ‖g x‖ ∧ ‖g x‖ ≤ c * r x ^ (-α) := by
    have hc₀ : 0 < c := zero_lt_one.trans_le hc
    have hp : 0 < r x ^ α := Real.rpow_pos_of_pos hr _
    have hlo : 1 / (c * r x ^ α) ≤ c / r x ^ α := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right ((div_le_self zero_le_one hc).trans hc) hp.le
    have hbound : 1 / (c * r x ^ α) ≤ g x ∧ g x ≤ c / r x ^ α := by
      rw [show g x = _ from ite_eq_left (And.intro hr hd)]
      exact ⟨le_min hlo (le_max_left _ _), min_le_left _ _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : 0 ≤ 1 / (c * r x ^ α)).trans hbound.1),
      Real.rpow_neg hr.le, ← div_eq_mul_inv]
    exact hbound
  obtain ⟨P₀, hP₀, hP⟩ := poincare_premise_of_hasW1pGradient (by omega : 0 < n) hq hK
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hf : IntegrableOn (fun x => ‖K x‖ ^ q) B := by
    change Integrable (fun x => ‖K x‖ ^ q) (volume.restrict (ball 0 2))
    simpa only [ENNReal.toReal_ofReal hq₀.le] using hK.2.1.integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr hq₀) ENNReal.ofReal_ne_top
  have hf₀ : 0 ≤ᵐ[volume.restrict B] (fun x => ‖K x‖ ^ q) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (K x)) q
  refine sharp_exponent_of_cantor_cylinder_poincare hn hC hline hs hc hα hd₀ hd₁ hq
    hP₀ hA hnul hpos hgeom (hK.1.norm.ae_eq heq.symm) hf hf₀ hb ?_
  intro y R hr hsub
  obtain ⟨a, ha⟩ := hP y R hr hsub
  have hlocal := heq.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hi : (∫ x in ball y R, ‖g x - ‖a‖‖ ^ q) =
      ∫ x in ball y R, |‖F x‖ - ‖a‖| ^ q := by
    apply integral_congr_ae
    filter_upwards [hlocal] with x hx
    rw [hx, Real.norm_eq_abs]
  have : IsFiniteMeasure (volume.restrict (ball y R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact ⟨‖a‖, hi.le.trans ((integral_norm_oscillation_le_vector_oscillation hq₀.le
    (hK.1.mono_measure (Measure.restrict_mono hsub le_rfl)) a).trans ha)⟩

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- The sharpness assertion of Remark 1.3 for every finite q ≥ 1.
Here G is any representative of the weak gradient of w. No classical
differentiability or regularity away from the cylinder is assumed. -/
theorem cantor_power_necessity_ae {n k m : ℕ} (hn : 3 ≤ n)
    {s R : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    {w : Euclidean n → Euclidean k} {α c d₀ q : ℝ} (hα : 0 < α) (hc : 1 ≤ c)
    (hd₀ : 0 < d₀) (hd₁ : d₀ < 1) (hq : 1 ≤ q)
    (hw : MemW2p (ENNReal.ofReal q) (ball 0 2) w)
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean k}
    (hG : HasWeakFDerivOn (ball 0 2) w G) :
    let e : Euclidean 3 := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
    let C := cantorNested R (lengthScale s m) (iterationCenter e m)
    (∀ᵐ x ∂volume.restrict (ball (0 : Euclidean n) 2), let r := infDist (firstThree hn x) C
      0 < r → r ≤ d₀ → 1 / (c * r ^ α) ≤ ‖gradientMatrix (G x)‖ ∧
        ‖gradientMatrix (G x)‖ ≤ c / r ^ α) →
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  intro e C hpow
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have haux : (1 - s) / 4 < (1 - s) / 2 := by linarith
  obtain ⟨hb, A, ha, hnul, hpos, hgeo⟩ :=
    exists_compactCantorSlab hn e he hs haux (by linarith) hm hR hchoice
  have hline : C ⊆ range (fun t : ℝ => t • e) := by
    intro x hx
    obtain ⟨t, _, ht⟩ := iteration_cantor_subset_segment e he hm hR hchoice hx
    exact ⟨t, ht⟩
  rw [add_comm] at hpos
  obtain ⟨D, H, hD, hH⟩ := hw
  let M := gradientMatrixCLM n k
  let F (x : Euclidean n) := M (D x)
  let K (x : Euclidean n) := M.comp (H x)
  have hK : HasW1pGradient (ENNReal.ofReal q) (ball 0 2) F K := by
    refine ⟨M.comp_memLp' hH.1, ?_, hH.2.2.clm_comp M⟩
    exact (ContinuousLinearMap.compL ℝ (Euclidean n) (Euclidean n →L[ℝ] Euclidean k)
      (GradientMatrix k n) M).comp_memLp' hH.2.1
  refine sharp_exponent_of_cantor_cylinder_ae_power hn hb hline hs hc hα hd₀ hd₁.le hq
    ha hnul hpos hgeo hK ?_
  filter_upwards [hpow, hG.ae_eq isOpen_ball hD.2.2] with x hx hxeq
  rw [hxeq] at hx
  exact hx

end FatSingularSets
