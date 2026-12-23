module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# Covering step in the reverse Hölder argument

At each point of a level set choose an interior ball on which the reverse
Hölder comparison charges its enlargement to a truncated integral over the
ball itself. The covering lemma passes this comparison to the whole level set.
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

/-- Turn a family of ball comparisons into an integral bound on the covered
set using disjoint balls and their fivefold enlargements. -/
theorem lintegral_le_of_vitaliBallComparison {X : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {U V : Set X} {f g : X → ℝ≥0∞}
    {C : ℝ≥0∞} {R : ℝ} (r : X → ℝ)
    (hr : ∀ x ∈ U, 0 < r x ∧ r x ≤ R)
    (hV : ∀ x ∈ U, ball x (r x) ⊆ V)
    (hcmp : ∀ x ∈ U, (∫⁻ y in ball x (5 * r x), f y ∂μ) ≤
      C * ∫⁻ y in ball x (r x), g y ∂μ) :
    (∫⁻ x in U, f x ∂μ) ≤ C * ∫⁻ x in V, g x ∂μ := by
  obtain ⟨S, hSU, hdis, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball U id r R
      (fun x hx => (hr x hx).2) 5 (by norm_num)
  have hc : S.Countable :=
    hdis.countable_of_isOpen (fun _ _ => isOpen_ball) (fun x hx =>
      ⟨x, mem_ball_self (hr x (hSU hx)).1⟩)
  let : Countable S := hc.to_subtype
  have hsub : U ⊆ ⋃ x : S, ball x.val (5 * r x.val) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy (mem_ball_self (hr x hx).1)⟩
  have hunion : (⋃ x : S, ball x.val (r x.val)) ⊆ V := by
    apply iUnion_subset
    intro x
    exact hV x (hSU x.property)
  have hdis' : Pairwise (Disjoint on (fun x : S => ball x.val (r x.val))) :=
    hdis.subtype _ _
  calc
    (∫⁻ x in U, f x ∂μ) ≤ ∫⁻ x in (⋃ y : S, ball y.val (5 * r y.val)), f x ∂μ :=
      lintegral_mono_set hsub
    _ ≤ ∑' x : S, ∫⁻ y in ball x.val (5 * r x.val), f y ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' x : S, C * ∫⁻ y in ball x.val (r x.val), g y ∂μ :=
      ENNReal.tsum_le_tsum (fun x => hcmp x (hSU x.property))
    _ = C * ∫⁻ y in (⋃ x : S, ball x.val (r x.val)), g y ∂μ := by
      rw [lintegral_iUnion (fun _ => isOpen_ball.measurableSet) hdis', ENNReal.tsum_mul_left]
    _ ≤ C * ∫⁻ y in V, g y ∂μ := mul_le_mul' le_rfl (lintegral_mono_set hunion)

/-- Select a radius where an average exceeds the threshold and where the
average at the enlarged radius is already below the threshold. This does
not require continuity of the averages in the radius. -/
theorem exists_stoppingRadius {P : ℝ → Prop} {ρ : ℝ}
    (hne : ∃ t, 0 < t ∧ t < ρ ∧ P t)
    (hstop : ∀ t, ρ ≤ t → t ≤ 10 * ρ → ¬P t) :
    ∃ t, 0 < t ∧ t < ρ ∧ P t ∧ ¬P (5 * (2 * t)) := by
  let S := {t : ℝ | 0 < t ∧ t < ρ ∧ P t}
  have hs : S.Nonempty := hne
  have hb : BddAbove S := ⟨ρ, fun t ht => ht.2.1.le⟩
  obtain ⟨r, hr⟩ := hs
  have hpos : 0 < sSup S := hr.1.trans_le (le_csSup hb hr)
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup ⟨r, hr⟩ (show sSup S / 2 < sSup S by linarith)
  refine ⟨t, ht.1, ht.2.1, ht.2.2, ?_⟩
  intro hbig
  by_cases hlt : 5 * (2 * t) < ρ
  · have hmem : 5 * (2 * t) ∈ S := ⟨by linarith [ht.1], hlt, hbig⟩
    linarith [le_csSup hb hmem]
  · exact hstop _ (le_of_not_gt hlt) (by linarith [ht.2.1]) hbig

/-- The Gehring stopping-ball estimate. The parameter `P x t` records
that the power average on the smaller ball exceeds the current level.
The reverse Hölder inequality supplies the charge on the doubled ball. -/
theorem lintegral_le_of_reverseHolderStoppingBalls {X : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {U V : Set X} {f gt : X → ℝ≥0∞}
    {ρ : ℝ} {a D b : ℝ≥0∞} (P : X → ℝ → Prop)
    (hnear : ∀ x ∈ U, ∃ t, 0 < t ∧ t < ρ ∧ P x t)
    (hstop : ∀ x ∈ U, ∀ t, ρ ≤ t → t ≤ 10 * ρ → ¬P x t)
    (hcover : ∀ x ∈ U, ball x (2 * ρ) ⊆ V)
    (hcharge : ∀ x ∈ U, ∀ t, 0 < t → t < ρ → P x t →
      μ (ball x (2 * t)) ≤ b * ∫⁻ y in ball x (2 * t), gt y ∂μ)
    (hbelow : ∀ x ∈ U, ∀ t, 0 < t → t ≤ 10 * ρ → ¬P x t →
      (∫⁻ y in ball x t, f y ∂μ) ≤ a * μ (ball x t))
    (hfive : ∀ x ∈ U, ∀ t, 0 < t → μ (ball x (5 * t)) ≤ D * μ (ball x t)) :
    (∫⁻ x in U, f x ∂μ) ≤ (a * D * b) * ∫⁻ x in V, gt x ∂μ := by
  classical
  have hex (x : U) : ∃ t, 0 < t ∧ t < ρ ∧ P x t ∧ ¬P x (5 * (2 * t)) :=
    exists_stoppingRadius (hnear x x.property) (hstop x x.property)
  choose t ht htr hP hnP using hex
  let r (x : X) := if hx : x ∈ U then 2 * t ⟨x, hx⟩ else 0
  have hr (x : X) (hx : x ∈ U) : r x = 2 * t ⟨x, hx⟩ := dite_eq_left hx
  apply lintegral_le_of_vitaliBallComparison (R := 2 * ρ) r
  · intro x hx
    rw [hr x hx]
    exact ⟨by linarith [ht ⟨x, hx⟩], by linarith [htr ⟨x, hx⟩]⟩
  · intro x hx
    exact (ball_subset_ball (by rw [hr x hx]; linarith [htr ⟨x, hx⟩])).trans (hcover x hx)
  · intro x hx
    rw [hr x hx]
    let y : U := ⟨x, hx⟩
    change (∫⁻ z in ball x (5 * (2 * t y)), f z ∂μ) ≤
      a * D * b * ∫⁻ z in ball x (2 * t y), gt z ∂μ
    calc
      _ ≤ a * μ (ball x (5 * (2 * t y))) :=
        hbelow x hx _ (by linarith [ht y]) (by linarith [htr y]) (hnP y)
      _ ≤ a * (D * μ (ball x (2 * t y))) :=
        mul_le_mul' le_rfl (hfive x hx _ (by linarith [ht y]))
      _ ≤ a * (D * (b * ∫⁻ z in ball x (2 * t y), gt z ∂μ)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hcharge x hx _ (ht y) (htr y) (hP y)))
      _ = _ := by simp only [mul_assoc]

end FatSingularSets
