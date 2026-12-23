module

public import FatSingularSets.QuadraticPerturbation
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

/-!
# Attainment of the quadratic contact infimum

The coercivity estimate and attainment at the start of Step 2 of Proposition 7.1.
-/

open Metric Set

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The lower estimate for the translated secant quadratic from Step 2. -/
theorem quadratic_contact_lower_bound (P : QuadraticForm ℝ V) {M σ : ℝ}
    (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2)
    {Y W₀ W : V} (hsec : σ * ‖W₀ - W‖ ^ 2 ≤ P (W₀ - W)) :
    σ * ‖W - W₀‖ ^ 2 - 2 * M * ‖Y - W₀‖ * ‖W - W₀‖ -
        M * ‖Y - W₀‖ ^ 2 ≤ P (Y - W) := by
  have heq : Y - W = (Y - W₀) + (W₀ - W) := by abel
  have hadd : P (Y - W) = P (Y - W₀) + P (W₀ - W) +
      P.polarBilin (Y - W₀) (W₀ - W) := by
    conv_lhs => rw [heq]
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    ring
  have hpol := (abs_le.mp (abs_polar_bilin_le P hP (Y - W₀) (W₀ - W))).1
  have hdiag := (abs_le.mp (hP (Y - W₀))).1
  rw [norm_sub_rev W₀ W] at hsec hpol
  linarith only [hadd, hsec, hpol, hdiag]

/-- The infimum of the translated quadratic over the closed contact set is
attained. Properness supplies compactness of bounded closed sublevel sets. -/
theorem exists_isMinOn_quadratic_contact [ProperSpace V] (P : QuadraticForm ℝ V)
    (hcont : Continuous P) {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2)
    {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hsec : ∀ X ∈ K, ∀ Y ∈ K, σ * ‖X - Y‖ ^ 2 ≤ P (X - Y))
    (Y : V) :
    ∃ W ∈ K, IsMinOn (fun X => P (Y - X)) K W := by
  obtain ⟨W₀, hW₀⟩ := hK₀
  let d := ‖Y - W₀‖
  let B := (M + 2 * M ^ 2 / σ) * d ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let R := 1 + 2 * (|P (Y - W₀)| + B + 1) / σ
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR' : 0 ≤ R := zero_le_one.trans hR
  let A := K ∩ closedBall W₀ R
  have hA : IsCompact A := (isCompact_closedBall W₀ R).inter_left hK
  have hW₀A : W₀ ∈ A := ⟨hW₀, mem_closedBall_self hR'⟩
  have hfun : Continuous (fun X => P (Y - X)) := hcont.comp (continuous_const.sub continuous_id)
  obtain ⟨W, hW, hmin⟩ := hA.exists_isMinOn ⟨W₀, hW₀A⟩ hfun.continuousOn
  refine ⟨W, hW.1, ?_⟩
  intro X hX
  by_cases hXA : X ∈ A
  · exact hmin hXA
  have hXr : R < ‖X - W₀‖ := by
    apply lt_of_not_ge
    intro hr
    exact hXA ⟨hX, mem_closedBall.mpr (by simpa only [dist_eq_norm] using hr)⟩
  have hlow := quadratic_contact_lower_bound P hP (Y := Y) (hsec W₀ hW₀ X hX)
  have hsq : 0 ≤ (σ * ‖X - W₀‖ - 2 * M * d) ^ 2 / (2 * σ) := by positivity
  have hpoly :
      (σ * ‖X - W₀‖ - 2 * M * d) ^ 2 / (2 * σ) =
        σ * ‖X - W₀‖ ^ 2 / 2 - 2 * M * d * ‖X - W₀‖ + 2 * M ^ 2 / σ * d ^ 2 := by
    field_simp [hσ.ne']; ring
  rw [hpoly] at hsq
  change σ * ‖X - W₀‖ ^ 2 - 2 * M * d * ‖X - W₀‖ - M * d ^ 2 ≤ _ at hlow
  have hbound : σ * ‖X - W₀‖ ^ 2 / 2 - B ≤ P (Y - X) := by
    dsimp only [B]
    linarith only [hlow, hsq]
  have hRval : σ * R / 2 = σ / 2 + (|P (Y - W₀)| + B + 1) := by
    dsimp only [R]
    field_simp [hσ.ne']
  have hlarge : R ≤ ‖X - W₀‖ ^ 2 := hXr.le.trans
    (by simpa only [one_mul, pow_two] using
      mul_le_mul_of_nonneg_right (hR.trans hXr.le) (norm_nonneg (X - W₀)))
  have hhigh := mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ σ / 2)
  have hw₀ : P (Y - W) ≤ P (Y - W₀) := hmin hW₀A
  exact hw₀.trans (by linarith only [hbound, hhigh, hRval, le_abs_self (P (Y - W₀)), hσ])

/-- At a contact point the only minimizer of the translated quadratic is the
contact point itself, and the infimum is zero. -/
theorem quadratic_contact_unique_at_mem (P : QuadraticForm ℝ V)
    {σ : ℝ} (hσ : 0 < σ) {K : Set V}
    (hsec : ∀ X ∈ K, ∀ Y ∈ K, σ * ‖X - Y‖ ^ 2 ≤ P (X - Y))
    {Y : V} (hY : Y ∈ K) :
    IsMinOn (fun X => P (Y - X)) K Y ∧
      ∀ W ∈ K, IsMinOn (fun X => P (Y - X)) K W → W = Y := by
  have hz : P (Y - Y) = 0 := by rw [sub_self, map_zero]
  constructor
  · intro W hW
    change P (Y - Y) ≤ P (Y - W)
    exact hz.le.trans ((by positivity : 0 ≤ σ * ‖Y - W‖ ^ 2).trans (hsec Y hY W hW))
  · intro W hW hmin
    have hu : P (Y - W) ≤ 0 := (hmin hY).trans hz.le
    have h : ‖Y - W‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right ((hsec Y hY W hW).trans hu) hσ
    have hn : ‖Y - W‖ = 0 := by nlinarith only [h, norm_nonneg (Y - W)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

end FatSingularSets
