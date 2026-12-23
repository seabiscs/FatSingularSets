module

public import FatSingularSets.QuadraticContact
public import FatSingularSets.MoreauEnvelope
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# The supremum of quadratic supports

The quadratic-contact envelope in Step 2 of Proposition 7.1, including
its convexity and exact value and differential at the contact points.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The infimum of the translated secant quadratic from (support). -/
noncomputable def translatedQuadraticInf (P : QuadraticForm ℝ V) (K : Set V) (y : V) : ℝ :=
  sInf ((fun w => P (y - w)) '' K)

/-- The quadratic-support envelope in the coordinates after shifting the contact set. -/
noncomputable def contactEnvelope (P : QuadraticForm ℝ V) (K : Set V) (σ : ℝ) (y : V) : ℝ :=
  P y + σ * ‖y‖ ^ 2 - translatedQuadraticInf P K y

private theorem quadratic_sub_difference (P : QuadraticForm ℝ V) (y w : V) :
    P y - P (y - w) = P w + P.polarBilin w (y - w) := by
  have hs : w + (y - w) = y := by abel
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hs]
  ring

private theorem lower_bound_complete_square {M σ d r : ℝ} (hσ : 0 < σ) :
    -(M + M ^ 2 / σ) * d ^ 2 ≤ σ * r ^ 2 - 2 * M * d * r - M * d ^ 2 := by
  have he : σ * r ^ 2 - 2 * M * d * r + M ^ 2 / σ * d ^ 2 =
      (σ * r - M * d) ^ 2 / σ := by
    field_simp [hσ.ne']; ring
  have hh : 0 ≤ (σ * r - M * d) ^ 2 / σ := by positivity
  linarith only [he, hh]

private theorem translatedQuadraticInf_le_and_lower (P : QuadraticForm ℝ V) {M σ : ℝ}
    (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V}
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    (y : V) {w₀ : V} (hw₀ : w₀ ∈ K) :
    -(M + M ^ 2 / σ) * ‖y - w₀‖ ^ 2 ≤ translatedQuadraticInf P K y ∧
      ∀ w ∈ K, translatedQuadraticInf P K y ≤ P (y - w) := by
  have hlow : ∀ w ∈ K, -(M + M ^ 2 / σ) * ‖y - w₀‖ ^ 2 ≤ P (y - w) :=
    fun w hw => (lower_bound_complete_square hσ).trans
      (quadratic_contact_lower_bound P hP (hsec w₀ hw₀ w hw))
  have hne : ((fun w => P (y - w)) '' K).Nonempty := ⟨_, ⟨w₀, hw₀, rfl⟩⟩
  have hl : -(M + M ^ 2 / σ) * ‖y - w₀‖ ^ 2 ∈
      lowerBounds ((fun w => P (y - w)) '' K) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hlow w hw
  exact ⟨le_csInf hne hl, fun w hw => csInf_le ⟨_, hl⟩ ⟨w, hw, rfl⟩⟩

/-- The envelope is the supremum of its quadratic supports, and one support
attains the supremum at each point. -/
theorem contactEnvelope_le_and_exists_eq [ProperSpace V] (P : QuadraticForm ℝ V)
    (hcont : Continuous P) {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y)) (y : V) :
    (∀ w ∈ K, P w + P.polarBilin w (y - w) ≤ contactEnvelope P K σ y - σ * ‖y‖ ^ 2) ∧
      ∃ w ∈ K, contactEnvelope P K σ y - σ * ‖y‖ ^ 2 = P w + P.polarBilin w (y - w) := by
  obtain ⟨w, hw, hmin⟩ := exists_isMinOn_quadratic_contact P hcont hM hσ hP hK hK₀ hsec y
  have hle := (translatedQuadraticInf_le_and_lower P hσ hP hsec y hw).2
  refine ⟨?_, w, hw, ?_⟩
  · intro z hz
    rw [← quadratic_sub_difference, contactEnvelope]
    linarith only [hle z hz]
  · have hinf : translatedQuadraticInf P K y = P (y - w) := by
      exact IsLeast.csInf_eq ⟨⟨w, hw, rfl⟩, by
        rintro _ ⟨z, hz, rfl⟩
        exact hmin hz⟩
    rw [← quadratic_sub_difference, contactEnvelope, hinf]
    ring

/-- The shifted envelope is strongly convex with quadratic coefficient σ. -/
theorem contactEnvelope_strong_convex [ProperSpace V] (P : QuadraticForm ℝ V)
    (hcont : Continuous P) {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y)) :
    ConvexOn ℝ univ (fun y => contactEnvelope P K σ y - σ * ‖y‖ ^ 2) := by
  let g := fun y => contactEnvelope P K σ y - σ * ‖y‖ ^ 2
  have hs := contactEnvelope_le_and_exists_eq P hcont hM hσ hP hK hK₀ hsec
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨w, hw, he⟩ := (hs (a • x + b • y)).2
  have hlin : a • x + b • y - w = a • (x - w) + b • (y - w) := by
    rw [smul_sub, smul_sub]
    have hw' : a • w + b • w = w := by rw [← add_smul, hab, one_smul]
    calc
      _ = a • x + b • y - (a • w + b • w) := by rw [hw']
      _ = _ := by abel
  change g (a • x + b • y) ≤ a * g x + b * g y
  rw [show g (a • x + b • y) = _ from he, hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hx := mul_le_mul_of_nonneg_left ((hs x).1 w hw) ha
  have hy := mul_le_mul_of_nonneg_left ((hs y).1 w hw) hb
  have hcoeff : a * P w + b * P w = P w := by rw [← add_mul, hab, one_mul]
  change a * (P w + P.polarBilin w (x - w)) ≤ a * g x at hx
  change b * (P w + P.polarBilin w (y - w)) ≤ b * g y at hy
  linarith only [hx, hy, hcoeff]

/-- The translated infimum vanishes quadratically with displacement from a contact point. -/
theorem abs_translatedQuadraticInf_le (P : QuadraticForm ℝ V) {M σ : ℝ}
    (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V}
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    {w₀ : V} (hw₀ : w₀ ∈ K) (y : V) :
    |translatedQuadraticInf P K y| ≤ (M + M ^ 2 / σ) * ‖y - w₀‖ ^ 2 := by
  obtain ⟨hl, hu⟩ := translatedQuadraticInf_le_and_lower P hσ hP hsec y hw₀
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa only [neg_mul] using hl
  · exact (hu w₀ hw₀).trans ((le_abs_self _).trans ((hP _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))))

/-- The translated infimum has value zero and differential zero at a contact point. -/
theorem translatedQuadraticInf_at_contact (P : QuadraticForm ℝ V) {M σ : ℝ}
    (hM : 0 ≤ M) (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V}
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    {w₀ : V} (hw₀ : w₀ ∈ K) :
    translatedQuadraticInf P K w₀ = 0 ∧ HasFDerivAt (translatedQuadraticInf P K) (0 : V →L[ℝ] ℝ) w₀ := by
  let B := M + M ^ 2 / σ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hn := abs_translatedQuadraticInf_le P hσ hP hsec hw₀ w₀
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hn
  have hz : translatedQuadraticInf P K w₀ = 0 := abs_eq_zero.mp (le_antisymm hn (abs_nonneg _))
  refine ⟨hz, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hden : 0 < B + 1 := by linarith only [hB]
  filter_upwards [Metric.ball_mem_nhds (0 : V) (div_pos hε hden)] with z hz'
  have hr : ‖z‖ ≤ ε / (B + 1) := by
    simpa only [Metric.mem_ball, dist_zero_right] using (show dist z 0 < _ from hz').le
  simp only [hz, zero_apply, sub_zero, Real.norm_eq_abs]
  calc
    _ ≤ B * ‖z‖ ^ 2 := by
      simpa only [add_sub_cancel_left] using abs_translatedQuadraticInf_le P hσ hP hsec hw₀ (w₀ + z)
    _ = (B * ‖z‖) * ‖z‖ := by ring
    _ ≤ ε * ‖z‖ := by
      have h := (le_div_iff₀ hden).mp hr
      have hc : B * ‖z‖ ≤ ε := by linarith only [h, norm_nonneg z]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg z)


/-- Every translated quadratic minimizer stays within a fixed multiple of
the distance to the reference contact point. -/
theorem norm_quadratic_minimizer_sub_le (P : QuadraticForm ℝ V)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2)
    {K : Set V} (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    {w₀ w : V} (hw₀ : w₀ ∈ K) (hw : w ∈ K) (y : V)
    (hmin : IsMinOn (fun z => P (y - z)) K w) :
    ‖w - w₀‖ ≤ (1 + 4 * M / σ) * ‖y - w₀‖ := by
  let r := ‖w - w₀‖
  let d := ‖y - w₀‖
  have hd : 0 ≤ d := norm_nonneg _
  have hC : 1 ≤ 1 + 4 * M / σ := le_add_of_nonneg_right (by positivity)
  by_cases hr : r ≤ d
  · exact hr.trans (le_mul_of_one_le_left hd hC)
  · have hrd : d < r := lt_of_not_ge hr
    have hr₀ : 0 < r := hd.trans_lt hrd
    have hl := quadratic_contact_lower_bound P hP (hsec w₀ hw₀ w hw) (Y := y)
    have hu := (hmin hw₀).trans ((le_abs_self (P (y - w₀))).trans (hP (y - w₀)))
    change σ * r ^ 2 - 2 * M * d * r - M * d ^ 2 ≤ P (y - w) at hl
    change P (y - w) ≤ M * d ^ 2 at hu
    have hdd : M * d ^ 2 ≤ M * d * r := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hrd.le (mul_nonneg hM hd)
    have hm : (σ * r) * r ≤ (4 * M * d) * r := by linarith only [hl, hu, hdd]
    have hsmall : σ * r ≤ 4 * M * d := le_of_mul_le_mul_right hm hr₀
    have hrd' : r ≤ (4 * M / σ) * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm r]
      exact hsmall
    exact hrd'.trans (mul_le_mul_of_nonneg_right (by linarith) hd)

/-- The minimizer convergence in (minconv), for any choice of minimizers. -/
theorem tendsto_quadratic_minimizers (P : QuadraticForm ℝ V)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2)
    {K : Set V} (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    {w₀ : V} (hw₀ : w₀ ∈ K) {w : V → V} (hw : ∀ y, w y ∈ K)
    (hmin : ∀ y, IsMinOn (fun z => P (y - z)) K (w y)) :
    Tendsto w (𝓝 w₀) (𝓝 w₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 1 + 4 * M / σ
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [Metric.ball_mem_nhds w₀ (div_pos hε hC)] with y hy
  have h := norm_quadratic_minimizer_sub_le P hM hσ hP hsec hw₀ (hw y) y (hmin y)
  rw [dist_eq_norm]
  apply h.trans_lt
  rw [show (1 + 4 * M / σ) * ‖y - w₀‖ = ‖y - w₀‖ * C by dsimp only [C]; ring]
  exact (lt_div_iff₀ hC).mp (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)

/-- The contact envelope is convex, hence continuous in finite dimension. -/
theorem contactEnvelope_convex [ProperSpace V] (P : QuadraticForm ℝ V)
    (hcont : Continuous P) {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ)
    (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y)) :
    ConvexOn ℝ univ (contactEnvelope P K σ) := by
  have hs := contactEnvelope_strong_convex P hcont hM hσ hP hK hK₀ hsec
  have hn := (convexOn_norm (convex_univ : Convex ℝ (univ : Set V))).pow
    (fun _ _ => norm_nonneg _) 2
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := hs.2 hx hy ha hb hab
  have h₂ : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 :=
    hn.2 hx hy ha hb hab
  have hh := mul_le_mul_of_nonneg_left h₂ hσ.le
  simp only [smul_eq_mul] at h₁ ⊢
  linarith only [h₁, hh]

/-- At each contact point the envelope admits its prescribed quadratic support. -/
theorem contactEnvelope_support (P : QuadraticForm ℝ V)
    {M σ : ℝ} (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V}
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y)) {w : V} (hw : w ∈ K)
    (y : V) :
    contactEnvelope P K σ w + P.polarBilin w (y - w) + 2 * σ * ⟪w, y - w⟫ +
      σ * ‖y - w‖ ^ 2 ≤ contactEnvelope P K σ y := by
  have hz : translatedQuadraticInf P K w = 0 := by
    have hh := abs_translatedQuadraticInf_le P hσ hP hsec hw w
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff] using hh
  have hl := (translatedQuadraticInf_le_and_lower P hσ hP hsec y hw).2 w hw
  have hnorm := norm_add_sq_real w (y - w)
  rw [show w + (y - w) = y by abel] at hnorm
  unfold contactEnvelope
  rw [hz, sub_zero]
  linarith only [hl, quadratic_sub_difference P y w,
    congrArg (fun t => σ * t) hnorm]

/-- A single support at a contact point supplies a global lower bound. -/
theorem bddBelow_range_contactEnvelope [FiniteDimensional ℝ V] (P : QuadraticForm ℝ V)
    {M σ : ℝ} (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2) {K : Set V}
    (hK₀ : K.Nonempty) (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y)) :
    BddBelow (range (contactEnvelope P K σ)) := by
  obtain ⟨w, hw⟩ := hK₀
  let A := (P.polarBilin w).toContinuousLinearMap + (2 * σ) • innerSL ℝ w
  refine ⟨contactEnvelope P K σ w - ‖A‖ ^ 2 / (4 * σ), ?_⟩
  rintro _ ⟨y, rfl⟩
  have hlo : -(‖A‖ * ‖y - w‖) ≤ A (y - w) :=
    (neg_le_neg (A.le_opNorm _)).trans (neg_abs_le _)
  have he := contactEnvelope_support P hσ hP hsec hw y
  have hA : A (y - w) = P.polarBilin w (y - w) + 2 * σ * ⟪w, y - w⟫ := rfl
  have hsq : 0 ≤ (2 * σ * ‖y - w‖ - ‖A‖) ^ 2 / (4 * σ) := by positivity
  have hcomp : (2 * σ * ‖y - w‖ - ‖A‖) ^ 2 / (4 * σ) =
    σ * ‖y - w‖ ^ 2 - ‖A‖ * ‖y - w‖ + ‖A‖ ^ 2 / (4 * σ) := by
    field_simp [hσ.ne']; ring
  linarith only [hlo, he, hsq, hcomp, hA]

/-- The support at a shifted contact point identifies the proximal minimizer there. -/
theorem contactEnvelope_proximal_minimizer (P : QuadraticForm ℝ V)
    {M σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2)
    {K : Set V} (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    (hf : ConvexOn ℝ univ (contactEnvelope P K σ))
    {w : V} (hw : w ∈ K) (v : V)
    (hpolar : ∀ z, P.polarBilin w z + 2 * σ * ⟪w, z⟫ = ⟪v, z⟫) :
    IsMinOn (proximalCost (contactEnvelope P K σ) τ (w + τ • v)) univ w := by
  apply (isMinOn_proximalCost_iff hf hτ _ _).mpr
  intro y
  have h := contactEnvelope_support P hσ hP hsec hw y
  have hl := hpolar (y - w)
  rw [add_sub_cancel_left, real_inner_smul_left, mul_div_cancel_left₀ _ hτ.ne']
  linarith only [h, hl, show 0 ≤ σ * ‖y - w‖ ^ 2 by positivity]

end FatSingularSets
