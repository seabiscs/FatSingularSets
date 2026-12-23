module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The quadratic infimal convolution

Step 3 of Proposition 7.1, from the proximal minimization to the
differentiability and Lipschitz bound for the envelope.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The objective defining the infimal convolution with a quadratic kernel. -/
noncomputable def proximalCost (f : V → ℝ) (τ : ℝ) (x y : V) : ℝ :=
  f y + ‖x - y‖ ^ 2 / (2 * τ)

private theorem norm_sub_smul_sq (a b : V) (t : ℝ) :
    ‖a - t • b‖ ^ 2 = ‖a‖ ^ 2 - 2 * t * ⟪a, b⟫ + t ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The support inequality characterizes a minimum of the proximal cost. -/
theorem isMinOn_proximalCost_iff {f : V → ℝ} (hf : ConvexOn ℝ univ f)
    {τ : ℝ} (hτ : 0 < τ) (x y : V) :
    IsMinOn (proximalCost f τ x) univ y ↔
      ∀ w, ⟪x - y, w - y⟫ / τ ≤ f w - f y := by
  constructor
  · intro hm w
    let d := w - y
    have hlim : Tendsto (fun t : ℝ => f w - f y - ⟪x - y, d⟫ / τ +
        t * (‖d‖ ^ 2 / (2 * τ))) (𝓝[>] 0)
          (𝓝 (f w - f y - ⟪x - y, d⟫ / τ)) := by
      have hh : Continuous (fun t : ℝ => f w - f y - ⟪x - y, d⟫ / τ +
          t * (‖d‖ ^ 2 / (2 * τ))) := continuous_const.add (continuous_id.mul continuous_const)
      have h := (hh.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [zero_mul, add_zero] using h
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hh := ge_of_tendsto hlim (by
      filter_upwards [hpos, hsmall] with t ht ht₁
      have hconv := hf.2 (mem_univ y) (mem_univ w)
        (sub_nonneg.mpr ht₁.le) ht.le (sub_add_cancel 1 t)
      have hseg : (1 - t) • y + t • w = y + t • d := by
        dsimp only [d]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hseg] at hconv
      have hmin : proximalCost f τ x y ≤ proximalCost f τ x (y + t • d) :=
        hm (mem_univ _)
      unfold proximalCost at hmin
      rw [sub_add_eq_sub_sub, norm_sub_smul_sq] at hmin
      apply nonneg_of_mul_nonneg_right _ ht
      calc
        0 ≤ (1 - t) * f y + t * f w +
            (‖x - y‖ ^ 2 - 2 * t * ⟪x - y, d⟫ + t ^ 2 * ‖d‖ ^ 2) / (2 * τ) -
            (f y + ‖x - y‖ ^ 2 / (2 * τ)) := by
          simp only [smul_eq_mul] at hconv
          linarith only [hconv, hmin]
        _ = _ := by ring)
    exact sub_nonneg.mp hh
  · intro hs w _
    have hcost : proximalCost f τ x w - proximalCost f τ x y =
        f w - f y - ⟪x - y, w - y⟫ / τ + ‖w - y‖ ^ 2 / (2 * τ) := by
      unfold proximalCost
      have heq : x - w = (x - y) - (w - y) := by abel
      conv_lhs => rw [heq, norm_sub_sq_real]
      ring
    exact sub_nonneg.mp (by rw [hcost]
                            exact add_nonneg (sub_nonneg.mpr (hs w)) (by positivity))

/-- The minimizing value has a quadratic gap away from its minimizer. -/
theorem proximalCost_gap {f : V → ℝ} (hf : ConvexOn ℝ univ f)
    {τ : ℝ} (hτ : 0 < τ) {x y : V} (hy : IsMinOn (proximalCost f τ x) univ y) (w : V) :
    ‖w - y‖ ^ 2 / (2 * τ) ≤ proximalCost f τ x w - proximalCost f τ x y := by
  have hs := (isMinOn_proximalCost_iff hf hτ x y).mp hy w
  unfold proximalCost
  have heq : x - w = (x - y) - (w - y) := by abel
  rw [heq, norm_sub_sq_real (x - y) (w - y)]
  calc
    _ ≤ f w - f y - ⟪x - y, w - y⟫ / τ + ‖w - y‖ ^ 2 / (2 * τ) := by
      exact le_add_of_nonneg_left (sub_nonneg.mpr hs)
    _ = _ := by ring

/-- The proximal minimizer exists and is unique for a bounded-below
continuous convex function on a proper real inner product space. -/
theorem existsUnique_proximalPoint [ProperSpace V] {f : V → ℝ}
    (hfc : Continuous f) (hf : ConvexOn ℝ univ f)
    (hbounded : BddBelow (range f)) {τ : ℝ} (hτ : 0 < τ) (x : V) :
    ∃! y, IsMinOn (proximalCost f τ x) univ y := by
  obtain ⟨b, hb⟩ := hbounded
  have hflo (y : V) : b ≤ f y := hb ⟨y, rfl⟩
  let R := 1 + 2 * τ * (f x - b + 1)
  have hR : 1 ≤ R := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (by linarith only [hflo x]))
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hc : Continuous (proximalCost f τ x) :=
    hfc.add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)
  have hx : x ∈ closedBall x R := mem_closedBall_self hR₀
  obtain ⟨y, _, hmin⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨x, hx⟩ hc.continuousOn
  have hy : IsMinOn (proximalCost f τ x) univ y := by
    intro w _
    by_cases hw : w ∈ closedBall x R
    · exact hmin hw
    · have hwr : R < ‖x - w‖ := by
        rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hw
        exact hw
      have hsq : R ≤ ‖x - w‖ ^ 2 := hwr.le.trans
        (by simpa only [one_mul, pow_two] using
          mul_le_mul_of_nonneg_right (hR.trans hwr.le) (norm_nonneg (x - w)))
      have hr : R / (2 * τ) = 1 / (2 * τ) + (f x - b + 1) := by
        dsimp only [R]
        field_simp [hτ.ne']
      have hcost_x : proximalCost f τ x x = f x := by simp [proximalCost]
      have hbd := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * τ)
      have hc₁ : proximalCost f τ x y ≤ proximalCost f τ x x := hmin hx
      have hc₂ : proximalCost f τ x x ≤ proximalCost f τ x w := by
        rw [hcost_x]
        unfold proximalCost
        linarith only [hr, hbd, hflo w, show 0 ≤ 1 / (2 * τ) by positivity]
      exact hc₁.trans hc₂
  refine ⟨y, hy, ?_⟩
  intro w hw
  have h := (proximalCost_gap hf hτ hy w).trans
    (sub_nonpos.mpr (hw (mem_univ y)))
  have hn : ‖w - y‖ ^ 2 ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ (by positivity : 0 < 2 * τ)).mp h
  have hzero : ‖w - y‖ = 0 := by nlinarith only [hn, norm_nonneg (w - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Firm nonexpansiveness of the proximal minimizers. -/
theorem proximal_points_firm {f : V → ℝ} (hf : ConvexOn ℝ univ f)
    {τ : ℝ} (hτ : 0 < τ) {x x' y y' : V}
    (hy : IsMinOn (proximalCost f τ x) univ y)
    (hy' : IsMinOn (proximalCost f τ x') univ y') :
    ‖y - y'‖ ^ 2 ≤ ⟪x - x', y - y'⟫ := by
  have h₁ := (isMinOn_proximalCost_iff hf hτ x y).mp hy y'
  have h₂ := (isMinOn_proximalCost_iff hf hτ x' y').mp hy' y
  have hsum : (⟪x - y, y' - y⟫ + ⟪x' - y', y - y'⟫) / τ ≤ 0 := by
    rw [add_div]
    linarith only [h₁, h₂]
  have hsum' := (div_le_iff₀ hτ).mp hsum
  rw [zero_mul, ← neg_sub y y', inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
    show (x' - y') - (x - y) = (y - y') - (x - x') by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hsum'
  exact sub_nonpos.mp hsum'

private theorem le_norm_of_norm_sq_le_inner (a b : V) (h : ‖b‖ ^ 2 ≤ ⟪a, b⟫) :
    ‖b‖ ≤ ‖a‖ := by
  by_cases hb : ‖b‖ = 0
  · rw [hb]
    positivity
  have hp := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)
  have h' := h.trans (real_inner_le_norm a b)
  rw [pow_two] at h'
  exact le_of_mul_le_mul_right h' hp

/-- Both the proximal point and its residual are nonexpansive. -/
theorem proximal_point_and_residual_nonexpansive {f : V → ℝ} (hf : ConvexOn ℝ univ f)
    {τ : ℝ} (hτ : 0 < τ) {x x' y y' : V}
    (hy : IsMinOn (proximalCost f τ x) univ y)
    (hy' : IsMinOn (proximalCost f τ x') univ y') :
    ‖y - y'‖ ≤ ‖x - x'‖ ∧ ‖(x - y) - (x' - y')‖ ≤ ‖x - x'‖ := by
  have h := proximal_points_firm hf hτ hy hy'
  refine ⟨le_norm_of_norm_sq_le_inner _ _ h, ?_⟩
  rw [show (x - y) - (x' - y') = (x - x') - (y - y') by abel]
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [norm_sub_sq_real]
  linarith only [h, sq_nonneg ‖y - y'‖]

/-- The envelope has supporting planes with a global quadratic upper error. -/
theorem proximal_value_tangent_bounds {f : V → ℝ} (hf : ConvexOn ℝ univ f)
    {τ : ℝ} (hτ : 0 < τ) {p : V → V}
    (hp : ∀ x, IsMinOn (proximalCost f τ x) univ (p x)) (x z : V) :
    let G := fun x => proximalCost f τ x (p x)
    0 ≤ G z - G x - ⟪x - p x, z - x⟫ / τ ∧
      G z - G x - ⟪x - p x, z - x⟫ / τ ≤ ‖z - x‖ ^ 2 / (2 * τ) := by
  let G := fun x => proximalCost f τ x (p x)
  let r := x - p x
  let d := z - x
  let w := p z - p x
  change 0 ≤ G z - G x - ⟪r, d⟫ / τ ∧
    G z - G x - ⟪r, d⟫ / τ ≤ ‖d‖ ^ 2 / (2 * τ)
  have hlo := (isMinOn_proximalCost_iff hf hτ x (p x)).mp (hp x) (p z)
  have heq : z - p z = r + (d - w) := by dsimp only [r, d, w]; abel
  have hexpand : G z - G x - ⟪r, d⟫ / τ =
      f (p z) - f (p x) - ⟪r, w⟫ / τ + ‖d - w‖ ^ 2 / (2 * τ) := by
    dsimp only [G, proximalCost]
    rw [heq, norm_add_sq_real, inner_sub_right]
    change f (p z) + (‖r‖ ^ 2 + 2 * (⟪r, d⟫ - ⟪r, w⟫) + ‖d - w‖ ^ 2) / (2 * τ) -
      (f (p x) + ‖r‖ ^ 2 / (2 * τ)) - ⟪r, d⟫ / τ = _
    ring
  constructor
  · rw [hexpand]
    exact add_nonneg (sub_nonneg.mpr hlo) (by positivity)
  · have hhi : G z ≤ proximalCost f τ z (p x) := hp z (mem_univ _)
    have hcomp : proximalCost f τ z (p x) =
        G x + ⟪r, d⟫ / τ + ‖d‖ ^ 2 / (2 * τ) := by
      have hz : z - p x = r + d := by dsimp only [r, d]; abel
      dsimp only [proximalCost, G]
      rw [hz, norm_add_sq_real]
      change f (p x) + (‖r‖ ^ 2 + 2 * ⟪r, d⟫ + ‖d‖ ^ 2) / (2 * τ) =
        f (p x) + ‖r‖ ^ 2 / (2 * τ) + ⟪r, d⟫ / τ + ‖d‖ ^ 2 / (2 * τ)
      ring
    rw [hcomp] at hhi
    linarith only [hhi]

/-- The Fréchet derivative of the envelope uses the proximal residual divided
by the kernel parameter. -/
theorem proximal_value_hasFDerivAt {f : V → ℝ} (hf : ConvexOn ℝ univ f)
    {τ : ℝ} (hτ : 0 < τ) {p : V → V}
    (hp : ∀ x, IsMinOn (proximalCost f τ x) univ (p x)) (x : V) :
    HasFDerivAt (fun z => proximalCost f τ z (p z))
      ((1 / τ) • innerSL ℝ (x - p x)) x := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hd : 0 < ε * (2 * τ) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : V) hd] with z hz
  have hz' : ‖z‖ ≤ ε * (2 * τ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using (show dist z 0 < _ from hz).le
  have ht := proximal_value_tangent_bounds hf hτ hp x (x + z)
  dsimp only at ht
  rw [add_sub_cancel_left] at ht
  rw [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [show (1 / τ) * ⟪x - p x, z⟫ = ⟪x - p x, z⟫ / τ by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
  refine ht.2.trans ?_
  apply (div_le_iff₀ (by positivity : 0 < 2 * τ)).mpr
  calc
    ‖z‖ ^ 2 ≤ ‖z‖ * (ε * (2 * τ)) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hz' (norm_nonneg z)
    _ = _ := by ring

/-- The envelope is continuously differentiable with a derivative whose
Lipschitz bound is the reciprocal of the kernel parameter. -/
theorem proximal_value_contDiff_and_fderiv_bound {f : V → ℝ} (hf : ConvexOn ℝ univ f)
    {τ : ℝ} (hτ : 0 < τ) {p : V → V}
    (hp : ∀ x, IsMinOn (proximalCost f τ x) univ (p x)) :
    let G := fun z => proximalCost f τ z (p z)
    ContDiff ℝ 1 G ∧
      ∀ x z, ‖fderiv ℝ G x - fderiv ℝ G z‖ ≤ ‖x - z‖ / τ := by
  let G := fun z => proximalCost f τ z (p z)
  have hD (x : V) : fderiv ℝ G x = (1 / τ) • innerSL ℝ (x - p x) :=
    (proximal_value_hasFDerivAt hf hτ hp x).fderiv
  have hr : LipschitzWith 1 (fun x => x - p x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact (proximal_point_and_residual_nonexpansive hf hτ (hp x) (hp z)).2
  have hi : Continuous (fun x => innerSL ℝ (x - p x)) :=
    (innerSL ℝ (E := V)).continuous.comp hr.continuous
  have hc : Continuous (fun x => (1 / τ) • innerSL ℝ (x - p x)) :=
    (continuous_const : Continuous (fun _ : V => (1 / τ : ℝ))).smul hi
  change ContDiff ℝ 1 G ∧ ∀ x z, ‖fderiv ℝ G x - fderiv ℝ G z‖ ≤ ‖x - z‖ / τ
  refine ⟨contDiff_one_iff_fderiv.mpr
    ⟨fun x => (proximal_value_hasFDerivAt hf hτ hp x).differentiableAt,
      (show fderiv ℝ G = _ from funext hD).symm ▸ hc⟩, ?_⟩
  intro x z
  rw [hD, hD, ← smul_sub, ← map_sub, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hτ)]
  calc
    _ ≤ (1 / τ) * ‖x - z‖ := mul_le_mul_of_nonneg_left
      ((proximal_point_and_residual_nonexpansive hf hτ (hp x) (hp z)).2) (by positivity)
    _ = _ := by ring

private theorem norm_sq_le_weighted (x y : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have hnorm := norm_add_le (a • x) (b • y)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb] at hnorm
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))
  have he : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
      (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
    calc
      _ = (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * (a + b) -
          (a * ‖x‖ + b * ‖y‖) ^ 2 := by rw [hab, mul_one]
      _ = _ := by ring
  linarith only [he, h]

private theorem proximalCost_complete_square (f : V → ℝ)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ) (x y : V) :
    proximalCost f τ x y - (σ / (1 + 2 * τ * σ)) * ‖x‖ ^ 2 =
      (f y - σ * ‖y‖ ^ 2) +
        ((1 + 2 * τ * σ) / (2 * τ)) * ‖y - (1 / (1 + 2 * τ * σ)) • x‖ ^ 2 := by
  have hd : 0 < 1 + 2 * τ * σ := by positivity
  unfold proximalCost
  rw [norm_sub_sq_real x y, norm_sub_smul_sq, real_inner_comm y x]
  field_simp [hτ.ne', hd.ne']; ring

/-- The lower quadratic convexity bound on the envelope, from the jointly
convex completed square and the minimizing competitor. -/
theorem proximal_value_strong_convex {f : V → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (hfσ : ConvexOn ℝ univ (fun y => f y - σ * ‖y‖ ^ 2)) {p : V → V}
    (hp : ∀ x, IsMinOn (proximalCost f τ x) univ (p x)) :
    ConvexOn ℝ univ (fun x => proximalCost f τ x (p x) - (σ / (1 + 2 * τ * σ)) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ a b ha hb hab
  let k := 1 / (1 + 2 * τ * σ)
  let c := (1 + 2 * τ * σ) / (2 * τ)
  let s := σ / (1 + 2 * τ * σ)
  let xw := a • x + b • z
  let yw := a • p x + b • p z
  have hmin : proximalCost f τ xw (p xw) ≤ proximalCost f τ xw yw := hp xw (mem_univ _)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hrewrite : yw - k • xw = a • (p x - k • x) + b • (p z - k • z) := by
    dsimp only [xw, yw]
    rw [smul_add, smul_sub, smul_sub, smul_comm a k x, smul_comm b k z]
    abel
  have hquad : ‖yw - k • xw‖ ^ 2 ≤
      a * ‖p x - k • x‖ ^ 2 + b * ‖p z - k • z‖ ^ 2 := by
    rw [hrewrite]
    exact norm_sq_le_weighted _ _ ha hb hab
  have hconv := hfσ.2 (mem_univ (p x)) (mem_univ (p z)) ha hb hab
  change proximalCost f τ xw (p xw) - s * ‖xw‖ ^ 2 ≤
    a * (proximalCost f τ x (p x) - s * ‖x‖ ^ 2) +
      b * (proximalCost f τ z (p z) - s * ‖z‖ ^ 2)
  calc
    _ ≤ proximalCost f τ xw yw - s * ‖xw‖ ^ 2 := sub_le_sub_right hmin _
    _ = (f yw - σ * ‖yw‖ ^ 2) + c * ‖yw - k • xw‖ ^ 2 :=
      proximalCost_complete_square f hτ hσ xw yw
    _ ≤ a * (f (p x) - σ * ‖p x‖ ^ 2) + b * (f (p z) - σ * ‖p z‖ ^ 2) +
        c * (a * ‖p x - k • x‖ ^ 2 + b * ‖p z - k • z‖ ^ 2) :=
      add_le_add hconv (mul_le_mul_of_nonneg_left hquad hc)
    _ = a * ((f (p x) - σ * ‖p x‖ ^ 2) + c * ‖p x - k • x‖ ^ 2) +
        b * ((f (p z) - σ * ‖p z‖ ^ 2) + c * ‖p z - k • z‖ ^ 2) := by ring
    _ = _ := by
      rw [← show proximalCost f τ x (p x) - s * ‖x‖ ^ 2 =
          (f (p x) - σ * ‖p x‖ ^ 2) + c * ‖p x - k • x‖ ^ 2 from
            proximalCost_complete_square f hτ hσ x (p x),
        ← show proximalCost f τ z (p z) - s * ‖z‖ ^ 2 =
          (f (p z) - σ * ‖p z‖ ^ 2) + c * ‖p z - k • z‖ ^ 2 from
            proximalCost_complete_square f hτ hσ z (p z)]

end FatSingularSets
