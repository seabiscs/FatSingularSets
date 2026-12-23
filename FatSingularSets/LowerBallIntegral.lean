module

public import FatSingularSets.SharpExponent
public import FatSingularSets.ProductHausdorff
public import FatSingularSets.Variational
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Displaced ball estimates in the second-derivative obstruction

Step 1 of Proposition 8.3, from the two-sided gradient bound to (lowerD2),
conditional on the scalar norm Poincaré estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace FatSingularSets

/-- Transverse displacement by a unit vector has distance equal to the
displacement from a subset of its perpendicular hyperplane. -/
theorem infDist_add_smul_unit_of_orthogonal {P : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    {C : Set P} {y e : P} (hy : y ∈ C) (he : ‖e‖ = 1)
    (horth : ∀ z ∈ C, ⟪e, y - z⟫_ℝ = 0) {t : ℝ} (ht : 0 ≤ t) :
    infDist (y + t • e) C = t := by
  apply le_antisymm
  · apply (infDist_le_dist_of_mem hy).trans
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht]
  · apply (le_infDist ⟨y, hy⟩).mpr
    intro z hz
    rw [dist_eq_norm]
    have hinner : ⟪e, y + t • e - z⟫_ℝ = t := by
      rw [show y + t • e - z = (y - z) + t • e by abel,
        inner_add_right, horth z hz, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one, zero_add]
    simpa only [hinner, he, one_mul] using real_inner_le_norm e (y + t • e - z)

/-- Distance bounds on a ball displaced transversely from the singular set.
The map `p` represents projection onto the first three coordinates. -/
theorem infDist_projection_displaced_ball {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (p : E →L[ℝ] P) (hp : LipschitzWith 1 p)
    {C : Set P} {y e : E} (hy : p y ∈ C) (he : ‖p e‖ = 1)
    (horth : ∀ z ∈ C, ⟪p e, p y - z⟫_ℝ = 0) {t ρ : ℝ} (ht : 0 ≤ t)
    {x : E} (hx : x ∈ ball (y + t • e) ρ) :
    t - ρ ≤ infDist (p x) C ∧ infDist (p x) C ≤ t + ρ := by
  have hc : infDist (p (y + t • e)) C = t := by
    rw [map_add, map_smul]
    exact infDist_add_smul_unit_of_orthogonal hy he horth ht
  have hpx : dist (p x) (p (y + t • e)) ≤ dist x (y + t • e) := by
    simpa only [NNReal.coe_one, one_mul] using hp.dist_le_mul x (y + t • e)
  have hdist : |infDist (p x) C - t| ≤ dist (p x) (p (y + t • e)) := by
    have := (lipschitz_infDist_pt C).dist_le_mul (p x) (p (y + t • e))
    simpa only [Real.dist_eq, hc, NNReal.coe_one, one_mul] using this
  have h := abs_le.mp (hdist.trans hpx)
  have hx' := mem_ball.mp hx
  constructor <;> linarith only [h.1, h.2, hx']

/-- The two displaced balls are contained in the larger comparison ball. -/
theorem displaced_balls_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y e : E} (he : ‖e‖ = 1) {r M : ℝ} (hr : 0 < r) (hM : 2 ≤ M) :
    ball (y + r • e) (r / 4) ⊆ ball y (2 * M * r) ∧
      ball (y + (M * r) • e) (r / 4) ⊆ ball y (2 * M * r) := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hMr : 0 ≤ M * r := mul_nonneg hM0 hr.le
  have hscale := mul_le_mul_of_nonneg_right hM hr.le
  have hdist (t : ℝ) (ht : 0 ≤ t) : dist (y + t • e) y = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht]
  constructor
  · intro x hx
    have htri := dist_triangle x (y + r • e) y
    rw [hdist r hr.le] at htri
    exact mem_ball.mpr (by linarith only [htri, mem_ball.mp hx, hscale, hr])
  · intro x hx
    have htri := dist_triangle x (y + (M * r) • e) y
    rw [hdist (M * r) hMr] at htri
    exact mem_ball.mpr (by linarith only [htri, mem_ball.mp hx, hscale, hr])

/-- Existence of the dilation factor used to separate the two gradient sizes. -/
theorem exists_displaced_ball_factor {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ M : ℝ, 2 ≤ M ∧ c * (M - 1 / 4) ^ (-α) ≤ ((5 / 4 : ℝ) ^ (-α) / c) / 2 := by
  let A := (5 / 4 : ℝ) ^ (-α) / c
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hc
  have hlim := tendsto_rpow_neg_atTop hα
  have hsmall := (tendsto_order.mp hlim).2 (A / (2 * c)) (by positivity)
  obtain ⟨t, ht, hpow⟩ := ((eventually_ge_atTop (7 / 4 : ℝ)).and hsmall).exists
  refine ⟨t + 1 / 4, by linarith only [ht], ?_⟩
  rw [add_sub_cancel_right]
  have h := (lt_div_iff₀ (by positivity : 0 < 2 * c)).mp hpow
  change c * t ^ (-α) ≤ A / 2
  linarith only [h]

private theorem inverse_power_bound_eq {d c α : ℝ} (hd : 0 ≤ d) :
    1 / (c * d ^ α) = d ^ (-α) / c := by
  rw [Real.rpow_neg hd, one_div, mul_inv, div_eq_mul_inv, mul_comm]

/-- The power bound applied in the two displaced balls gives the two
separated pointwise bounds used in Proposition 8.3. -/
theorem norm_bounds_displaced_balls {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (p : E →L[ℝ] P) (hp : LipschitzWith 1 p)
    {C : Set P} {y e : E} (hy : p y ∈ C) (he : ‖p e‖ = 1)
    (horth : ∀ z ∈ C, ⟪p e, p y - z⟫_ℝ = 0)
    {c α r M d₀ : ℝ} (hc : 0 < c) (hα : 0 < α) (hr : 0 < r) (hM : 2 ≤ M)
    (hR : 4 * M * r ≤ d₀)
    (hMsmall : c * (M - 1 / 4) ^ (-α) ≤ ((5 / 4 : ℝ) ^ (-α) / c) / 2)
    {g : E → ℝ}
    (hblow : ∀ x ∈ ball (y + r • e) (r / 4) ∪ ball (y + (M * r) • e) (r / 4),
      0 < infDist (p x) C → infDist (p x) C ≤ d₀ →
      1 / (c * infDist (p x) C ^ α) ≤ g x ∧ g x ≤ c * infDist (p x) C ^ (-α)) :
    let A := (5 / 4 : ℝ) ^ (-α) / c
    (∀ x ∈ ball (y + r • e) (r / 4), A * r ^ (-α) ≤ g x) ∧
    (∀ x ∈ ball (y + (M * r) • e) (r / 4), g x ≤ (A / 2) * r ^ (-α)) := by
  have hMr : 2 * r ≤ M * r := mul_le_mul_of_nonneg_right hM hr.le
  constructor
  · intro x hx
    obtain ⟨hl, hu⟩ :=
      infDist_projection_displaced_ball p hp hy he horth hr.le hx
    have hdpos : 0 < infDist (p x) C := by linarith only [hl, hr]
    have hd : infDist (p x) C ≤ d₀ := by linarith only [hu, hR, hMr, hr]
    have h := (hblow x (Or.inl hx) hdpos hd).1
    rw [inverse_power_bound_eq hdpos.le] at h
    apply le_trans _ h
    have hbound : infDist (p x) C ≤ (5 / 4) * r := by linarith only [hu]
    have hlower := Real.rpow_le_rpow_of_nonpos hdpos hbound (neg_nonpos.mpr hα.le)
    rw [Real.mul_rpow (by norm_num) hr.le] at hlower
    calc
      _ = ((5 / 4 : ℝ) ^ (-α) * r ^ (-α)) / c := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlower hc.le
  · intro x hx
    have hMr0 : 0 ≤ M * r := by linarith only [hMr, hr]
    obtain ⟨hl, hu⟩ :=
      infDist_projection_displaced_ball p hp hy he horth hMr0 hx
    have hdist : (M - 1 / 4) * r ≤ infDist (p x) C := by linarith only [hl]
    have hMp : 0 < M - 1 / 4 := by linarith only [hM]
    have hdpos : 0 < infDist (p x) C := (mul_pos hMp hr).trans_le hdist
    have hd : infDist (p x) C ≤ d₀ := by linarith only [hu, hR, hMr, hr]
    have h := (hblow x (Or.inr hx) hdpos hd).2
    have hupper := Real.rpow_le_rpow_of_nonpos (mul_pos hMp hr) hdist (neg_nonpos.mpr hα.le)
    rw [Real.mul_rpow hMp.le hr.le] at hupper
    calc
      g x ≤ c * infDist (p x) C ^ (-α) := h
      _ ≤ c * ((M - 1 / 4) ^ (-α) * r ^ (-α)) := mul_le_mul_of_nonneg_left hupper hc.le
      _ = (c * (M - 1 / 4) ^ (-α)) * r ^ (-α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMsmall (Real.rpow_nonneg hr.le _)


/-- Two pointwise bounds separated by twice a gap force at least that
gap from any fixed comparison value on one of the two sets. -/
theorem oscillation_on_one_set_of_separator {X : Type*} {f : X → ℝ} {U W : Set X}
    {a k : ℝ} (hU : ∀ x ∈ U, 2 * k ≤ f x) (hW : ∀ x ∈ W, f x ≤ k) :
    (∀ x ∈ U, k / 2 ≤ |f x - a|) ∨ ∀ x ∈ W, k / 2 ≤ |f x - a| := by
  by_cases ha : a ≤ 3 * k / 2
  · left
    intro x hx
    exact (show k / 2 ≤ f x - a by linarith only [ha, hU x hx]).trans (le_abs_self _)
  · right
    intro x hx
    exact (show k / 2 ≤ -(f x - a) by linarith only [ha, hW x hx]).trans (neg_le_abs _)

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem volume_real_small_ball (z : E) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z (r / 4)) =
      r ^ Module.finrank ℝ E * volume.real (ball (0 : E) (1 / 4)) := by
  rw [Measure.real_def, div_eq_mul_inv,
    Measure.addHaar_ball_mul_of_pos volume z hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← one_div]
  rfl

/-- Lower bound the oscillation integral by integrating on one displaced
subball. The comparison value can in particular be the large ball average. -/
theorem integral_oscillation_ge_of_displaced_balls
    {g : E → ℝ} {y e : E} (he : ‖e‖ = 1) {r M q k a : ℝ}
    (hr : 0 < r) (hM : 2 ≤ M) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (hU : ∀ x ∈ ball (y + r • e) (r / 4), 2 * k ≤ g x)
    (hW : ∀ x ∈ ball (y + (M * r) • e) (r / 4), g x ≤ k)
    (hInt : IntegrableOn (fun x => |g x - a| ^ q) (ball y (2 * M * r))) :
    r ^ Module.finrank ℝ E * volume.real (ball (0 : E) (1 / 4)) * (k / 2) ^ q ≤
      ∫ x in ball y (2 * M * r), |g x - a| ^ q := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let big := ball y (2 * M * r)
  have hOnSubball (z : E) (hsub : ball z (r / 4) ⊆ big)
      (hgap : ∀ x ∈ ball z (r / 4), k / 2 ≤ |g x - a|) :
      r ^ Module.finrank ℝ E * volume.real (ball (0 : E) (1 / 4)) * (k / 2) ^ q ≤
        ∫ x in big, |g x - a| ^ q := by
    have := Fact.mk (measure_ball_lt_top (μ := volume) (x := z) (r := r / 4))
    calc
      _ = ∫ _ in ball z (r / 4), (k / 2) ^ q := by
        rw [setIntegral_const, smul_eq_mul, volume_real_small_ball z hr]
      _ ≤ ∫ x in ball z (r / 4), |g x - a| ^ q := by
        exact setIntegral_mono_on (integrable_const _) (hInt.mono_set hsub) measurableSet_ball
          (fun x hx => Real.rpow_le_rpow (by positivity) (hgap x hx) hq)
      _ ≤ _ := setIntegral_mono_set hInt
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        hsub.eventuallyLE
  obtain ⟨hsubU, hsubW⟩ := displaced_balls_subset he hr hM
  rcases oscillation_on_one_set_of_separator (a := a) hU hW with h | h
  · exact hOnSubball _ hsubU h
  · exact hOnSubball _ hsubW h

private theorem scale_secondDerivative_bound {n : ℕ} {r q α L P B U J : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hP : 0 < P) (hB : 0 < B) (hU : 0 < U)
    (h : r ^ n * B * (U * r ^ (-α)) ^ q ≤ P * (L * r) ^ q * J) :
    r ^ ((n : ℝ) - q * (1 + α)) / max 1 (P * L ^ q / (B * U ^ q)) ≤ J := by
  let D := B * U ^ q
  have hD : 0 < D := mul_pos hB (Real.rpow_pos_of_pos hU _)
  let κ := P * L ^ q / D
  have hκ : 0 < κ := div_pos (mul_pos hP (Real.rpow_pos_of_pos hL _)) hD
  have hell :
      (D * r ^ q) * r ^ ((n : ℝ) - q * (1 + α)) =
        r ^ n * B * (U * r ^ (-α)) ^ q := by
    rw [mul_assoc, ← Real.rpow_add hr, Real.mul_rpow hU.le (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ← Real.rpow_natCast,
      show q + ((n : ℝ) - q * (1 + α)) = (n : ℝ) + -α * q by ring, Real.rpow_add hr]
    simp only [D]
    ring
  have helr : (D * r ^ q) * (κ * J) = P * (L * r) ^ q * J := by
    rw [Real.mul_rpow hL.le hr.le]
    dsimp only [κ]
    field_simp
  have hnormalized : r ^ ((n : ℝ) - q * (1 + α)) ≤ κ * J := by
    apply le_of_mul_le_mul_left (a := D * r ^ q) ?_ (mul_pos hD (Real.rpow_pos_of_pos hr _))
    rwa [hell, helr]
  have hdiv : r ^ ((n : ℝ) - q * (1 + α)) / κ ≤ J :=
    (div_le_iff₀ hκ).mpr (hnormalized.trans_eq (mul_comm κ J))
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) hκ (le_max_right _ _)).trans hdiv

/-- Step 1 of Proposition 8.3, conditional on the ball Poincaré comparison
for the scalar gradient norm `g` against the second-derivative density `f`.
The conclusion has the uniform constants and the dilated radii in (lowerD2). -/
theorem lower_secondDerivative_integral_of_ball_poincare {P : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (p : E →L[ℝ] P) (hp : LipschitzWith 1 p)
    {C : Set P} {Y : Set E} {e : E} (he : ‖e‖ = 1) (hpe : ‖p e‖ = 1)
    (hY : ∀ y ∈ Y, p y ∈ C ∧ ‖y‖ < 5 / 4)
    (horth : ∀ y ∈ Y, ∀ z ∈ C, ⟪p e, p y - z⟫_ℝ = 0)
    {c α d₀ q P₀ : ℝ} (hc : 1 ≤ c) (hα : 0 < α)
    (hd₁ : d₀ ≤ 1) (hq : 1 ≤ q) (hP₀ : 0 < P₀) {g f : E → ℝ}
    (hglp : MemLp g (ENNReal.ofReal q) (volume.restrict (ball 0 2)))
    (hblow : ∀ x ∈ ball (0 : E) 2, 0 < infDist (p x) C → infDist (p x) C ≤ d₀ →
      1 / (c * infDist (p x) C ^ α) ≤ g x ∧ g x ≤ c * infDist (p x) C ^ (-α))
    (hPoincare : ∀ (y : E) (R : ℝ), 0 < R → ball y R ⊆ ball 0 2 →
      ∃ a : ℝ, (∫ x in ball y R, |g x - a| ^ q) ≤ P₀ * R ^ q * (∫ x in ball y R, f x)) :
    ∃ M C₅ : ℝ, 2 ≤ M ∧ 1 ≤ C₅ ∧
      ∀ y ∈ Y, ∀ r : ℝ, 0 < r → r ≤ d₀ / (4 * M) →
        r ^ ((Module.finrank ℝ E : ℝ) - q * (1 + α)) / C₅ ≤
          ∫ x in ball y (2 * M * r), f x := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨M, hM, hMsmall⟩ := exists_displaced_ball_factor hc' hα
  have hM' : 0 < M := by linarith only [hM]
  let L := 2 * M
  have hL : 0 < L := by positivity
  let B := volume.real (ball (0 : E) (1 / 4))
  let U := ((5 / 4 : ℝ) ^ (-α) / c) / 4
  have hU₀ : 0 < U := div_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hc') (by norm_num)
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hB : 0 < B := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1 / 4)).ne'
    (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1 / 4)).ne
  refine ⟨M, max 1 (P₀ * L ^ q / (B * U ^ q)), hM, le_max_left _ _, ?_⟩
  intro y hy r hr hr'
  have hR : 4 * M * r ≤ d₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr'
  let big := ball y (L * r)
  have hbig : big ⊆ ball 0 2 := by
    intro x hx
    have htri := dist_triangle x y 0
    rw [dist_zero_right y] at htri
    change dist x y < 2 * M * r at hx
    exact mem_ball.mpr (by linarith only [htri, hx, (hY y hy).2, hR, hd₁])
  obtain ⟨a, ha⟩ := hPoincare y (L * r) (mul_pos hL hr) hbig
  obtain ⟨hs₁, hs₂⟩ := displaced_balls_subset he hr hM
  obtain ⟨hg₁, hg₂⟩ := norm_bounds_displaced_balls p hp (hY y hy).1 hpe (horth y hy)
    hc' hα hr hM hR hMsmall fun x hx =>
      hblow x (hbig ((union_subset hs₁ hs₂) hx))
  have := Fact.mk (measure_ball_lt_top (μ := volume) (x := y) (r := L * r))
  have hgp : MemLp g (ENNReal.ofReal q) (volume.restrict big) :=
    hglp.mono_measure (Measure.restrict_mono hbig le_rfl)
  have hint : IntegrableOn (fun x => |g x - a| ^ q) big := by
    have h := (hgp.sub (memLp_const a)).integrable_norm_rpow'
    change Integrable (fun x => |g x - a| ^ q) ((volume : Measure E).restrict big)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith only [hq])] using h
  have hK : 0 ≤ 2 * U * r ^ (-α) := by positivity
  have hnear (x : E) (hx : x ∈ ball (y + r • e) (r / 4)) :
      2 * (2 * U * r ^ (-α)) ≤ g x := by
    have hl := hg₁ x hx
    dsimp only [U]
    linarith only [hl]
  have hfar (x : E) (hx : x ∈ ball (y + (M * r) • e) (r / 4)) :
      g x ≤ 2 * U * r ^ (-α) := by
    have hu := hg₂ x hx
    dsimp only [U]
    linarith only [hu]
  have hosc := integral_oscillation_ge_of_displaced_balls he hr hM
    (zero_le_one.trans hq) hK hnear hfar hint
  rw [show 2 * U * r ^ (-α) / 2 = U * r ^ (-α) by ring] at hosc
  exact scale_secondDerivative_bound hr hL hP₀ hB hU₀ (hosc.trans ha)

end Integration


/-- A vector-valued ball Poincaré comparison implies the scalar comparison
for its norm, with no weak chain rule needed. -/
theorem integral_norm_oscillation_le_vector_oscillation {X F : Type*}
    [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → F} {q : ℝ} (hq : 0 ≤ q) (hG : MemLp G (ENNReal.ofReal q) μ)
    (a : F) :
    (∫ x, |‖G x‖ - ‖a‖| ^ q ∂μ) ≤ ∫ x, ‖G x - a‖ ^ q ∂μ := by
  have h₁ := (hG.norm.sub (memLp_const ‖a‖)).integrable_norm_rpow'
  have h₂ := (hG.sub (memLp_const a)).integrable_norm_rpow'
  exact integral_mono
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply, ENNReal.toReal_ofReal hq] using h₁)
    (by simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hq] using h₂)
    (fun x => Real.rpow_le_rpow (abs_nonneg _) (abs_norm_sub_norm_le (G x) a) hq)

/-- The Euclidean coordinate form of (lowerD2) on the transverse cylinder
over a subset of the third-coordinate axis. The ball Poincaré comparison
is stated for the vector-valued gradient representative itself. -/
theorem lower_secondDerivative_integral_on_cantor_cylinder
    {n : ℕ} (hn : 3 ≤ n) {F : Type*} [NormedAddCommGroup F]
    {C : Set (Euclidean 3)}
    (hC : C ⊆ closedBall (0 : Euclidean 3) (2 / 3))
    (hline : C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))))
    {c α d₀ q P₀ : ℝ} (hc : 1 ≤ c) (hα : 0 < α) (hd₁ : d₀ ≤ 1) (hq : 1 ≤ q)
    (hP₀ : 0 < P₀) {G : Euclidean n → F} {f : Euclidean n → ℝ}
    (hGlp : MemLp G (ENNReal.ofReal q) (volume.restrict (ball 0 2)))
    (hblow : ∀ x ∈ ball (0 : Euclidean n) 2,
      0 < infDist (firstThree hn x) C → infDist (firstThree hn x) C ≤ d₀ →
      1 / (c * infDist (firstThree hn x) C ^ α) ≤ ‖G x‖ ∧
        ‖G x‖ ≤ c * infDist (firstThree hn x) C ^ (-α))
    (hPoincare : ∀ (y : Euclidean n) (R : ℝ), 0 < R → ball y R ⊆ ball 0 2 →
      ∃ a : F, (∫ x in ball y R, ‖G x - a‖ ^ q) ≤ P₀ * R ^ q * (∫ x in ball y R, f x)) :
    ∃ M C₅ : ℝ, 2 ≤ M ∧ 1 ≤ C₅ ∧
      ∀ y : Euclidean n, firstThree hn y ∈ C → ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1 →
        ∀ r : ℝ, 0 < r → r ≤ d₀ / (4 * M) →
          r ^ ((n : ℝ) - q * (1 + α)) / C₅ ≤ ∫ x in ball y (2 * M * r), f x := by
  let S := splitEuclideanAtThree hn
  let p := (WithLp.fstL 2 ℝ (Euclidean 3) (Euclidean (n - 3))).comp S.toContinuousLinearMap
  have hp_eq (x : Euclidean n) : p x = firstThree hn x :=
    PiLp.ext (splitEuclideanAtThree_fst_apply hn x)
  have hp : LipschitzWith 1 p := LipschitzWith.of_dist_le_mul fun x y => by
    change dist (S x).fst (S y).fst ≤ (1 : ℝ≥0) * dist x y
    simpa only [NNReal.coe_one, one_mul, S.isometry.dist_eq] using WithLp.dist_fst_le (S x) (S y)
  let e₁ : Euclidean 3 := PiLp.single 2 (0 : Fin 3) 1
  let e := S.symm (WithLp.toLp 2 (e₁, (0 : Euclidean (n - 3))))
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he : ‖e‖ = 1 := by
    simpa only [e, LinearIsometryEquiv.norm_map, WithLp.norm_toLp_fst] using he₁
  have hpe_eq : p e = e₁ := by
    change (S (S.symm (WithLp.toLp 2 (e₁, (0 : Euclidean (n - 3)))))).fst = e₁
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hpe : ‖p e‖ = 1 := hpe_eq ▸ he₁
  let Y := {y : Euclidean n | firstThree hn y ∈ C ∧ ‖(S y).snd‖ ≤ 1}
  have hY (y : Euclidean n) (hy : y ∈ Y) : p y ∈ C ∧ ‖y‖ < 5 / 4 := by
    refine ⟨(hp_eq y).symm ▸ hy.1, ?_⟩
    have hxp : ‖(S y).fst‖ ≤ 2 / 3 := by
      change ‖p y‖ ≤ 2 / 3
      rw [hp_eq]
      simpa only [dist_zero_right] using mem_closedBall.mp (hC hy.1)
    have hnorm := WithLp.prod_norm_sq_eq_of_L2 (S y)
    rw [LinearIsometryEquiv.norm_map] at hnorm
    have h₁ : ‖(S y).fst‖ ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
      nlinarith only [hxp, norm_nonneg (S y).fst]
    have h₂ : ‖(S y).snd‖ ^ 2 ≤ (1 : ℝ) := by
      nlinarith only [hy.2, norm_nonneg (S y).snd]
    nlinarith only [hnorm, h₁, h₂, norm_nonneg y]
  have horth (y : Euclidean n) (hy : y ∈ Y) (z : Euclidean 3) (hz : z ∈ C) :
      ⟪p e, p y - z⟫_ℝ = 0 := by
    obtain ⟨b, hb⟩ := hline (hY y hy).1
    obtain ⟨a, ha⟩ := hline hz
    rw [hpe_eq, ← hb, ← ha, ← sub_smul]
    simp [e₁, EuclideanSpace.inner_single_left]
  have hP (y : Euclidean n) (R : ℝ) (hR : 0 < R) (hsub : ball y R ⊆ ball 0 2) :
      ∃ a : ℝ, (∫ x in ball y R, |‖G x‖ - a| ^ q) ≤ P₀ * R ^ q * (∫ x in ball y R, f x) := by
    obtain ⟨a, ha⟩ := hPoincare y R hR hsub
    have := Fact.mk (measure_ball_lt_top (μ := volume) (x := y) (r := R))
    exact ⟨‖a‖, (integral_norm_oscillation_le_vector_oscillation (zero_le_one.trans hq)
      (hGlp.mono_measure (Measure.restrict_mono hsub le_rfl)) a).trans ha⟩
  have hb (x : Euclidean n) (hx : x ∈ ball 0 2) (hpos : 0 < infDist (p x) C)
      (hd : infDist (p x) C ≤ d₀) :
      1 / (c * infDist (p x) C ^ α) ≤ ‖G x‖ ∧
        ‖G x‖ ≤ c * infDist (p x) C ^ (-α) := by
    simpa only [← hp_eq x] using
      hblow x hx (by rwa [← hp_eq x]) (by rwa [← hp_eq x])
  obtain ⟨M, C₅, hM, hC₅, hbound⟩ :=
    lower_secondDerivative_integral_of_ball_poincare p hp he hpe hY horth hc hα hd₁ hq hP₀
      hGlp.norm hb hP
  refine ⟨M, C₅, hM, hC₅, fun y hy hys r hr hr' => ?_⟩
  simpa only [finrank_euclideanSpace_fin] using hbound y ⟨hy, hys⟩ r hr hr'

/-- Proposition 8.3's strict exponent deduction on the Cantor cylinder,
given the ball Poincaré estimate for the gradient and the cylinder geometry. -/
theorem sharp_exponent_of_cantor_cylinder_poincare
    {n : ℕ} (hn : 3 ≤ n) {F : Type*} [NormedAddCommGroup F] {C : Set (Euclidean 3)}
    (hC : C ⊆ closedBall (0 : Euclidean 3) (2 / 3))
    (hline : C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))))
    {s c α d₀ q P₀ : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hα : 0 < α)
    (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ 1) (hq : 1 ≤ q) (hP₀ : 0 < P₀)
    {A : Set (Euclidean n)} (hA : IsCompact A) (hnul : volume A = 0)
    (hpos : 0 < μH[(n - 3 : ℕ) + s] A)
    (hgeom : ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1)
    {G : Euclidean n → F} {f : Euclidean n → ℝ}
    (hGlp : MemLp G (ENNReal.ofReal q) (volume.restrict (ball 0 2)))
    (hf : IntegrableOn f (ball 0 2)) (hf₀ : 0 ≤ᵐ[volume.restrict (ball 0 2)] f)
    (hblow : ∀ x ∈ ball (0 : Euclidean n) 2,
      0 < infDist (firstThree hn x) C → infDist (firstThree hn x) C ≤ d₀ →
      1 / (c * infDist (firstThree hn x) C ^ α) ≤ ‖G x‖ ∧
        ‖G x‖ ≤ c * infDist (firstThree hn x) C ^ (-α))
    (hPoincare : ∀ (y : Euclidean n) (R : ℝ), 0 < R → ball y R ⊆ ball 0 2 →
      ∃ a : F, (∫ x in ball y R, ‖G x - a‖ ^ q) ≤ P₀ * R ^ q * (∫ x in ball y R, f x)) :
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  obtain ⟨M, C₅, hM, hC₅, hmass⟩ :=
    lower_secondDerivative_integral_on_cantor_cylinder hn hC hline hc hα hd₁ hq hP₀
      hGlp hblow hPoincare
  let ν := (volume : Measure (Euclidean n)).restrict (ball 0 2)
  have hνnull : ν A = 0 := le_antisymm ((Measure.restrict_le_self (μ := volume) A).trans_eq hnul) bot_le
  have hM₀ : 0 < M := by linarith only [hM]
  refine sharp_exponent_of_lower_secondDerivative_integral ν hA hνnull hf hf₀ hn hs hα hpos
    (R := d₀ / (4 * M)) (L := 2 * M) (C := C₅)
    (by positivity)
    (by linarith) (by linarith) ?_
  intro y hy r hr hrsmall
  have ⟨hyC, hyS⟩ := hgeom y hy
  have hy₁ : ‖(splitEuclideanAtThree hn y).fst‖ ≤ 2 / 3 := by
    have heq : (splitEuclideanAtThree hn y).fst = firstThree hn y :=
      PiLp.ext (splitEuclideanAtThree_fst_apply hn y)
    rw [heq]
    simpa only [dist_zero_right] using mem_closedBall.mp (hC hyC)
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 (splitEuclideanAtThree hn y)
  rw [LinearIsometryEquiv.norm_map] at hnorm
  have hy₂ : ‖y‖ < 5 / 4 := by
    have h₁ : ‖(splitEuclideanAtThree hn y).fst‖ ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy₁ 2
    have h₂ : ‖(splitEuclideanAtThree hn y).snd‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hyS 2
    nlinarith only [hnorm, h₁, h₂, norm_nonneg y]
  have hr₂ : (2 * M) * r ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by linarith only [hM] : 0 < 4 * M)).mp hrsmall
    linarith only [hh, hd₁]
  have hsub : ball y (2 * M * r) ⊆ ball (0 : Euclidean n) 2 := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    have h := dist_triangle x y (0 : Euclidean n)
    rw [dist_zero_right, dist_zero_right] at h
    linarith only [h, mem_ball.mp hx, hr₂, hy₂]
  dsimp only [ν]
  rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hsub]
  exact hmass y hyC hyS r hr hrsmall

end FatSingularSets
