module

public import FatSingularSets.CantorMeasure
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Hausdorff measure estimates for products

The product-measure argument following Lemma 8.2. The ordinary product
metric is the maximum of the two distances. The estimate also transfers
to the Euclidean product metric.
-/

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal

namespace FatSingularSets

/-- Two ball mass estimates imply positive Hausdorff measure of a product
of sets of positive mass. -/
theorem hausdorff_measure_prod_pos_of_ball_mass {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hμ : ∀ (x : X) (ρ : ℝ), 0 < ρ →
      μ (ball x ρ) ≤ ENNReal.ofReal a * ENNReal.ofReal ρ ^ s)
    (hν : ∀ (y : Y) (ρ : ℝ), 0 < ρ →
      ν (ball y ρ) ≤ ENNReal.ofReal b * ENNReal.ofReal ρ ^ t)
    {A : Set X} {B : Set Y} (hA : 0 < μ A) (hB : 0 < ν B) :
    0 < μH[s + t] (A ×ˢ B) := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hab : 1 ≤ a * b := by nlinarith only [ha, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hball (z : X × Y) (ρ : ℝ) (hρ : 0 < ρ) :
      (μ.prod ν) (ball z ρ) ≤ ENNReal.ofReal (a * b) * ENNReal.ofReal ρ ^ (s + t) := by
    rcases z with ⟨x, y⟩
    rw [← ball_prod_same, Measure.prod_prod, ENNReal.ofReal_mul ha0,
      ENNReal.rpow_add_of_nonneg s t hs ht]
    exact (mul_le_mul' (hμ x ρ hρ) (hν y ρ hρ)).trans_eq (by ac_rfl)
  have hlower := hausdorff_measure_lower_bound (μ.prod ν) hst hab hball (A ×ˢ B)
  have hpos : 0 < (μ.prod ν) (A ×ˢ B) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hA.ne' hB.ne'
  have htop : (2 : ℝ≥0∞) ^ (s + t) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hst.le (by norm_num)
  exact (ENNReal.div_pos hpos.ne' (ENNReal.mul_ne_top htop ENNReal.ofReal_ne_top)).trans_le hlower

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable [MeasurableSpace V] [BorelSpace V]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [MeasureSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable [IsAddHaarMeasure (volume : Measure Y)]

/-- The lower estimate in (misura) on the product of the Cantor set and the
closed unit ball in the extra variables, in the maximum product metric. -/
theorem hausdorff_measure_cantor_prod_closedBall_pos (e : V) (he : ‖e‖ = 1)
    {m : ℕ} {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    0 < μH[s + Module.finrank ℝ Y]
      (cantorNested R (lengthScale s m) (iterationCenter e m) ×ˢ closedBall (0 : Y) 1) := by
  let r := lengthScale s m
  let C := cantorNested R r (iterationCenter e m)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hm0 _
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (show 1 < m by omega))
    (div_neg_of_neg_of_pos (by norm_num) hs)
  obtain ⟨_, hC, _⟩ := nested_cantor_properties e he (s := s) hm hR hchoice
  obtain ⟨μ, hμ, hμcompl, hμball⟩ :=
    exists_nested_cantor_probability e he hs hα hm hR hchoice
  have hmass : μ C = 1 := (prob_compl_eq_zero_iff hC.isClosed.measurableSet).mp hμcompl
  have hpow : 1 ≤ r ^ (-s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hrlt.le
    (neg_nonpos.mpr hs.le)
  let : ProperSpace Y := FiniteDimensional.proper ℝ Y
  let ν : Measure Y := volume.restrict (ball 0 1)
  have hvolpos : 0 < volume (ball (0 : Y) 1) := measure_ball_pos volume _ zero_lt_one
  have hvolfin : volume (ball (0 : Y) 1) ≠ ⊤ := (measure_ball_lt_top).ne
  let b := max 1 (volume (ball (0 : Y) 1)).toReal
  have hvol : volume (ball (0 : Y) 1) ≤ ENNReal.ofReal b := by
    calc
      _ = ENNReal.ofReal (volume (ball (0 : Y) 1)).toReal := (ENNReal.ofReal_toReal hvolfin).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hνpos : 0 < ν (closedBall 0 1) := by
    rw [Measure.restrict_apply measurableSet_closedBall,
      inter_eq_right.mpr ball_subset_closedBall]
    exact hvolpos
  refine hausdorff_measure_prod_pos_of_ball_mass μ ν (b := b) hs.le (by positivity)
    (by positivity) hpow (le_max_left _ _) ?_ ?_ (hmass ▸ zero_lt_one) hνpos
  · intro x ρ hρ
    rw [ENNReal.ofReal_rpow_of_pos hρ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    exact hμball x ρ hρ
  · intro y ρ hρ
    apply (Measure.restrict_le_self (μ := volume) (s := ball (0 : Y) 1) _).trans
    rw [addHaar_ball_of_pos volume y hρ, ENNReal.ofReal_pow hρ.le, ENNReal.rpow_natCast,
      mul_comm (ENNReal.ofReal b)]
    exact mul_le_mul' le_rfl hvol

/-- The lower bound persists after putting the Euclidean product metric on
the ambient product. -/
theorem hausdorff_measure_cantor_prodLp_closedBall_pos (e : V) (he : ‖e‖ = 1)
    {m : ℕ} {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    0 < μH[s + Module.finrank ℝ Y] (WithLp.toLp 2 ''
      (cantorNested R (lengthScale s m) (iterationCenter e m) ×ˢ closedBall (0 : Y) 1)) := by
  have hpos := hausdorff_measure_cantor_prod_closedBall_pos (Y := Y) e he hs hα hm hR hchoice
  have ht : 0 ≤ s + (Module.finrank ℝ Y : ℝ) := by positivity
  apply hpos.trans_le
  simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
    (WithLp.prod_antilipschitzWith_toLp 2 V Y).le_hausdorffMeasure_image ht
      (cantorNested R (lengthScale s m) (iterationCenter e m) ×ˢ closedBall (0 : Y) 1)


/-- A mesh cube in the sup norm on the extra coordinates. -/
private def meshCube (d : ℕ) (δ : ℝ) (w : Fin d → Fin ⌈4 / δ⌉₊) : Set (Fin d → ℝ) :=
  {z | ∀ i, z i ∈ Icc (-2 + (w i : ℕ) * δ) (-2 + ((w i : ℕ) + 1) * δ)}

private theorem ball_two_subset_iUnion_meshCube (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ball (0 : Fin d → ℝ) 2 ⊆ ⋃ w, meshCube d δ w := by
  intro z hz
  have hz' (i : Fin d) : |z i| < 2 := by
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using
      (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 2)).mp (mem_ball.mp hz) i
  let a (i : Fin d) := (z i + 2) / δ
  have ha (i : Fin d) : 0 ≤ a i :=
    div_nonneg (by linarith only [(abs_lt.mp (hz' i)).1]) hδ.le
  let w (i : Fin d) : Fin ⌈4 / δ⌉₊ :=
    ⟨⌊a i⌋₊,
      Nat.floor_lt_ceil_of_lt_of_pos ((div_lt_div_iff_of_pos_right hδ).mpr
        (by linarith only [(abs_lt.mp (hz' i)).2])) (by positivity)⟩
  refine mem_iUnion.mpr ⟨w, fun i => ⟨?_, ?_⟩⟩
  · have h := (le_div_iff₀ hδ).mp (Nat.floor_le (ha i))
    change (-2 : ℝ) + (⌊a i⌋₊ : ℝ) * δ ≤ z i
    linarith only [h]
  · have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (a i))
    change z i ≤ (-2 : ℝ) + ((⌊a i⌋₊ : ℝ) + 1) * δ
    linarith only [h]

private theorem ediam_meshCube_le (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (w : Fin d → Fin ⌈4 / δ⌉₊) :
    ediam (meshCube d δ w) ≤ ENNReal.ofReal δ := by
  apply ediam_le_of_forall_dist_le
  intro x hx y hy
  refine (dist_pi_le_iff hδ).mpr fun i => ?_
  rw [Real.dist_eq, abs_le]
  have hx' := hx i
  have hy' := hy i
  constructor <;> linarith only [hx'.1, hx'.2, hy'.1, hy'.2]


private theorem mesh_card_mul_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (⌈4 / δ⌉₊ : ℝ≥0∞) * ENNReal.ofReal δ ≤ 5 := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have hn := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ.le)).le hδ.le
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hn
  linarith only [hn, hδ']

/-- The upper estimate from the product of the cylinder cover with a grid
of cubes in the extra variables. -/
theorem hausdorff_measure_prod_ball_pi_le {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {m d : ℕ} {r s : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hs : 0 ≤ s)
    (hscale : (m : ℝ≥0∞) * ENNReal.ofReal r ^ s = 1)
    (C : Set X) (cylinder : (k : ℕ) → (Fin k → Fin m) → Set X)
    (hcover : ∀ k, C ⊆ ⋃ w, cylinder k w)
    (hdiam : ∀ k w, ediam (cylinder k w) ≤ 2 * ENNReal.ofReal (r ^ k)) :
    μH[s + d] (C ×ˢ ball (0 : Fin d → ℝ) 2) ≤ (2 : ℝ≥0∞) ^ (s + d : ℝ) * 5 ^ d := by
  classical
  let δ (k : ℕ) := r ^ k
  let N (k : ℕ) := ⌈4 / δ k⌉₊
  let I (k : ℕ) := (Fin k → Fin m) × (Fin d → Fin (N k))
  let D (k : ℕ) := 2 * ENNReal.ofReal (δ k)
  let A (k : ℕ) (u : I k) := cylinder k u.1 ×ˢ meshCube d (δ k) u.2
  have hδ (k : ℕ) : 0 < δ k := pow_pos hr _
  have hδ' (k : ℕ) : δ k ≤ 1 := pow_le_one₀ hr.le hr₁.le
  have hDlim : Tendsto D atTop (nhds 0) := by
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁)
    simpa only [D, δ, Function.comp_def, ENNReal.ofReal_zero, mul_zero] using
      (ENNReal.continuous_const_mul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).continuousAt.tendsto.comp hlim
  have hAcover (k : ℕ) : C ×ˢ ball (0 : Fin d → ℝ) 2 ⊆ ⋃ u, A k u := by
    intro z hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hcover k hz.1)
    obtain ⟨v, hv⟩ := mem_iUnion.mp (ball_two_subset_iUnion_meshCube d (hδ k) hz.2)
    exact mem_iUnion.mpr ⟨(w, v), ⟨hw, hv⟩⟩
  have hAdiam (k : ℕ) (u : I k) : ediam (A k u) ≤ D k := by
    apply ediam_le
    intro x hx y hy
    rw [Prod.edist_eq]
    refine max_le ?_ ?_
    · exact (edist_le_ediam_of_mem hx.1 hy.1).trans (hdiam k u.1)
    · apply (edist_le_ediam_of_mem hx.2 hy.2).trans
      apply (ediam_meshCube_le d (hδ k).le u.2).trans
      exact le_mul_of_one_le_left' (by norm_num)
  apply (Measure.hausdorffMeasure_le_liminf_sum (s + d) (C ×ˢ ball (0 : Fin d → ℝ) 2)
    D hDlim A (Eventually.of_forall hAdiam) (Eventually.of_forall hAcover)).trans
  refine liminf_le_of_le (h := fun a ha => ?_)
  obtain ⟨k, hk⟩ := ha.exists
  refine hk.trans ?_
  have hsd : (0 : ℝ) ≤ s + d := by positivity
  have hδs : (m : ℝ≥0∞) ^ k * ENNReal.ofReal (δ k) ^ s = 1 := by
    change (m : ℝ≥0∞) ^ k * ENNReal.ofReal (r ^ k) ^ s = 1
    rw [ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast (ENNReal.ofReal r) k,
      ← ENNReal.rpow_mul, mul_comm (k : ℝ) s, ENNReal.rpow_mul_natCast, ← mul_pow, hscale, one_pow]
  calc
    ∑ u : I k, ediam (A k u) ^ (s + d : ℝ) ≤
        ∑ _u : I k, D k ^ (s + d : ℝ) :=
      Finset.sum_le_sum fun u _ => ENNReal.rpow_le_rpow (hAdiam k u) hsd
    _ = (2 : ℝ≥0∞) ^ (s + d : ℝ) *
        ((m : ℝ≥0∞) ^ k * ENNReal.ofReal (δ k) ^ s) *
          ((N k : ℝ≥0∞) * ENNReal.ofReal (δ k)) ^ d := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, I, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, D,
        ENNReal.mul_rpow_of_nonneg _ _ hsd, ENNReal.rpow_add_of_nonneg _ _ hs (Nat.cast_nonneg d),
        ENNReal.rpow_natCast, mul_pow]
      ring
    _ ≤ _ := by
      rw [hδs, mul_one]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (mesh_card_mul_le (hδ k) (hδ' k)) d)


/-- Finiteness of the Hausdorff measure of the product with the ball of
radius two in the extra Euclidean variables. -/
theorem hausdorff_measure_cantor_prodLp_ball_lt_top {d m : ℕ}
    (e : V) (he : ‖e‖ = 1) {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    0 < μH[s + d] (WithLp.toLp 2 '' (cantorNested R (lengthScale s m) (iterationCenter e m) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
    μH[s + d] (WithLp.toLp 2 '' (cantorNested R (lengthScale s m) (iterationCenter e m) ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin d)) 2)) < ⊤ := by
  refine ⟨?_, ?_⟩
  · have hpos := hausdorff_measure_cantor_prodLp_closedBall_pos
      (Y := EuclideanSpace ℝ (Fin d)) e he hs hα hm hR hchoice
    simpa only [finrank_euclideanSpace_fin] using hpos
  let r := lengthScale s m
  let center := iterationCenter e m
  let C := cantorNested R r center
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hm0 _
  have hr' : r ≤ 1 / 4 := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlarge : 4 ≤ 40 * R * m := by
      nlinarith only [mul_le_mul hR hm' (by norm_num : (0 : ℝ) ≤ 2)
        (show 0 ≤ R by linarith only [hR])]
    linarith only [(mul_le_mul_of_nonneg_right hlarge hr.le).trans hchoice]
  have hrlt : r < 1 := by linarith only [hr']
  have hscale : (m : ℝ≥0∞) * ENNReal.ofReal r ^ s = 1 := by
    have hscale' : (m : ℝ) * r ^ s = 1 := (iteration_scales hs hα hm).1
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hr.le hs.le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m), hscale', ENNReal.ofReal_one]
  have : NeZero m := ⟨by omega⟩
  have hcenter := norm_iterationCenter_le (m := m) e he
  have hc : C = range (cantorCode r center) := cantorNested_eq_range hr hr' hR hcenter
  have hcover (k : ℕ) : C ⊆ ⋃ w : Fin k → Fin m, cantorCylinder r center w := by
    rw [hc]
    rintro x ⟨ω, rfl⟩
    exact mem_iUnion.mpr ⟨fun j => ω j, ω, fun _ => rfl, rfl⟩
  have hdiam (k : ℕ) (w : Fin k → Fin m) :
      ediam (cantorCylinder r center w) ≤ 2 * ENNReal.ofReal (r ^ k) := by
    let a := ∑ j : Fin k, r ^ (j : ℕ) • center (w j)
    have hball : cantorCylinder r center w ⊆ closedBall a (2 * r ^ k / 3) := by
      rw [cantorCylinder_eq_image hr.le hrlt hcenter w, ← hc]
      exact (iteration_cantor_pieces e he hm hR hchoice w).2
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
    have ht := dist_triangle x a y
    rw [dist_comm a y] at ht
    linarith only [ht, mem_closedBall.mp (hball hx), mem_closedBall.mp (hball hy), pow_nonneg hr.le k]
  have hupper := hausdorff_measure_prod_ball_pi_le (d := d) hr hrlt hs.le hscale C
    (fun _ w => cantorCylinder r center w) hcover hdiam
  let f (z : V × (Fin d → ℝ)) : WithLp 2 (V × EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (z.1, WithLp.toLp 2 z.2)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzWith K f := by
    refine ⟨_, (WithLp.prod_lipschitzWith_toLp 2 _ _).comp
      (LipschitzWith.prod_fst.prodMk
        ((PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)).comp LipschitzWith.prod_snd))⟩
  have hsubset :
      WithLp.toLp 2 '' (C ×ˢ ball (0 : EuclideanSpace ℝ (Fin d)) 2) ⊆
        f '' (C ×ˢ ball (0 : Fin d → ℝ) 2) := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    have hdist := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).dist_le_mul y 0
    simp only [WithLp.ofLp_zero, NNReal.coe_one, one_mul] at hdist
    exact ⟨(x, WithLp.ofLp y), ⟨hxy.1, mem_ball.mpr (hdist.trans_lt (mem_ball.mp hxy.2))⟩,
      by simp [f]⟩
  have hsd : (0 : ℝ) ≤ s + d := by positivity
  apply (measure_mono hsubset).trans_lt
  apply (hK.hausdorffMeasure_image_le hsd (C ×ˢ ball (0 : Fin d → ℝ) 2)).trans_lt
  apply (mul_le_mul' le_rfl hupper).trans_lt
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hsd ENNReal.coe_ne_top)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hsd (by norm_num))
      (ENNReal.pow_ne_top (by norm_num))))


/-- The product set of (misura) in the Euclidean product metric, sliced by
the ball of radius two. -/
theorem hausdorff_measure_cantor_prodLp_slab_pos_finite {d m : ℕ}
    (e : V) (he : ‖e‖ = 1) {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    let C := cantorNested R (lengthScale s m) (iterationCenter e m)
    let S := {z : WithLp 2 (V × EuclideanSpace ℝ (Fin d)) | z.fst ∈ C ∧ z ∈ ball 0 2}
    0 < μH[s + d] S ∧ μH[s + d] S < ⊤ := by
  let C := cantorNested R (lengthScale s m) (iterationCenter e m)
  let Y := EuclideanSpace ℝ (Fin d)
  let S := {z : WithLp 2 (V × Y) | z.fst ∈ C ∧ z ∈ ball 0 2}
  let toL := @WithLp.toLp 2 (V × Y)
  obtain ⟨hl, hu⟩ := hausdorff_measure_cantor_prodLp_ball_lt_top (d := d) e he hs hα hm hR hchoice
  obtain ⟨_, _, _, _, hCball, _⟩ := nested_cantor_properties e he (s := s) hm hR hchoice
  have hsub₁ : toL '' (C ×ˢ closedBall (0 : Y) 1) ⊆ S := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    refine ⟨hxy.1, mem_ball.mpr ?_⟩
    have hx : ‖x‖ < 1 := by simpa only [dist_zero_right] using mem_ball.mp (hCball hxy.1)
    have hy : ‖y‖ ≤ 1 := by simpa only [dist_zero_right] using mem_closedBall.mp hxy.2
    rw [dist_zero_right]
    have hn := WithLp.prod_norm_sq_eq_of_L2 (toL (x, y))
    change ‖toL (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 at hn
    have hx' : ‖x‖ ^ 2 ≤ 1 := by nlinarith only [hx, norm_nonneg x]
    have hy' : ‖y‖ ^ 2 ≤ 1 := by nlinarith only [hy, norm_nonneg y]
    nlinarith only [hn, hx', hy', norm_nonneg (toL (x, y))]
  have hsub₂ : S ⊆ toL '' (C ×ˢ ball (0 : Y) 2) := by
    intro z hz
    refine ⟨WithLp.ofLp z, ⟨hz.1, mem_ball.mpr ?_⟩, WithLp.toLp_ofLp _ _⟩
    rw [dist_zero_right] at ⊢
    have hz' : ‖z‖ < 2 := by simpa only [dist_zero_right] using mem_ball.mp hz.2
    exact (WithLp.norm_snd_le V z).trans_lt hz'
  exact ⟨hl.trans_le (measure_mono hsub₁), (measure_mono hsub₂).trans_lt hu⟩

/-- The isometric decomposition into the first three coordinates and the
remaining coordinates. -/
noncomputable def splitEuclideanAtThree {n : ℕ} (hn : 3 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (n - 3))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((finCongr (Nat.add_sub_of_le hn).symm).trans finSumFinEquiv.symm)).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 3 ⊕ Fin (n - 3) => ℝ))

theorem splitEuclideanAtThree_fst_apply {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin 3) :
    (splitEuclideanAtThree hn x).fst i = x (Fin.castLE hn i) := by
  rw [splitEuclideanAtThree, LinearIsometryEquiv.trans_apply]
  change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((finCongr (Nat.add_sub_of_le hn).symm).trans finSumFinEquiv.symm)) x) (Sum.inl i) = _
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  change x (((finCongr (Nat.add_sub_of_le hn).symm).trans finSumFinEquiv.symm).symm (Sum.inl i)) = _
  apply congrArg (fun j : Fin n => x j)
  apply Fin.ext
  rfl

/-- The Hausdorff measure and dimension of the set
`(C × ℝ^(n-3)) ∩ B₂` in the standard Euclidean coordinates. -/
theorem hausdorff_measure_cantor_slab_pos_finite {n m : ℕ} (hn : 3 ≤ n)
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) {s α R : ℝ}
    (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    let C := cantorNested R (lengthScale s m) (iterationCenter e m)
    let S := {x : EuclideanSpace ℝ (Fin n) |
      WithLp.toLp 2 (fun i : Fin 3 => x (Fin.castLE hn i)) ∈ C ∧ x ∈ ball 0 2}
    0 < μH[s + (n - 3 : ℕ)] S ∧ μH[s + (n - 3 : ℕ)] S < ⊤ ∧
      dimH S = ENNReal.ofReal (s + (n - 3 : ℕ)) := by
  let C := cantorNested R (lengthScale s m) (iterationCenter e m)
  let S := {x : EuclideanSpace ℝ (Fin n) |
    WithLp.toLp 2 (fun i : Fin 3 => x (Fin.castLE hn i)) ∈ C ∧ x ∈ ball 0 2}
  let E := splitEuclideanAtThree hn
  let T := {z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (n - 3))) |
    z.fst ∈ C ∧ z ∈ ball 0 2}
  have hpre : S = E ⁻¹' T := by
    ext x
    change (_ ∈ C ∧ x ∈ ball 0 2) ↔ (E x).fst ∈ C ∧ E x ∈ ball 0 2
    have hfst : (E x).fst = WithLp.toLp 2 (fun i : Fin 3 => x (Fin.castLE hn i)) :=
      PiLp.ext (splitEuclideanAtThree_fst_apply hn x)
    rw [hfst]
    simp only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hmeasure : μH[s + (n - 3 : ℕ)] S = μH[s + (n - 3 : ℕ)] T := by
    rw [hpre]
    exact E.toIsometryEquiv.hausdorffMeasure_preimage _ _
  have ⟨hl, hu⟩ := hausdorff_measure_cantor_prodLp_slab_pos_finite
    (d := n - 3) e he hs hα hm hR hchoice
  rw [← hmeasure] at hl hu
  refine ⟨hl, hu, ?_⟩
  let a : ℝ≥0 := ⟨s + (n - 3 : ℕ), by positivity⟩
  change _ = ENNReal.ofReal (a : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top (d := a) hl.ne' hu.ne

end FatSingularSets
