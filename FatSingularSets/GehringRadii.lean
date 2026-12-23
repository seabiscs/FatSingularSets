module

public import FatSingularSets.GehringIteration
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

@[expose] public section

/-!
# Iteration over nested balls for Gehring self-improvement

The first estimate absorbs the outer-ball quantity even when its a priori
bound depends on the truncation level. The second gives a uniform choice
of the positive exponent in the layer-cake estimate.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace FatSingularSets

/-- Iterate an inequality with a geometrically growing radius cost and
an absorbable outer term. The a priori bound may depend on the truncation. -/
theorem le_of_geometric_radiusIteration {A : ℕ → ℝ} {C σ θ D : ℝ}
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hprod : θ * σ < 1) (hbound : ∀ i, A i ≤ D)
    (hstep : ∀ i, A i ≤ C * σ ^ i + θ * A (i + 1)) :
    A 0 ≤ C / (1 - θ * σ) := by
  let B := C / (1 - θ * σ)
  have hden : 0 < 1 - θ * σ := by linarith
  have hB : 0 ≤ B := div_nonneg hC hden.le
  have hBC : B * (1 - θ * σ) = C := div_mul_cancel₀ _ hden.ne'
  have hind (k : ℕ) : A 0 ≤ B * (1 - (θ * σ) ^ k) + θ ^ k * A k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ B * (1 - (θ * σ) ^ k) + θ ^ k * A k := ih
        _ ≤ B * (1 - (θ * σ) ^ k) + θ ^ k * (C * σ ^ k + θ * A (k + 1)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hθ k))
        _ = B * (1 - (θ * σ) ^ (k + 1)) + θ ^ (k + 1) * A (k + 1) := by
          simp only [pow_succ, mul_pow]
          rw [← hBC]
          ring
  have hle (k : ℕ) : A 0 ≤ B + θ ^ k * D := by
    refine (hind k).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hbound k) (pow_nonneg hθ k)))
    exact mul_le_of_le_one_right hB (sub_le_self _ (pow_nonneg (mul_nonneg hθ hσ) k))
  have hlim : Tendsto (fun k : ℕ => B + θ ^ k * D) atTop (𝓝 B) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := B)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ₁).mul_const D)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle)

/-- The factor from layer cake stays absorbable after multiplying by the
growth from shrinking annular gaps. -/
theorem exists_gehring_exponent_choice {p C k m : ℝ} (hp : 1 < p)
    (hC : 0 ≤ C) (hk : 1 ≤ k) (hm : 0 ≤ m) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧
      0 ≤ C * δ * k ^ (p + δ - 1) / (p + δ - 1) ∧
      C * δ * k ^ (p + δ - 1) / (p + δ - 1) < 1 ∧
      (C * δ * k ^ (p + δ - 1) / (p + δ - 1)) * (2 : ℝ) ^ (m * δ) < 1 := by
  let θ (δ : ℝ) := C * δ * k ^ (p + δ - 1) / (p + δ - 1)
  have hd : Continuous fun δ : ℝ => p + δ - 1 := (continuous_const.add continuous_id).sub continuous_const
  have hnum : Continuous fun δ : ℝ => C * δ * k ^ (p + δ - 1) :=
    (continuous_const.mul continuous_id).mul (Real.continuous_const_rpow (by positivity) |>.comp hd)
  have hθ : ContinuousAt θ 0 := hnum.continuousAt.div hd.continuousAt (by simp; linarith)
  have hprod : ContinuousAt (fun δ => θ δ * (2 : ℝ) ^ (m * δ)) 0 :=
    hθ.mul ((Real.continuous_const_rpow (by norm_num)).comp
      (continuous_const.mul continuous_id)).continuousAt
  have hh : ∀ᶠ δ : ℝ in 𝓝 0, θ δ * (2 : ℝ) ^ (m * δ) < 1 := by
    exact hprod.eventually (gt_mem_nhds (show θ 0 * (2 : ℝ) ^ (m * 0) < 1 by simp [θ]))
  have hset : {δ : ℝ | θ δ * (2 : ℝ) ^ (m * δ) < 1} ∈ 𝓝 0 := hh
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hset
  let δ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hz : θ δ * (2 : ℝ) ^ (m * δ) < 1 := hball hδball
  have hnon : 0 ≤ θ δ := by dsimp [θ]; exact div_nonneg (by positivity) (by linarith)
  have hθlt : θ δ < 1 := (le_mul_of_one_le_right hnon
    (Real.one_le_rpow (by norm_num) (mul_nonneg hm hδ.le))).trans_lt hz
  exact ⟨δ, hδ, hδ₁, hnon, hθlt, hz⟩

/-- The Gehring self-improvement for a nested sequence with a geometric tail
threshold, at an exponent chosen from the tail constants. -/
theorem integrableOn_rpow_add_of_geometric_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : ℕ → Set X} {V : Set X} (hU : Monotone U) (hUV : ∀ i, U i ⊆ V)
    {g : X → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {p C k m B δ : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hk : 1 ≤ k) (hB : 0 < B) (hδ : 0 < δ)
    (hθ₁ : C * δ * k ^ (p + δ - 1) / (p + δ - 1) < 1)
    (hθσ : (C * δ * k ^ (p + δ - 1) / (p + δ - 1)) * (2 : ℝ) ^ (m * δ) < 1)
    (hg₁ : IntegrableOn g V μ) (hgp : IntegrableOn (fun x => g x ^ p) V μ)
    (htail : ∀ i : ℕ, ∀ t ≥ B * ((2 : ℝ) ^ m) ^ i,
      (∫ x in U i ∩ {x | t < g x}, g x ^ p ∂μ) ≤
        C * t ^ (p - 1) * (∫ x in U (i + 1) ∩ {x | t / k < g x}, g x ∂μ)) :
    IntegrableOn (fun x => g x ^ (p + δ)) (U 0) μ := by
  let θ := C * δ * k ^ (p + δ - 1) / (p + δ - 1)
  let σ := (2 : ℝ) ^ (m * δ)
  let J := ∫ x in V, g x ^ p ∂μ
  let K := B ^ δ * J
  have hσ : 0 ≤ σ := by positivity
  have hθ : 0 ≤ θ := by
    have hk₀ : 0 ≤ k := zero_le_one.trans hk
    have he : 0 < p + δ - 1 := by linarith
    dsimp [θ]
    positivity
  have hJ : 0 ≤ J := integral_nonneg fun x => Real.rpow_nonneg (hg₀ x) _
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hB.le _) hJ
  have hthresh (i : ℕ) : (B * ((2 : ℝ) ^ m) ^ i) ^ δ = B ^ δ * σ ^ i := by
    rw [Real.mul_rpow hB.le (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    unfold σ
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  refine integrableOn_rpow_add_of_truncations μ hg hg₀
    (by linarith : 0 < p) hδ (hgp.mono_set (hUV 0)) (A := K / (1 - θ * σ)) ?_
  intro T hT
  let A (i : ℕ) := ∫ x in U i, g x ^ p * min (g x) T ^ δ ∂μ
  have hab (i : ℕ) : A i ≤ ∫ x in V, g x ^ p * min (g x) T ^ δ ∂μ := by
    apply setIntegral_mono_set (integrableOn_truncated_rpow μ hg hg₀ hδ.le hT hgp)
    · exact Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg (hg₀ x) _)
        (Real.rpow_nonneg (le_min (hg₀ x) hT) _)
    · exact Eventually.of_forall (hUV i)
  have hstep (i : ℕ) : A i ≤ K * σ ^ i + θ * A (i + 1) := by
    have h := integral_truncated_rpow_le_of_tail μ (hU (Nat.le_succ i)) hg hg₀ hp hδ
      (show 0 < B * ((2 : ℝ) ^ m) ^ i by positivity) hk hT hC
      (hg₁.mono_set (hUV (i + 1))) (hgp.mono_set (hUV (i + 1))) (htail i)
    change A i ≤ (B * ((2 : ℝ) ^ m) ^ i) ^ δ * (∫ x in U i, g x ^ p ∂μ) + θ * A (i + 1) at h
    have hJi : (∫ x in U i, g x ^ p ∂μ) ≤ J :=
      setIntegral_mono_set hgp (.of_forall fun x => Real.rpow_nonneg (hg₀ x) _) (.of_forall (hUV i))
    rw [hthresh] at h
    refine h.trans (add_le_add ?_ le_rfl)
    calc
      _ ≤ (B ^ δ * σ ^ i) * J := mul_le_mul_of_nonneg_left hJi (by positivity)
      _ = K * σ ^ i := by dsimp [K]; ring
  exact le_of_geometric_radiusIteration hK hσ hθ hθ₁ hθσ hab hstep

/-- The gain in the nested-set Gehring estimate depends only on the tail
constants and the threshold growth exponent. -/
theorem exists_integrableOn_rpow_add_of_geometric_tail
    {p C k m : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hk : 1 ≤ k) (hm : 0 ≤ m) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) {U : ℕ → Set X} {V : Set X},
        Monotone U → (∀ i, U i ⊆ V) → ∀ {g : X → ℝ},
          Measurable g → (∀ x, 0 ≤ g x) → ∀ {B : ℝ}, 0 < B →
          IntegrableOn g V μ → IntegrableOn (fun x => g x ^ p) V μ →
          (∀ i : ℕ, ∀ t ≥ B * ((2 : ℝ) ^ m) ^ i,
            (∫ x in U i ∩ {x | t < g x}, g x ^ p ∂μ) ≤
              C * t ^ (p - 1) * (∫ x in U (i + 1) ∩ {x | t / k < g x}, g x ∂μ)) →
          IntegrableOn (fun x => g x ^ (p + δ)) (U 0) μ := by
  obtain ⟨δ, hδ, hδ₁, _, hθ₁, hθσ⟩ := exists_gehring_exponent_choice hp hC hk hm
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro X _ μ U V hU hUV g hg hg₀ B hB hg₁ hgp htail
  exact integrableOn_rpow_add_of_geometric_tail μ hU hUV hg hg₀ hp hC hk hB hδ hθ₁ hθσ hg₁ hgp htail

/-- The Gehring self-improvement on a ball when the tail estimate is
available on every pair of concentric balls in the outer half of the radius
range, with a threshold given by a power of their radius gap. -/
theorem integrableOn_rpow_add_of_ball_tail {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {x : X} {R : ℝ} (hR : 0 < R)
    {g : X → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {p C k m B δ : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hk : 1 ≤ k) (hB : 0 < B) (hδ : 0 < δ)
    (hθ₁ : C * δ * k ^ (p + δ - 1) / (p + δ - 1) < 1)
    (hθσ : (C * δ * k ^ (p + δ - 1) / (p + δ - 1)) * (2 : ℝ) ^ (m * δ) < 1)
    (hg₁ : IntegrableOn g (Metric.ball x R) μ)
    (hgp : IntegrableOn (fun y => g y ^ p) (Metric.ball x R) μ)
    (htail : ∀ a b : ℝ, R / 2 ≤ a → a < b → b ≤ R → ∀ t ≥ B * (b - a) ^ (-m),
      (∫ y in Metric.ball x a ∩ {y | t < g y}, g y ^ p ∂μ) ≤
        C * t ^ (p - 1) * (∫ y in Metric.ball x b ∩ {y | t / k < g y}, g y ∂μ)) :
    IntegrableOn (fun y => g y ^ (p + δ)) (Metric.ball x (R / 2)) μ := by
  let r (i : ℕ) := R / 2 + R / 4 * (1 - (1 / 2 : ℝ) ^ i)
  have hr₀ : r 0 = R / 2 := by simp [r]
  have hrrange (i : ℕ) : R / 2 ≤ r i ∧ r i ≤ R := by
    have h₀ : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
    have h₁ : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨le_add_of_nonneg_right (by positivity), by dsimp [r]; nlinarith⟩
  have hgap (i : ℕ) : r (i + 1) - r i = R / 8 * (1 / 2 : ℝ) ^ i := by
    dsimp [r]
    rw [pow_succ]
    ring
  have hrlt (i : ℕ) : r i < r (i + 1) :=
    sub_pos.mp (hgap i ▸ (by positivity : 0 < R / 8 * (1 / 2 : ℝ) ^ i))
  have hrmono : Monotone r := monotone_nat_of_le_succ fun i => (hrlt i).le
  have hthresh (i : ℕ) : B * (r (i + 1) - r i) ^ (-m) =
      (B * (R / 8) ^ (-m)) * ((2 : ℝ) ^ m) ^ i := by
    rw [hgap, Real.mul_rpow (by positivity) (pow_nonneg (by norm_num) _), mul_assoc]
    congr 2
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm (i : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  have h := integrableOn_rpow_add_of_geometric_tail μ
    (U := fun i => Metric.ball x (r i)) (V := Metric.ball x R)
    (fun _ _ hij => Metric.ball_subset_ball (hrmono hij))
    (fun i => Metric.ball_subset_ball (hrrange i).2) hg hg₀ hp hC hk
    (show 0 < B * (R / 8) ^ (-m) by positivity) hδ hθ₁ hθσ hg₁ hgp ?_
  · simpa only [hr₀] using h
  · intro i t ht
    exact htail _ _ (hrrange i).1 (hrlt i) (hrrange (i + 1)).2 t ((hthresh i).le.trans ht)

end FatSingularSets
