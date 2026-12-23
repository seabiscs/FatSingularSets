module

public import FatSingularSets.CellCutoff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-!
# Geometry of the gauge centers

The radius, disjointness, and separation estimates in Lemma 4.2 (l.7).
The power sum bound does not depend on the number of centers.
-/

open Filter MeasureTheory Metric Set
open scoped Interval
open FatSingularSets.CellCutoff

namespace FatSingularSets

private theorem abs_cast_sub_eq_nat_dist (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = (Nat.dist a b : ℝ) := by
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr h'), Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr h'), Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

private theorem one_le_abs_index_diff {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
  rw [abs_cast_sub_eq_nat_dist]
  exact_mod_cast (Nat.dist_pos_of_ne (fun he => h (Fin.ext he)))

/-- The superlevel radius in (balls) is at most (1/(16m)). -/
theorem gauge_radius_le {m : ℕ} (hm : 2 ≤ m)
    {K γ t : ℝ} (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (ht : 1 / 2 ≤ t) :
    (t * K * Real.sqrt m) ^ (-1 / γ) ≤ 1 / (16 * m : ℝ) := by
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hsqrt : 1 ≤ Real.sqrt m := by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans hm₁), Real.sqrt_nonneg (m : ℝ), hm₁]
  have htk : 4 ≤ t * K := by
    nlinarith only [mul_le_mul ht hK (show (0 : ℝ) ≤ 8 by norm_num)
      (show 0 ≤ t by linarith only [ht])]
  have hbase := mul_le_mul_of_nonneg_right htk (Real.sqrt_nonneg (m : ℝ))
  have hbase₁ : 1 ≤ t * K * Real.sqrt m := by
    linarith only [hbase, hsqrt]
  have hγ₂ : -1 / γ ≤ -2 := (div_le_iff₀ hγ).mpr (by linarith only [hγ'])
  calc
    _ ≤ (t * K * Real.sqrt m) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase₁ hγ₂
    _ ≤ (4 * Real.sqrt m) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos
        (mul_pos (by norm_num) (zero_lt_one.trans_le hsqrt)) hbase (by norm_num)
    _ = _ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_pow, Real.sq_sqrt (zero_le_one.trans hm₁)]
      norm_num [one_div]

/-- At the center scale, each closed ball lies in the open unit ball. -/
theorem center_closedBall_subset_unit {m : ℕ} (i : Fin m) {r : ℝ}
    (hr : r ≤ 1 / (16 * m : ℝ)) :
    closedBall (center m i) r ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm₁
  have hr' : r ≤ 1 / 16 := hr.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hm₁]))
  intro x hx
  have hd := dist_triangle x (center m i) 0
  rw [dist_zero_right (center m i)] at hd
  exact mem_ball.mpr (by linarith only [hd, mem_closedBall.mp hx, norm_center_le i, hr'])

/-- Distinct center balls of radii at most (1/(16m)) are disjoint. -/
theorem center_closedBall_disjoint {m : ℕ} {i j : Fin m} (hne : i ≠ j)
    {r ρ : ℝ} (hr : r ≤ 1 / (16 * m : ℝ)) (hρ : ρ ≤ 1 / (16 * m : ℝ)) :
    Disjoint (closedBall (center m i) r) (closedBall (center m j) ρ) := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply closedBall_disjoint_closedBall
  rw [dist_center_eq]
  have hrad := add_le_add hr hρ
  have hscale : 1 / (16 * m : ℝ) + 1 / (16 * m) < 1 / (2 * m : ℝ) := by
    calc
      _ = 1 / (8 * m : ℝ) := by ring
      _ < _ := div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith only [hm₀])
  exact (hrad.trans_lt hscale).trans_le
    (div_le_div_of_nonneg_right (one_le_abs_index_diff hne) (by positivity))

/-- The distance separation (separation) in Lemma 4.2, valid in the
small center ball or when the chosen center is nearest. -/
theorem gauge_center_separation {m : ℕ} {i j : Fin m} (hne : j ≠ i)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closedBall (center m i) (1 / (16 * m : ℝ)) ∨
      dist x (center m i) ≤ dist x (center m j)) :
    |(i.val : ℝ) - (j.val : ℝ)| / (4 * m : ℝ) ≤ dist x (center m j) := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let a := |(i.val : ℝ) - (j.val : ℝ)|
  have ha : 1 ≤ a := one_le_abs_index_diff hne.symm
  have htri := dist_triangle (center m i) x (center m j)
  rw [dist_comm (center m i) x, dist_center_eq] at htri
  change a / (2 * m : ℝ) ≤ _ + _ at htri
  have heq : a / (2 * m : ℝ) = 2 * (a / (4 * m : ℝ)) := by ring
  rw [heq] at htri
  rcases hx with hball | hnear
  · have hr : 1 / (16 * m : ℝ) ≤ a / (4 * m : ℝ) := by
      calc
        _ ≤ 1 / (4 * m : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by linarith only [hm₀])
        _ ≤ _ := div_le_div_of_nonneg_right ha (by positivity)
    linarith only [htri, mem_closedBall.mp hball, hr]
  · linarith only [htri, hnear]

/-- The finite power sum bound obtained by integrating the decreasing power
on each unit cell. Integrating over the open cells avoids evaluating it at zero. -/
theorem sum_range_neg_rpow_le (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ (m : ℝ) ^ (1 - p) / (1 - p) := by
  have hf (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith only [hp₁])
  calc
    _ = ∑ k ∈ Finset.range m, ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-p) := by
      simp only [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        smul_eq_mul, one_mul]
    _ ≤ ∑ k ∈ Finset.range m, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-p) := by
      apply Finset.sum_le_sum
      intro k _
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by exact_mod_cast Nat.le_succ k)
        (continuous_const.intervalIntegrable _ _) (hf _ _)
      intro x hx
      exact Real.rpow_le_rpow_of_nonpos ((Nat.cast_nonneg k).trans_lt hx.1) hx.2.le
        (neg_nonpos.mpr hp)
    _ = ∫ x in (0 : ℝ)..(m : ℝ), x ^ (-p) := by
      simpa only [Nat.cast_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun k : ℕ => (k : ℝ)) (n := m) (fun k _ => hf k ((k + 1 : ℕ) : ℝ)))
    _ = _ := by
      rw [integral_rpow (Or.inl (show -1 < -p by linarith only [hp₁])),
        show -p + 1 = 1 - p by ring,
        Real.zero_rpow (sub_pos.mpr hp₁).ne', sub_zero]


private theorem sum_index_distance_le {m : ℕ} (i : Fin m) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) :
    ∑ j ∈ Finset.univ.erase i, g (Nat.dist i.val j.val - 1) ≤
      2 * ∑ k ∈ Finset.range m, g k := by
  classical
  let s := Finset.univ.erase i
  let index (j : Fin m) := Nat.dist i.val j.val - 1
  let left (j : Fin m) := j.val < i.val
  have hsubset {F : Finset (Fin m)} : F.image index ⊆ Finset.range m := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    dsimp only [index]
    have hi := i.isLt
    have hj := j.isLt
    unfold Nat.dist
    omega
  have hLeft : Set.InjOn index (↑(s.filter left) : Set (Fin m)) := by
    intro j hj k hk heq
    have hj' : j.val < i.val := (Finset.mem_filter.mp (show j ∈ s.filter left from hj)).2
    have hk' : k.val < i.val := (Finset.mem_filter.mp (show k ∈ s.filter left from hk)).2
    change Nat.dist i.val j.val - 1 = Nat.dist i.val k.val - 1 at heq
    rw [Nat.dist_eq_sub_of_le_right hj'.le, Nat.dist_eq_sub_of_le_right hk'.le] at heq
    exact Fin.ext (by omega)
  have hRight : Set.InjOn index (↑(s.filter fun j => ¬left j) : Set (Fin m)) := by
    intro j hj k hk heq
    obtain ⟨hj₀, hj'⟩ := Finset.mem_filter.mp (show j ∈ s.filter fun j => ¬left j from hj)
    obtain ⟨hk₀, hk'⟩ := Finset.mem_filter.mp (show k ∈ s.filter fun j => ¬left j from hk)
    have hji : i.val < j.val :=
      lt_of_le_of_ne (le_of_not_gt hj') (fun h => (Finset.mem_erase.mp hj₀).1 (Fin.ext h.symm))
    have hki : i.val < k.val :=
      lt_of_le_of_ne (le_of_not_gt hk') (fun h => (Finset.mem_erase.mp hk₀).1 (Fin.ext h.symm))
    change Nat.dist i.val j.val - 1 = Nat.dist i.val k.val - 1 at heq
    rw [Nat.dist_eq_sub_of_le hji.le, Nat.dist_eq_sub_of_le hki.le] at heq
    exact Fin.ext (by omega)
  change ∑ j ∈ s, (g ∘ index) j ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s left (g ∘ index)]
  change (∑ j ∈ s.filter left, g (index j)) +
      (∑ j ∈ s.filter (fun j => ¬left j), g (index j)) ≤ _
  rw [← Finset.sum_image hLeft, ← Finset.sum_image hRight]
  exact (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => hg j))
    (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => hg j))).trans_eq
      (two_mul _).symm

/-- Uniform power sum over all but the selected center. The exponent is
any `p ∈ [0,1)`, and the paper uses `p = 2 * γ`. -/
theorem sum_inverse_center_distances_le {m : ℕ} (i : Fin m)
    {x : EuclideanSpace ℝ (Fin 3)} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1)
    (hx : x ∈ closedBall (center m i) (1 / (16 * m : ℝ)) ∨
      ∀ j : Fin m, dist x (center m i) ≤ dist x (center m j)) :
    (1 / (m : ℝ)) * (∑ j ∈ Finset.univ.erase i, 1 / dist x (center m j) ^ p) ≤ 8 / (1 - p) := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have h4m : 0 < 4 * (m : ℝ) := by positivity
  let g (k : ℕ) := ((k + 1 : ℕ) : ℝ) ^ (-p)
  have hpoint (j : Fin m) (hj : j ∈ Finset.univ.erase i) :
      1 / dist x (center m j) ^ p ≤
        (4 * m : ℝ) ^ p * g (Nat.dist i.val j.val - 1) := by
    have hne := (Finset.mem_erase.mp hj).1
    have hnat : 0 < Nat.dist i.val j.val :=
      Nat.dist_pos_of_ne (fun he => hne (Fin.ext he.symm))
    have hpos : 0 < (Nat.dist i.val j.val : ℝ) / (4 * m) := by positivity
    have hsep := gauge_center_separation hne (hx.imp_right (fun h => h j))
    rw [abs_cast_sub_eq_nat_dist] at hsep
    have hdecay := Real.rpow_le_rpow_of_nonpos hpos hsep (neg_nonpos.mpr hp)
    rw [Real.rpow_neg (dist_nonneg : 0 ≤ dist x (center m j)), ← one_div] at hdecay
    apply hdecay.trans_eq
    rw [Real.div_rpow (by positivity) h4m.le, Real.rpow_neg h4m.le, div_inv_eq_mul, mul_comm]
    unfold g
    rw [Nat.sub_add_cancel hnat]
  have hsum : ∑ j ∈ Finset.univ.erase i, 1 / dist x (center m j) ^ p ≤
      (4 * m : ℝ) ^ p * (2 * ((m : ℝ) ^ (1 - p) / (1 - p))) := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, (4 * m : ℝ) ^ p * g (Nat.dist i.val j.val - 1) :=
        Finset.sum_le_sum hpoint
      _ = (4 * m : ℝ) ^ p * ∑ j ∈ Finset.univ.erase i, g (Nat.dist i.val j.val - 1) := by
        rw [Finset.mul_sum]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          ((sum_index_distance_le i g (fun _ => by dsimp only [g]; positivity)).trans
            (mul_le_mul_of_nonneg_left (sum_range_neg_rpow_le m hp hp₁) (by norm_num)))
          (Real.rpow_nonneg h4m.le _)
  have hpow : (m : ℝ) ^ p * (m : ℝ) ^ (1 - p) = (m : ℝ) := by
    rw [← Real.rpow_add hm₀, show p + (1 - p) = 1 by ring, Real.rpow_one]
  have hden : 0 < 1 - p := sub_pos.mpr hp₁
  calc
    _ ≤ (1 / (m : ℝ)) * ((4 * m : ℝ) ^ p * (2 * ((m : ℝ) ^ (1 - p) / (1 - p)))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * (4 : ℝ) ^ p) / (1 - p) := by
      rw [Real.mul_rpow (by norm_num) hm₀.le]
      calc
        _ = (2 * (4 : ℝ) ^ p) * ((m : ℝ) ^ p * (m : ℝ) ^ (1 - p)) / ((m : ℝ) * (1 - p)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
        _ = _ := by rw [hpow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp₁.le
        rw [Real.rpow_one] at h
        linarith only [h]) hden.le

/-- Both estimates of (separation) in Lemma 4.2. -/
theorem gauge_separation {m : ℕ} (i : Fin m)
    {x : EuclideanSpace ℝ (Fin 3)} {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hx : x ∈ closedBall (center m i) (1 / (16 * m : ℝ)) ∨
      ∀ j : Fin m, dist x (center m i) ≤ dist x (center m j)) :
    (∀ j : Fin m, j ≠ i →
      |(i.val : ℝ) - (j.val : ℝ)| / (4 * m : ℝ) ≤ dist x (center m j)) ∧
    (1 / (m : ℝ)) * (∑ j ∈ Finset.univ.erase i, 1 / dist x (center m j) ^ (2 * γ)) ≤
      8 / (1 - 2 * γ) := by
  exact ⟨fun j hj => gauge_center_separation hj (hx.imp_right fun h => h j),
    sum_inverse_center_distances_le i (by linarith only [hγ]) (by linarith only [hγ']) hx⟩


private theorem le_radial_norm_iff {d a t γ : ℝ} (hd : 0 < d) (ha : 0 < a) (ht : 0 < t)
    (hγ : 0 < γ) :
    t ≤ 1 / (a * d ^ γ) ↔ d ≤ (t * a) ^ (-1 / γ) := by
  have heq : (t * a) ^ (-1 / γ) = (1 / (t * a)) ^ γ⁻¹ := by
    rw [show -1 / γ = -(γ⁻¹) by ring, one_div, Real.inv_rpow (mul_nonneg ht.le ha.le),
      Real.rpow_neg (mul_nonneg ht.le ha.le)]
  rw [heq, Real.le_rpow_inv_iff_of_pos hd.le (by positivity) hγ,
    le_div_iff₀ (mul_pos ha (Real.rpow_pos_of_pos hd _)), le_div_iff₀ (mul_pos ht ha)]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- The superlevel set of the gauge norm is the punctured closed ball in
(balls). This consumes only injectivity and the translation formula on
the unit ball for the warp `Φ`. -/
theorem gauge_superlevel_eq_punctured_closedBall {m : ℕ} (hm : 2 ≤ m)
    (i : Fin m) (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hΦ : Function.Injective Φ) (htranslation : ∀ x ∈ ball 0 1, Φ x = x - center m i)
    {K γ t : ℝ} (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (ht : 1 / 2 ≤ t) :
    {x | x ≠ center m i ∧ t ≤ 1 / (K * Real.sqrt m * ‖Φ x‖ ^ γ)} =
      closedBall (center m i) ((t * K * Real.sqrt m) ^ (-1 / γ)) \ {center m i} := by
  let r := (t * K * Real.sqrt m) ^ (-1 / γ)
  have hr := gauge_radius_le hm hK hγ hγ' ht
  have hsmall : closedBall (center m i) r ⊆ ball 0 1 := center_closedBall_subset_unit i hr
  have hi : center m i ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_ball, dist_zero_right]
    exact (norm_center_le i).trans_lt (by norm_num)
  have hzero : Φ (center m i) = 0 := by rw [htranslation _ hi, sub_self]
  have hK0 : 0 < K := by linarith only [hK]
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht0 : 0 < t := by linarith only [ht]
  have hnorm (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ center m i) : 0 < ‖Φ x‖ :=
    norm_pos_iff.mpr (fun hz => hx (hΦ (hz.trans hzero.symm)))
  have hlevel (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ center m i) :
      t ≤ 1 / (K * Real.sqrt m * ‖Φ x‖ ^ γ) ↔ ‖Φ x‖ ≤ r := by
    simpa only [r, ← mul_assoc] using
      le_radial_norm_iff (hnorm x hx) (mul_pos hK0 (Real.sqrt_pos.mpr hm0)) ht0 hγ
  ext x
  constructor
  · rintro ⟨hx, hρ⟩
    let x' := Φ x + center m i
    have hball : x' ∈ closedBall (center m i) r := by
      rw [mem_closedBall, dist_eq_norm]
      change ‖Φ x + center m i - center m i‖ ≤ r
      rw [add_sub_cancel_right]
      exact (hlevel x hx).mp hρ
    have heq : x = x' := hΦ (by
      rw [htranslation x' (hsmall hball)]
      change Φ x = Φ x + center m i - center m i
      rw [add_sub_cancel_right])
    exact ⟨heq.symm ▸ hball, hx⟩
  · rintro ⟨hball, hx⟩
    refine ⟨hx, (hlevel x hx).mpr ?_⟩
    rw [htranslation x (hsmall hball), ← dist_eq_norm]
    exact hball

end FatSingularSets
