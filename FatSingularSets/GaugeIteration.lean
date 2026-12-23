module

public import FatSingularSets.CellMap
public import FatSingularSets.IterationScales

@[expose] public section

/-!
# The self-similar gauge in Lemma 6.1

At each insertion, the radial gauge scales by the gradient factor up to
and including the radius of the collar.
-/

open Metric Set

namespace FatSingularSets

open CellCutoff (center chi chi_eq_one)
open ModelMap (Vec3)

/-- The radius `ρ_Λ` in Lemma 6.1, with `τ` equal to the transition scale. -/
noncomputable def iterationGaugeRadius (Λ K τ γ : ℝ) : ℝ :=
  (Λ / (2 * K * τ)) ^ (1 / γ)

private theorem lengthScale_pos {s : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    0 < lengthScale s m := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact Real.rpow_pos_of_pos hm₀ _

private theorem rpow_lengthScale_mul_gradientScale {s α : ℝ} (hs : 0 < s)
    (hα : α < (1 - s) / 2) {m : ℕ} (hm : 2 ≤ m) :
    lengthScale s m ^ (s / 2 + α) * gradientScale s α m = (Real.sqrt m)⁻¹ := by
  have hr := lengthScale_pos (s := s) hm
  have hΛ := (iteration_scales hs hα hm).2.1
  rw [hΛ, Real.rpow_neg hr.le, ← mul_div_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_div]

/-- The image of the collar under a first-generation scaling has the radius
of the gauge superlevel set at height `2τ`. -/
theorem lengthScale_mul_iterationGaugeRadius {s α : ℝ} (hs : 0 < s)
    (hα : 0 < α) (hα' : α < (1 - s) / 2) {m : ℕ} (hm : 2 ≤ m)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    lengthScale s m * iterationGaugeRadius (gradientScale s α m) K τ (s / 2 + α) =
      (2 * τ * K * Real.sqrt m) ^ (-1 / (s / 2 + α)) := by
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  have hr : 0 < r := lengthScale_pos hm
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hr _
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hs, hα]
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsqrt := Real.sqrt_pos.2 hm₀
  have hscale : r ^ γ * Λ = (Real.sqrt m)⁻¹ :=
    rpow_lengthScale_mul_gradientScale hs hα' hm
  change r * (Λ / (2 * K * τ)) ^ (1 / γ) =
    (2 * τ * K * Real.sqrt m) ^ (-1 / γ)
  calc
    _ = (r ^ γ) ^ (1 / γ : ℝ) * (Λ / (2 * K * τ)) ^ (1 / γ) := by
      rw [← Real.rpow_mul hr.le, show γ * (1 / γ) = 1 by field_simp, Real.rpow_one]
    _ = (r ^ γ * (Λ / (2 * K * τ))) ^ (1 / γ) :=
      (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = ((2 * τ * K * Real.sqrt m)⁻¹) ^ (1 / γ) := by
      congr 1
      rw [← mul_div_assoc, hscale]
      field_simp
    _ = _ := by rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]

/-- The scale condition in (choicem) gives the strict collar radius bound. -/
theorem four_mul_lt_iterationGaugeRadius {Λ K τ γ R : ℝ} (hK : 0 < K) (hτ : 0 < τ)
    (hγ : 0 < γ) (hR : 0 < R) (hchoice : 4 * K * τ * (4 * R) ^ γ ≤ Λ) :
    4 * R < iterationGaugeRadius Λ K τ γ := by
  have hbase : 0 < (4 * R) ^ γ := by positivity
  have hdiv : (4 * R) ^ γ < Λ / (2 * K * τ) := by
    apply (lt_div_iff₀ (by positivity)).2
    exact lt_of_lt_of_le (by nlinarith only [mul_pos (mul_pos hbase hK) hτ]) hchoice
  calc
    4 * R = ((4 * R) ^ γ) ^ (1 / γ : ℝ) := by
      rw [← Real.rpow_mul (by positivity), show γ * (1 / γ) = 1 by field_simp,
        Real.rpow_one]
    _ < _ := Real.rpow_lt_rpow hbase.le hdiv (one_div_pos.mpr hγ)

namespace CellMap

/-- The gauge identity (rhoself) at the exact iteration scales. The displaced
point avoids all centers, as needed to apply the interior formula for `V`. -/
theorem rho_self {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    {m : ℕ} (hm : 2 ≤ m) {R K τ : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K)
    (hτ : 1 / 4 ≤ τ) (i : Fin m) (hφ : Function.Injective (phi R i)) {y : Vec3}
    (hy : 0 < ‖y‖)
    (hy' : ‖y‖ ≤ iterationGaugeRadius (gradientScale s α m) K τ (s / 2 + α)) :
    rho R K (s / 2 + α) i (center m i + lengthScale s m • y) =
      gradientScale s α m / (K * ‖y‖ ^ (s / 2 + α)) ∧
    2 * τ ≤ rho R K (s / 2 + α) i (center m i + lengthScale s m • y) ∧
    (∀ j : Fin m, center m i + lengthScale s m • y ≠ center m j) := by
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let x := center m i + r • y
  let b := (2 * τ * K * Real.sqrt m) ^ (-1 / γ)
  have hr : 0 < r := lengthScale_pos hm
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hr _
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hs, hα]
  have hγ' : γ < 1 / 2 := by dsimp only [γ]; linarith only [hα']
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hτ₀ : 0 < τ := by linarith only [hτ]
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsqrt := Real.sqrt_pos.2 hm₀
  have hrad : r * iterationGaugeRadius Λ K τ γ = b :=
    lengthScale_mul_iterationGaugeRadius hs hα hα' hm hK₀ hτ₀
  have hb : b ≤ 1 / (16 * m : ℝ) :=
    gauge_radius_le hm hK hγ hγ' (show 1 / 2 ≤ 2 * τ by linarith only [hτ])
  have hd : dist x (center m i) = r * ‖y‖ := by
    rw [dist_eq_norm]
    change ‖center m i + r • y - center m i‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hball : x ∈ closedBall (center m i) b := by
    rw [mem_closedBall, hd, ← hrad]
    exact mul_le_mul_of_nonneg_left hy' hr.le
  have hpoint (j : Fin m) : x ≠ center m j := by
    by_cases h : i = j
    · subst j
      exact dist_pos.mp (by rw [hd]; exact mul_pos hr hy)
    · intro heq
      have hj : x ∈ closedBall (center m j) 0 := by rw [heq]; exact mem_closedBall_self le_rfl
      exact (Set.disjoint_left.mp (center_closedBall_disjoint h hb (by positivity))) hball hj
  have hx : ‖x‖ < 1 := by
    have hxball := center_closedBall_subset_unit i hb hball
    simpa only [Metric.mem_ball, dist_zero_right] using hxball
  have htranslation : phi R i x = r • y := by
    rw [phi, warpedTranslation_of_norm_le hR₀ (fun _ ht => chi_eq_one ht.2) _ (hx.le.trans hR)]
    change center m i + r • y - center m i = r • y
    exact add_sub_cancel_left _ _
  have hscale : r ^ γ * Λ = (Real.sqrt m)⁻¹ :=
    rpow_lengthScale_mul_gradientScale hs hα' hm
  have hscale' : Real.sqrt m * r ^ γ * Λ = 1 := by
    rw [mul_assoc, hscale, mul_inv_cancel₀ hsqrt.ne']
  have heq : rho R K γ i x = Λ / (K * ‖y‖ ^ γ) := by
    rw [rho_eq (by linarith only [hR]) hK₀ i hφ (hpoint i), htranslation, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le hy.le]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    calc
      _ = K * ‖y‖ ^ γ := one_mul _
      _ = (Real.sqrt m * r ^ γ * Λ) * (K * ‖y‖ ^ γ) := by rw [hscale', one_mul]
      _ = _ := by ring
  refine ⟨heq, ?_, hpoint⟩
  change 2 * τ ≤ rho R K γ i x
  rw [heq]
  have hpow : ‖y‖ ^ γ ≤ Λ / (2 * K * τ) := by
    calc
      _ ≤ (iterationGaugeRadius Λ K τ γ) ^ γ := Real.rpow_le_rpow hy.le hy' hγ.le
      _ = _ := by
        rw [iterationGaugeRadius, ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ hγ.ne', Real.rpow_one]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [(le_div_iff₀ (by positivity)).1 hpow]

end CellMap
end FatSingularSets
