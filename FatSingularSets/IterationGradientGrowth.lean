module

public import FatSingularSets.CollarPromotion
public import FatSingularSets.CellSize

@[expose] public section

/-! From the cell sizes to the pointwise gradient growth in the iteration. -/

open Metric Set
open FatSingularSets.CellMap FatSingularSets.CellCutoff
open scoped NNReal
open FatSingularSets.ModelMap (Vec3)
open FatSingularSets.NearComparison (X)

namespace FatSingularSets

/-- The factor ρ in the local size estimate is at most Λ on
the actual exterior stopping region. -/
theorem rho_le_gradientScale_of_stoppingExterior {s α R K : ℝ} {m : ℕ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {y : Vec3}
    (hy : y ∈ stoppingExterior R (lengthScale s m) (center m)) (i : Fin m) :
    rho R K (s / 2 + α) i y ≤ gradientScale s α m := by
  let r := lengthScale s m
  let γ := s / 2 + α
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ₁ : 1 ≤ gradientScale s α m :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁.le (neg_nonpos.mpr hα.le)
  by_cases h : 1 / 2 ≤ rho R K γ i y
  · have hR₀ : 0 < R := by linarith only [hR]
    have hK₀ : 0 < K := by linarith only [hK]
    have hγ : 0 < γ := by dsimp [γ]; linarith only [hs, hα]
    have hγ' : γ < 1 / 2 := by dsimp [γ]; linarith only [hα']
    have hyc := stoppingExterior_ne_center hR₀ hy i
    have hg : y ∈ {x | x ≠ center m i ∧ (1 : ℝ) / 2 ≤ rho R K γ i x} := ⟨hyc, h⟩
    rw [rho_superlevel_eq hm (by linarith only [hR]) hK hγ hγ' (by norm_num) i (hφ i)] at hg
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp
      (center_closedBall_subset_unit i (gauge_radius_le hm hK hγ hγ' (by norm_num)) hg.1)
    have hφy : phi R i y = y - center m i :=
      warpedTranslation_of_norm_le hR₀ (fun _ ht => chi_eq_one ht.2) _
        (hy1.le.trans (by linarith only [hR]))
    have hrad : 4 * R * r ≤ ‖y - center m i‖ := by
      by_contra! hsmall
      let z := r⁻¹ • (y - center m i)
      have hz : z ∈ ball 0 (4 * R) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        exact (inv_mul_lt_iff₀ hr).2 (by linarith only [hsmall])
      apply hy
      exact mem_iUnion.mpr ⟨i, z, hz, by
        rw [iterationCellMap, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]⟩
    have hpow : r ^ γ ≤ ‖y - center m i‖ ^ γ := by
      apply Real.rpow_le_rpow hr.le _ hγ.le
      exact (by nlinarith only [hR, hr] : r ≤ 4 * R * r).trans hrad
    have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (zero_lt_one.trans hm₁)
    have hden : Real.sqrt m * r ^ γ ≤ K * Real.sqrt m * ‖y - center m i‖ ^ γ := by
      calc
        _ ≤ Real.sqrt m * ‖y - center m i‖ ^ γ := mul_le_mul_of_nonneg_left hpow hsqrt.le
        _ = 1 * Real.sqrt m * ‖y - center m i‖ ^ γ := by rw [one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hK]) hsqrt.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
    rw [rho_eq (by linarith only [hR]) hK₀ i (hφ i) hyc, hφy,
      (iteration_scales hs hα' hm).2.1]
    change 1 / _ ≤ r ^ (-γ) / Real.sqrt m
    rw [Real.rpow_neg hr.le]
    have heq : (r ^ γ)⁻¹ / Real.sqrt m = 1 / (Real.sqrt m * r ^ γ) := by
      simp only [div_eq_mul_inv, mul_inv, one_mul, mul_comm]
    rw [heq]
    exact one_div_le_one_div_of_le (mul_pos hsqrt (Real.rpow_pos_of_pos hr _)) hden
  · exact (le_of_not_ge h).trans (by linarith only [hΛ₁])

/-- In particular the maximum gauge obeys the bound used in (size). -/
theorem maxGauge_le_gradientScale_of_stoppingExterior {s α R K : ℝ} {m : ℕ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {y : Vec3}
    (hy : y ∈ stoppingExterior R (lengthScale s m) (center m)) :
    NearComparison.maxGauge m R K (s / 2 + α) y ≤ gradientScale s α m := by
  let L : ℝ≥0 := ⟨gradientScale s α m, Real.rpow_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg m) _) _⟩
  change _ ≤ (L : ℝ)
  rw [NearComparison.maxGauge, NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  exact rho_le_gradientScale_of_stoppingExterior hs hα hα' hm hR hK hφ hy i

/-- Distance comparison and the exact word derivative transfer both
single-cell size bounds of Proposition 5.1 to the estimate in Proposition 6.6. -/
theorem iteration_gradient_growth (l m : ℕ) {s α R K T ε μ δ a b : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    (ha : 0 < a) (hb : 0 < b)
    (hν : 0 ≤ μ * etaFrozen (transitionScale T ε))
    (hδ : μ * etaFrozen (transitionScale T ε) / (gradientScale s α m - 1) ≤ δ)
    (hLower : ∀ y : Vec3, y ∈ stoppingInterior R (lengthScale s m) (center m) →
      ∀ ξ : EuclideanSpace ℝ (Fin m), ‖ξ‖ ≤ δ →
      a ≤ ‖X l m R K (s / 2 + α) T ε μ ξ y‖)
    (hUpper : ∀ y : Vec3, y ∈ stoppingInterior R (lengthScale s m) (center m) →
      ∀ ξ : EuclideanSpace ℝ (Fin m), ‖ξ‖ ≤ δ →
      ‖X l m R K (s / 2 + α) T ε μ ξ y‖ ≤ b * max 1 (NearComparison.maxGauge m R K (s / 2 + α) y)) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let C := cantorNested R r (center m)
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x : Vec3, 0 < infDist x C → infDist x C < (4 * R - 1) * r →
      1 / (c * infDist x C ^ α) ≤ ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ∧
        ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ≤ c / infDist x C ^ α := by
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let A := (4 * R + 1) ^ α
  let C := cantorNested R r (center m)
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 1 < Λ := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr₁ (neg_neg_of_pos hα)
  let c := max 1 (max (Λ / a) (b * Λ * A))
  have hc : 1 ≤ c := le_max_left _ _
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hcLow : Λ ≤ c * a := (div_le_iff₀ ha).1 ((le_max_left _ _).trans (le_max_right _ _))
  have hcHigh : b * Λ * A ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  refine ⟨c, hc, fun x hd hd' => ?_⟩
  have hx : x ∉ C := fun h => (infDist_zero_of_mem h).not_gt hd
  obtain ⟨⟨⟨k, w⟩, y⟩, ⟨hw, hy⟩, _⟩ :=
    iteration_existsUnique_stoppingWord _ he hm hR hchoice₁ hx
  change x = iterationWordMap r (center m) w y at hw
  change stoppingSource R r (center m) k y at hy
  subst x
  have hk : 0 < k := by
    by_contra! hk
    have hz : k = 0 := by omega
    subst k
    rw [iterationWordMap_zero] at hd'
    exact hd'.not_ge (iteration_exterior_infDist_lower _ he hm hR hchoice₁ hy.1)
  have hy₀ : y ∈ stoppingInterior R r (center m) := ⟨hy.1, hy.2 hk⟩
  have hdBounds := iteration_interior_infDist_bounds _ he hm hR hchoice₁ w hy₀
  let d := infDist (iterationWordMap r (center m) w y) C
  have hd₀ : 0 < d := hd
  have hdLow : r ^ (k + 1) ≤ d := by
    calc
      _ = 1 * r ^ (k + 1) := by rw [one_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith only [hR] : 1 ≤ 4 * R - 1)
        (pow_nonneg hr.le _)).trans hdBounds.1
  have hScale (j : ℕ) : (r ^ j) ^ α = (Λ ^ j)⁻¹ := by
    change (r ^ j) ^ α = ((r ^ (-α)) ^ j)⁻¹
    rw [Real.rpow_neg hr.le, inv_pow, inv_inv, ← Real.rpow_natCast_mul hr.le,
      mul_comm (j : ℝ), Real.rpow_mul_natCast hr.le]
  have hpowLow := Real.rpow_le_rpow (pow_nonneg hr.le (k + 1)) hdLow hα.le
  rw [hScale, pow_succ] at hpowLow
  have hpowHigh := Real.rpow_le_rpow hd₀.le hdBounds.2 hα.le
  rw [Real.mul_rpow (by linarith only [hR]) (pow_nonneg hr.le _), hScale] at hpowHigh
  let ν := μ * etaFrozen (transitionScale T ε)
  let ξ := wordMarkerShift Λ ν w
  have hξ : ‖ξ‖ ≤ δ := (norm_wordMarkerShift_le hΛ hν w).trans hδ
  rw [packedGradient_cellIteration_stoppingWord l m hs hα hα' hm hR hK hT hε hS hφ
    hchoice₁ hchoice₂ w hy, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (zero_lt_one.trans hΛ) _)]
  change 1 / (c * d ^ α) ≤ Λ ^ k * ‖X l m R K (s / 2 + α) T ε μ ξ y‖ ∧
    Λ ^ k * ‖X l m R K (s / 2 + α) T ε μ ξ y‖ ≤ c / d ^ α
  have hΛk : 0 < Λ ^ k := pow_pos (zero_lt_one.trans hΛ) _
  have hdα : 0 < d ^ α := Real.rpow_pos_of_pos hd₀ _
  have hmax : max 1 (NearComparison.maxGauge m R K (s / 2 + α) y) ≤ Λ :=
    max_le hΛ.le (maxGauge_le_gradientScale_of_stoppingExterior hs hα hα' hm hR hK hφ hy.1)
  have hXlow := mul_le_mul_of_nonneg_left (hLower y hy₀ ξ hξ) hΛk.le
  have hXhigh := mul_le_mul_of_nonneg_left
    ((hUpper y hy₀ ξ hξ).trans (mul_le_mul_of_nonneg_left hmax hb.le)) hΛk.le
  constructor
  · apply le_trans _ hXlow
    apply (div_le_iff₀ (mul_pos hc₀ hdα)).2
    have h := mul_le_mul_of_nonneg_left hpowLow (mul_nonneg hΛk.le (by positivity : 0 ≤ a * c))
    have hkey : 1 ≤ ((Λ ^ k * Λ)⁻¹) * (Λ ^ k * (a * c)) := by
      rw [mul_comm, ← div_eq_mul_inv]
      apply (le_div_iff₀' (mul_pos hΛk (zero_lt_one.trans hΛ))).2
      nlinarith only [mul_le_mul_of_nonneg_left hcLow hΛk.le]
    nlinarith only [h, hkey]
  · apply (le_div_iff₀ hdα).2
    have h := mul_le_mul_of_nonneg_right hXhigh hdα.le
    have h' := mul_le_mul_of_nonneg_left hpowHigh (by positivity : 0 ≤ Λ ^ k * (b * Λ))
    have hcancel : (Λ ^ k * (b * Λ)) * (A * (Λ ^ k)⁻¹) = b * Λ * A := by
      field_simp
    change d ^ α ≤ A * (Λ ^ k)⁻¹ at hpowHigh
    rw [hcancel] at h'
    exact (h.trans h').trans hcHigh

end FatSingularSets
