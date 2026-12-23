module

public import FatSingularSets.CollarPromotion

@[expose] public section

/-!
# Comparison across stopping scales

Proposition 6.7 follows from the single-cell estimates, the exact stopping
representation, and the promotion identity for the high-gauge regime.
-/

open Metric Set

namespace FatSingularSets.CellMap

open ModelMap (Vec3)
open CellCutoff (center transitionScale etaFrozen norm_center_le chi_eq_zero)
open CellQuadratic (Target GradientBlocks Q)

private theorem rho_le_one_of_exterior_norm {m : ℕ} (hm : 2 ≤ m)
    {R K γ : ℝ} (hR : 8 ≤ R) (hK : 8 ≤ K) (hγ : 0 ≤ γ)
    (i : Fin m) (hφ : Function.Injective (phi R i)) {z : Vec3} (hz : 4 * R ≤ ‖z‖) :
    rho R K γ i z ≤ 1 := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hz₁ : 1 ≤ ‖z‖ := by linarith only [hz, hR]
  have hne : z ≠ center m i := by
    intro h
    rw [h] at hz₁
    linarith only [hz₁, norm_center_le i]
  have htrans : phi R i z = z :=
    warpedTranslation_of_le_norm hR₀ (fun _ ht => chi_eq_zero ht) _ (by linarith only [hz, hR])
  rw [rho_eq (by linarith only [hR]) hK₀ i hφ hne, htrans]
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsq : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
  have hpow : 1 ≤ ‖z‖ ^ γ := Real.one_le_rpow hz₁ hγ
  have hmul := mul_le_mul (by linarith only [hK] : 1 ≤ K) hsq zero_le_one hK₀.le
  have hden := mul_le_mul hmul hpow zero_le_one (by positivity)
  have hden' : 1 ≤ K * Real.sqrt m * ‖z‖ ^ γ := by simpa only [one_mul] using hden
  exact (div_le_iff₀ (zero_lt_one.trans_le hden')).2 (by simpa only [one_mul] using hden')

private theorem norm_gap_of_levels {Λ c₁ cLower cUpper ℓ τ : ℝ}
    (hΛ : 1 ≤ Λ) (hc₁ : 0 < c₁) (hcLower : 0 < cLower) (hℓ : 0 < ℓ)
    (hgap : 12 * ℓ * c₁ * cLower * cUpper * τ ≤ Λ)
    {n k : ℕ} (hnk : n < k) {a b : ℝ}
    (ha : a ≤ Λ ^ n * (2 * cUpper * τ)) (hb : Λ ^ k / cLower ≤ b) :
    a ≤ b / (6 * c₁ * ℓ) := by
  have hM : 0 < 6 * c₁ * ℓ := by positivity
  have hp : 0 ≤ Λ ^ n := pow_nonneg (zero_le_one.trans hΛ) _
  apply (le_div_iff₀ hM).2
  calc
    _ ≤ (Λ ^ n * (2 * cUpper * τ)) * (6 * c₁ * ℓ) := mul_le_mul_of_nonneg_right ha hM.le
    _ = ((12 * ℓ * c₁ * cLower * cUpper * τ) * Λ ^ n) / cLower := by
      field_simp [hcLower.ne']
      ring
    _ ≤ (Λ * Λ ^ n) / cLower :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgap hp) hcLower.le
    _ = Λ ^ (n + 1) / cLower := by rw [pow_succ']
    _ ≤ Λ ^ k / cLower := div_le_div_of_nonneg_right (pow_le_pow_right₀ hΛ hnk) hcLower.le
    _ ≤ b := hb

set_option maxHeartbeats 400000 in
/-- The three cross-scale cases give (all) for the actual series, assuming
(single), (alone), (lower), and (upper) for the marked cell gradients.
The upper bound is expressed using any common upper bound on the gauges. -/
theorem packedGradient_cellIteration_crossScale (l m : ℕ) {s α R K T ε μ δ c₁ cLower cUpper : ℝ}
    (hl : 2 ≤ l) (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    (hc₁ : 1 ≤ c₁) (hcLower : 1 ≤ cLower) (hcUpper : 1 ≤ cUpper)
    (hchoice₃ : 12 * (l : ℝ) * c₁ * cLower * cUpper * transitionScale T ε ≤ gradientScale s α m)
    (hν : 0 ≤ μ * etaFrozen (transitionScale T ε))
    (hshift : (μ * etaFrozen (transitionScale T ε)) / (gradientScale s α m - 1) ≤ δ) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let G := fun x => gradientBlocksOfDerivative l m (fderiv ℝ U x)
    let C := cantorNested R r (center m)
    let X := NearComparison.X l m R K γ T ε μ
    let regular := fun x : Vec3 => ∀ i : Fin m, x ≠ center m i
    (∀ x y ξ ζ, regular x → regular y → ‖ξ‖ ≤ δ → ‖ζ‖ ≤ δ →
      ‖X ξ x - X ζ y‖ ^ 2 / c₁ ≤ Q l m (X ξ x - X ζ y)) →
    (∀ x ξ, regular x → ‖ξ‖ ≤ δ → ‖X ξ x‖ ^ 2 / c₁ ≤ Q l m (X ξ x)) →
    (∀ x ξ, regular x → ‖ξ‖ ≤ δ → ‖x‖ ≤ 4 * R → 1 / cLower ≤ ‖X ξ x‖) →
    (∀ x ξ, regular x → ‖ξ‖ ≤ δ → ∀ b : ℝ, 1 ≤ b →
      (∀ i : Fin m, rho R K γ i x ≤ b) → ‖X ξ x‖ ≤ cUpper * b) →
    ∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, ‖G x - G y‖ ^ 2 / (8 * c₁) ≤ Q l m (G x - G y) := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (GradientBlocks l m) := inferInstance
  let _ : InnerProductSpace ℝ (GradientBlocks l m) := inferInstance
  dsimp only
  intro hsingle halone hlower hupper x hx y hy
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let τ := transitionScale T ε
  let ν := μ * etaFrozen τ
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let U := iterationLimit r (r * Λ) (center m) U₀ U₁
  let G := fun x => gradientBlocksOfDerivative l m (fderiv ℝ U x)
  let X := NearComparison.X l m R K γ T ε μ
  let P := Q l m
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 1 < Λ := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr₁ (neg_neg_of_pos hα)
  have hR₀ : 0 < R := by linarith only [hR]
  have hc₁₀ : 0 < c₁ := zero_lt_one.trans_le hc₁
  have hcL₀ : 0 < cLower := zero_lt_one.trans_le hcLower
  have hℓ₀ : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hγ₀ : 0 ≤ γ := by dsimp only [γ]; linarith only [hs, hα]
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  have hreg {z : Vec3} (hz : z ∈ stoppingExterior R r (center m)) : ∀ i : Fin m, z ≠ center m i :=
    stoppingExterior_ne_center hR₀ hz
  have hregLarge {z : Vec3} (hz : 4 * R ≤ ‖z‖) : ∀ i : Fin m, z ≠ center m i := by
    intro i heq
    have hb := norm_center_le i
    rw [heq] at hz
    linarith only [hz, hR, hb]
  have hδ {k : ℕ} (w : Fin k → Fin m) : ‖wordMarkerShift Λ ν w‖ ≤ δ :=
    (norm_wordMarkerShift_le hΛ hν w).trans hshift
  have hscale {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {A B : GradientBlocks l m}
      (h : ‖A - B‖ ^ 2 / c₁ ≤ P (A - B)) :
      ‖τ₀ • A - τ₀ • B‖ ^ 2 / (8 * c₁) ≤ P (τ₀ • A - τ₀ • B) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ₀, mul_pow,
      QuadraticMap.map_smul, smul_eq_mul, ← pow_two]
    calc
      _ = τ₀ ^ 2 * (‖A - B‖ ^ 2 / (8 * c₁)) := by ring
      _ ≤ τ₀ ^ 2 * (‖A - B‖ ^ 2 / c₁) := by
        gcongr
        linarith only [hc₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hlarge {B : GradientBlocks l m} {k : ℕ} {w : Fin k → Fin m} {z : Vec3}
      (hk : 0 < k) (hz : stoppingSource R r (center m) k z)
      (hB : B = Λ ^ k • X (wordMarkerShift Λ ν w) z) :
      Λ ^ k / cLower ≤ ‖B‖ ∧ ‖B‖ ^ 2 / c₁ ≤ P B := by
    have hl := hlower z (wordMarkerShift Λ ν w) (hreg hz.1) (hδ w)
      (mem_ball_zero_iff.mp (hz.2 hk)).le
    have ha := halone z (wordMarkerShift Λ ν w) (hreg hz.1) (hδ w)
    have hp : 0 ≤ Λ ^ k := pow_nonneg (by linarith only [hΛ]) _
    rw [hB, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    constructor
    · simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hl hp
    · rw [QuadraticMap.map_smul, smul_eq_mul, mul_pow, mul_div_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  have hfar {A B : GradientBlocks l m} {n k : ℕ} (hnk : n < k)
      (ha : ‖A‖ ≤ Λ ^ n * (2 * cUpper * τ)) (hb : Λ ^ k / cLower ≤ ‖B‖)
      (hPB : ‖B‖ ^ 2 / c₁ ≤ P B) : ‖A - B‖ ^ 2 / (8 * c₁) ≤ P (A - B) := by
    have hgap := norm_gap_of_levels hΛ.le hc₁₀ hcL₀ hℓ₀ hchoice₃ hnk ha hb
    have h' := quadratic_sub_perturbation P hc₁ hℓ₀ (CellQuadratic.abs_Q_le hl m) hPB hgap
    rw [← neg_sub B A, norm_neg, QuadraticMap.map_neg]
    exact h'
  have hordered {x y : Vec3} {k n : ℕ} {w : Fin k → Fin m} {v : Fin n → Fin m}
      {u z : Vec3} (hkn : k ≤ n)
      (hx : x = iterationWordMap r (center m) w u) (hy : y = iterationWordMap r (center m) v z)
      (hu : stoppingSource R r (center m) k u) (hz : stoppingSource R r (center m) n z) :
      ‖G x - G y‖ ^ 2 / (8 * c₁) ≤ P (G x - G y) := by
    have hxG : G x = Λ ^ k • X (wordMarkerShift Λ ν w) u := by
      rw [hx]
      exact packedGradient_cellIteration_stoppingWord l m hs hα hα' hm hR hK hT hε hτ hφ
        hchoice₁ hchoice₂ w hu
    have hyG : G y = Λ ^ n • X (wordMarkerShift Λ ν v) z := by
      rw [hy]
      exact packedGradient_cellIteration_stoppingWord l m hs hα hα' hm hR hK hT hε hτ hφ
        hchoice₁ hchoice₂ v hz
    by_cases h : k = n
    · subst n
      rw [hxG, hyG]
      exact hscale (by positivity) (hsingle u z _ _ (hreg hu.1) (hreg hz.1) (hδ w) (hδ v))
    have hlt : k < n := lt_of_le_of_ne hkn h
    obtain ⟨hl, hP⟩ := hlarge (Nat.zero_lt_of_lt hlt) hz hyG
    by_cases hρ : ∀ i : Fin m, rho R K γ i u ≤ 2 * τ
    · apply hfar hlt _ hl hP
      rw [hxG, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) _)]
      have hb := hupper u (wordMarkerShift Λ ν w) (hreg hu.1) (hδ w) (2 * τ)
        (by dsimp only [τ]; linarith only [hτ]) hρ
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
      linarith only [hb]
    · push Not at hρ
      obtain ⟨i, hi⟩ := hρ
      obtain ⟨q, _, hq, _, hGX⟩ := packedGradient_cellIteration_promote l m hs hα hα' hm hR hK
        hT hε hτ hφ hchoice₁ hchoice₂ w hu i hi
      have hxG' : G x = Λ ^ (k + 1) • X (wordMarkerShift Λ ν (Fin.snoc w i)) q := hx ▸ hGX
      by_cases h' : k + 1 = n
      · have hpow : Λ ^ (k + 1) = Λ ^ n := congrArg (fun p : ℕ => Λ ^ p) h'
        rw [hxG', hyG, hpow]
        exact hscale (by positivity) (hsingle q z _ _ (hregLarge hq) (hreg hz.1)
          (hδ (Fin.snoc w i)) (hδ v))
      · apply hfar (show k + 1 < n by omega) _ hl hP
        rw [hxG', norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) _)]
        have hb := hupper q (wordMarkerShift Λ ν (Fin.snoc w i)) (hregLarge hq) (hδ (Fin.snoc w i))
          1 le_rfl (fun j => rho_le_one_of_exterior_norm hm hR hK hγ₀ j (hφ j) hq)
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
        have hb' : cUpper ≤ 2 * cUpper * τ := by
          dsimp only [τ]
          nlinarith only [mul_le_mul_of_nonneg_left hτ (show 0 ≤ cUpper by linarith only [hcUpper]), hcUpper]
        rw [mul_one] at hb
        exact hb.trans hb'
  obtain ⟨⟨⟨k, w⟩, u⟩, ⟨hx', hu⟩, _⟩ := iteration_existsUnique_stoppingWord _ he hm hR hchoice₁ hx
  obtain ⟨⟨⟨n, v⟩, z⟩, ⟨hy', hz⟩, _⟩ := iteration_existsUnique_stoppingWord _ he hm hR hchoice₁ hy
  change ‖G x - G y‖ ^ 2 / (8 * c₁) ≤ P (G x - G y)
  rcases le_total k n with h | h
  · exact hordered h hx' hy' hu hz
  · rw [← neg_sub (G y) (G x), norm_neg, QuadraticMap.map_neg]
    exact hordered h hy' hx' hz hu

end FatSingularSets.CellMap
