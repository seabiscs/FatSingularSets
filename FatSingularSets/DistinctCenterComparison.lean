module

public import FatSingularSets.NearComparison

@[expose] public section

/-!
# Comparison in two distinct active centers

Step 4 of Proposition 4.6, using the separate marker slots in the main term.
-/

namespace FatSingularSets.DistinctCenterComparison

open CellCutoff (center directionClock transitionScale branchBasis eta)
open CellMap (phi rho)
open CellQuadratic (ConeBlocks GradientBlocks MarkerBlocks Q I norm_I_sq blockH scalarBlocks)
open MarkerComparison (markerMatrix slotSecant)
open ModelMap (Vec3)
open RotationError (rotationError)
open NearComparison (X packedGradient comparison_of_perturbation norm_blocks_le_add)

private theorem norm_rotation_le_eta {l m : ℕ} (i : Fin m) {γ T ε c : ℝ} (hT : 4 ≤ T)
    (hε : 0 < ε) (hc : 0 ≤ c) {p : Vec3} (hp : ‖rotationError l i γ T ε p‖ ≤ c * ε * ‖p‖) :
    ‖rotationError l i γ T ε p‖ ≤ c * ε * eta (transitionScale T ε) ‖p‖ := by
  have hT₀ : 0 < T := by linarith only [hT]
  by_cases h : ‖p‖ ≤ T ∨ transitionScale T ε ≤ ‖p‖
  · rw [RotationError.rotationError_eq_zero_of_outside i hT₀ hε h, norm_zero]
    exact mul_nonneg (mul_nonneg hc hε.le) (CellCutoff.eta_mem_Icc (norm_nonneg p)).1
  · push Not at h
    rw [CellCutoff.eta_eq_self (by linarith only [hT, h.1]) h.2.le]
    exact hp

/-- The different-center case of (single) in Proposition 4.6. Its two
smallness assumptions are those selected for the remainder in Step 4. -/
theorem distinct_center_comparison {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c₀ cH c₃ : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₃ ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ δ : ℝ}, 1 ≤ R → 8 ≤ K → 4 ≤ T →
        0 < ε → ε ≤ 1 → 0 ≤ μ → c₃ * ε ≤ μ / (4 * (6 * c₀ * cH * (l : ℝ))) →
        δ ≤ μ / (8 * (6 * c₀ * cH * (l : ℝ))) →
        (∀ i : Fin m, Function.Injective (phi R i)) →
        ∀ {x y : Vec3}, (∀ k : Fin m, x ≠ center m k) → (∀ k : Fin m, y ≠ center m k) →
          ∀ {i j : Fin m}, i ≠ j → 1 ≤ rho R K γ i x → 1 ≤ rho R K γ j y →
          ∀ {ξ ζ : EuclideanSpace ℝ (Fin m)}, ‖ξ‖ ≤ δ → ‖ζ‖ ≤ δ →
            ‖X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤
              Q l m (X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y) := by
  obtain ⟨c₀, b, hc₀, _, hH⟩ := CellQuadratic.exists_blockH_bounds hl he hγ hγ' hchoice
  obtain ⟨c₃, hc₃, hRerr⟩ := RotationError.rotationError_bounds l γ
  let cH := max 2 b
  have hcH₂ : 2 ≤ cH := le_max_left _ _
  have hcH : 1 ≤ cH := (by norm_num : (1 : ℝ) ≤ 2).trans hcH₂
  have hb : b ≤ cH := le_max_right _ _
  have hcH₃ : 3 ≤ cH ^ 2 := (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) hcH₂ 2)
  refine ⟨c₀, cH, c₃, hc₀, hcH, hc₃, ?_⟩
  intro m hm R K T ε μ δ hR hK hT hε hε₁ hμ hsmall hδ hφ x y hx hy i j hij hxi hyj ξ ζ hξ hζ
  let p := CellMap.gauge R K γ i x
  let q := CellMap.gauge R K γ j y
  let P := scalarBlocks (directionClock i T ε ‖p‖) p
  let U := scalarBlocks (directionClock j T ε ‖q‖) q
  let H₀ := blockH l m (1 - γ) P - blockH l m (1 - γ) U
  let S := transitionScale T ε
  let M₀ := slotSecant μ i j (markerMatrix S γ p) (markerMatrix S γ q)
  let H₁ := rotationError l i γ T ε p - rotationError l j γ T ε q
  let Z₀ : GradientBlocks l m := WithLp.toLp 2 (H₀, M₀)
  let Z₁ : GradientBlocks l m := WithLp.toLp 2 (H₁, I m (ξ - ζ))
  let D := Real.sqrt (eta S ‖p‖ ^ 2 + eta S ‖q‖ ^ 2)
  let d := Real.sqrt (‖P - U‖ ^ 2 + μ ^ 2 * D ^ 2)
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hD₂ : D ^ 2 = eta S ‖p‖ ^ 2 + eta S ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d ^ 2 = ‖P - U‖ ^ 2 + μ ^ 2 * D ^ 2 := Real.sq_sqrt (by positivity)
  have hT₀ : 0 < T := by linarith only [hT]
  have hT₁ : 1 / 2 ≤ T := by linarith only [hT]
  have hS : 1 ≤ S := (by linarith only [hT] : 1 ≤ T).trans (CellCutoff.le_transitionScale hT₀.le hε.le)
  have hX : X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y = Z₀ + Z₁ := by
    have hxC : (packedGradient l m R K γ T ε μ x).fst = blockH l m (1 - γ) P + rotationError l i γ T ε p :=
      RotationDerivative.cone_derivative_near_center l m hm (μ := μ) hR hK hγ hγ' hT₁ hε.le hφ hx i hxi
    have hyC : (packedGradient l m R K γ T ε μ y).fst = blockH l m (1 - γ) U + rotationError l j γ T ε q :=
      RotationDerivative.cone_derivative_near_center l m hm (μ := μ) hR hK hγ hγ' hT₁ hε.le hφ hy j hyj
    have hxM : (packedGradient l m R K γ T ε μ x).snd = μ • scalarBlocks (branchBasis i) (markerMatrix S γ p) :=
      MarkerDerivative.marker_derivative_near_center l m hm (T := T) (ε := ε) (μ := μ)
        hR hK hγ hγ' hT₀ hε.le hφ hx i (by linarith only [hxi])
    have hyM : (packedGradient l m R K γ T ε μ y).snd = μ • scalarBlocks (branchBasis j) (markerMatrix S γ q) :=
      MarkerDerivative.marker_derivative_near_center l m hm (T := T) (ε := ε) (μ := μ)
        hR hK hγ hγ' hT₀ hε.le hφ hy j (by linarith only [hyj])
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (packedGradient l m R K γ T ε μ x).fst + 0 -
        ((packedGradient l m R K γ T ε μ y).fst + 0) = H₀ + H₁
      rw [hxC, hyC, add_zero, add_zero]
      dsimp only [H₀, H₁]
      abel
    · change (packedGradient l m R K γ T ε μ x).snd + I m ξ -
        ((packedGradient l m R K γ T ε μ y).snd + I m ζ) = M₀ + I m (ξ - ζ)
      rw [hxM, hyM, map_sub]
      dsimp only [M₀, slotSecant]
      rw [smul_sub, MarkerComparison.scalarBlocks_branchBasis_eq_single,
        MarkerComparison.scalarBlocks_branchBasis_eq_single]
      abel
  obtain ⟨hcone, hLip⟩ := hH m P U
  obtain ⟨hmain, hZ₀₂⟩ := MarkerComparison.distinct_marker_main_term hij hS hγ.le hγ'.le μ
    hxi hyj P U hc₀ hcH₃ hcone (hLip.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  have hmain' : d ^ 2 / c₀ ≤ Q l m Z₀ := by rwa [hd₂, hD₂]
  have hZ₀ : ‖Z₀‖ ≤ cH * d := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow, hd₂, hD₂]
  have hηp : 1 ≤ eta S ‖p‖ := CellCutoff.one_le_eta hS hxi
  have hηq : 1 ≤ eta S ‖q‖ := CellCutoff.one_le_eta hS hyj
  have hD₁ : 1 ≤ D := by
    apply (sq_le_sq₀ (by norm_num) hD₀).mp
    rw [hD₂]
    have h := pow_le_pow_left₀ zero_le_one hηp 2
    linarith only [h, sq_nonneg (eta S ‖q‖)]
  have hηsum : eta S ‖p‖ + eta S ‖q‖ ≤ (3 / 2 : ℝ) * D := by
    apply (sq_le_sq₀ (by linarith only [hηp, hηq]) (by positivity)).mp
    rw [mul_pow, hD₂]
    nlinarith only [sq_nonneg (eta S ‖p‖ - eta S ‖q‖), sq_nonneg (eta S ‖p‖), sq_nonneg (eta S ‖q‖)]
  have hμD : μ * D ≤ d := by
    apply (sq_le_sq₀ (by positivity) hd).mp
    rw [mul_pow, hd₂]
    linarith only [sq_nonneg ‖P - U‖]
  let σ := (6 * c₀ * cH * (l : ℝ))⁻¹
  have hl₀ : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hsmall' : c₃ * ε ≤ σ * μ / 4 := hsmall.trans_eq (by dsimp only [σ]; ring)
  have hδ' : δ ≤ σ * μ / 8 := hδ.trans_eq (by dsimp only [σ]; ring)
  have hZ₁ : ‖Z₁‖ ≤ d / (6 * c₀ * cH * (l : ℝ)) := by
    have hp := norm_rotation_le_eta i hT hε (zero_le_one.trans hc₃) (hRerr i hT₀ hε.le hε₁ p p).1
    have hq := norm_rotation_le_eta j hT hε (zero_le_one.trans hc₃) (hRerr j hT₀ hε.le hε₁ q q).1
    have hconeErr : ‖H₁‖ ≤ (3 / 8 : ℝ) * (σ * μ * D) := by
      calc
        _ ≤ ‖rotationError l i γ T ε p‖ + ‖rotationError l j γ T ε q‖ := norm_sub_le _ _
        _ ≤ c₃ * ε * (eta S ‖p‖ + eta S ‖q‖) := by rw [mul_add]; exact add_le_add hp hq
        _ ≤ (σ * μ / 4) * ((3 / 2 : ℝ) * D) := by
          exact mul_le_mul hsmall' hηsum (by linarith only [hηp, hηq]) (by positivity)
        _ = _ := by ring
    have hmark : ‖I m (ξ - ζ)‖ ≤ 4 * δ := by
      have hI : ‖I m (ξ - ζ)‖ ≤ 2 * ‖ξ - ζ‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        rw [norm_I_sq, mul_pow]
        nlinarith only [sq_nonneg ‖ξ - ζ‖]
      have hn := mul_le_mul_of_nonneg_left ((norm_sub_le ξ ζ).trans (add_le_add hξ hζ)) (show (0 : ℝ) ≤ 2 by norm_num)
      exact hI.trans (hn.trans_eq (by ring))
    have hmark' : ‖I m (ξ - ζ)‖ ≤ (1 / 2 : ℝ) * (σ * μ * D) := by
      have h := mul_le_mul_of_nonneg_left hδ' (show (0 : ℝ) ≤ 4 by norm_num)
      have h' := mul_le_mul_of_nonneg_left hD₁ (show 0 ≤ σ * μ by positivity)
      linarith only [hmark, h, h']
    calc
      _ ≤ ‖H₁‖ + ‖I m (ξ - ζ)‖ := norm_blocks_le_add H₁ _
      _ ≤ σ * μ * D := by linarith only [hconeErr, hmark', show 0 ≤ σ * μ * D by positivity]
      _ ≤ σ * d := by
        have h := mul_le_mul_of_nonneg_left hμD hσ
        linarith only [h]
      _ = _ := by dsimp only [σ]; ring
  rw [hX]
  exact comparison_of_perturbation (by omega) hc₀ hcH hd hmain' hZ₀ hZ₁

end FatSingularSets.DistinctCenterComparison
