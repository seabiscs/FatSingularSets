module

public import FatSingularSets.NearComparison

@[expose] public section

/-!
# Comparison in the region before rotation

The reduction in Step 2 of Proposition 4.6 to the cone error bound (pre).
-/

namespace FatSingularSets.FarComparison

open CellCutoff (center transitionScale)
open CellMap (phi rho)
open CellQuadratic (ConeBlocks GradientBlocks MarkerBlocks MarkerTarget Q Q_apply Q₂_I I norm_I_sq blockH)
open MarkerComparison (markerMatrix)
open ModelMap (Vec3)
open NearComparison (X packedGradient comparison_of_perturbation norm_blocks_le_add)

/-- The list of gauges in (gauge2) as an element of the Euclidean product. -/
noncomputable def gaugeList (m : ℕ) (R K γ : ℝ) (x : Vec3) : MarkerTarget m :=
  WithLp.toLp 2 fun i => CellMap.gauge R K γ i x

/-- The cone error (deferr) of the actual packed cell derivative. -/
noncomputable def coneError (l m : ℕ) (R K γ T ε μ : ℝ) (x : Vec3) : ConeBlocks l m :=
  (packedGradient l m R K γ T ε μ x).fst - blockH l m (1 - γ) (gaugeList m R K γ x)

/-- The Step 2 estimate for the actual shifted cell gradient, given the
cone-error secant estimate for the two points under consideration. -/
theorem comparison_of_cone_error {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c₀ cH c₂ : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₂ ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ a : ℝ}, 1 ≤ R → 8 ≤ K → 4 ≤ T →
        0 ≤ ε → 0 ≤ μ → a + c₂ * μ ≤ 1 / (6 * c₀ * cH * (l : ℝ)) →
        (∀ i : Fin m, Function.Injective (phi R i)) →
        ∀ {x y : Vec3}, (∀ j : Fin m, x ≠ center m j) → (∀ j : Fin m, y ≠ center m j) →
          ‖coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y‖ ≤
            a * ‖gaugeList m R K γ x - gaugeList m R K γ y‖ →
          ∀ ξ ζ : EuclideanSpace ℝ (Fin m),
            ‖X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤
              Q l m (X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y) := by
  obtain ⟨c₀, b, hc₀, _, hH⟩ := CellQuadratic.exists_blockH_bounds hl he hγ hγ' hchoice
  obtain ⟨c₂, hc₂, hM⟩ := MarkerLipschitz.markerBlocks_lipschitz γ
  let cH := max 2 b
  have hcH₂ : 2 ≤ cH := le_max_left _ _
  have hcH : 1 ≤ cH := (by norm_num : (1 : ℝ) ≤ 2).trans hcH₂
  have hb : b ≤ cH := le_max_right _ _
  have hcH₃ : 3 ≤ cH ^ 2 := (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) hcH₂ 2)
  refine ⟨c₀, cH, c₂, hc₀, hcH, hc₂, ?_⟩
  intro m hm R K T ε μ a hR hK hT hε hμ hsmall hφ x y hx hy hE ξ ζ
  let P := gaugeList m R K γ x
  let U := gaugeList m R K γ y
  let H₀ := blockH l m (1 - γ) P - blockH l m (1 - γ) U
  let H₁ := coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y
  let S := transitionScale T ε
  let M₁ := μ • ((WithLp.toLp 2 (fun i : Fin m => markerMatrix S γ (P i)) : MarkerBlocks m) -
    WithLp.toLp 2 (fun i : Fin m => markerMatrix S γ (U i)))
  let Z₀ : GradientBlocks l m := WithLp.toLp 2 (H₀, I m (ξ - ζ))
  let Z₁ : GradientBlocks l m := WithLp.toLp 2 (H₁, M₁)
  let d := Real.sqrt (‖P - U‖ ^ 2 + ‖ξ - ζ‖ ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d ^ 2 = ‖P - U‖ ^ 2 + ‖ξ - ζ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hT₀ : 0 < T := by linarith only [hT]
  have hS : 4 ≤ S := hT.trans (CellCutoff.le_transitionScale hT₀.le hε)
  have hX : X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y = Z₀ + Z₁ := by
    have hxM : (packedGradient l m R K γ T ε μ x).snd =
        μ • (WithLp.toLp 2 (fun i : Fin m => markerMatrix S γ (P i)) : MarkerBlocks m) :=
      MarkerDerivative.marker_derivative l m hm (T := T) (ε := ε) (μ := μ) hR hK hγ hγ' hT₀ hε hφ hx
    have hyM : (packedGradient l m R K γ T ε μ y).snd =
        μ • (WithLp.toLp 2 (fun i : Fin m => markerMatrix S γ (U i)) : MarkerBlocks m) :=
      MarkerDerivative.marker_derivative l m hm (T := T) (ε := ε) (μ := μ) hR hK hγ hγ' hT₀ hε hφ hy
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (packedGradient l m R K γ T ε μ x).fst + 0 -
        ((packedGradient l m R K γ T ε μ y).fst + 0) = H₀ + H₁
      rw [add_zero, add_zero]
      dsimp only [H₀, H₁, coneError, P, U]
      abel
    · change (packedGradient l m R K γ T ε μ x).snd + I m ξ -
        ((packedGradient l m R K γ T ε μ y).snd + I m ζ) = I m (ξ - ζ) + M₁
      rw [hxM, hyM, map_sub]
      dsimp only [M₁]
      rw [smul_sub]
      abel
  obtain ⟨hq, hLip⟩ := hH m P U
  have hmain : d ^ 2 / c₀ ≤ Q l m Z₀ := by
    rw [hd₂, Q_apply, add_div]
    change ‖P - U‖ ^ 2 / c₀ + ‖ξ - ζ‖ ^ 2 / c₀ ≤ CellQuadratic.Q₁ l m H₀ + CellQuadratic.Q₂ m (I m (ξ - ζ))
    rw [Q₂_I]
    have hc : ‖ξ - ζ‖ ^ 2 / c₀ ≤ 3 * ‖ξ - ζ‖ ^ 2 := by
      rw [div_le_iff₀ (by linarith only [hc₀] : 0 < c₀)]
      have h := mul_le_mul_of_nonneg_right hc₀ (sq_nonneg ‖ξ - ζ‖)
      nlinarith only [h, sq_nonneg ‖ξ - ζ‖]
    exact add_le_add hq hc
  have hZ₀ : ‖Z₀‖ ≤ cH * d := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, hd₂, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    change ‖H₀‖ ^ 2 + ‖I m (ξ - ζ)‖ ^ 2 ≤ cH ^ 2 * ‖P - U‖ ^ 2 + cH ^ 2 * ‖ξ - ζ‖ ^ 2
    rw [norm_I_sq]
    have h₀ : ‖H₀‖ ^ 2 ≤ cH ^ 2 * ‖P - U‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hLip.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) 2
    exact add_le_add h₀ (mul_le_mul_of_nonneg_right hcH₃ (sq_nonneg _))
  have hZ₁ : ‖Z₁‖ ≤ d / (6 * c₀ * cH * (l : ℝ)) := by
    have hp : ‖P - U‖ ≤ d := by
      apply (sq_le_sq₀ (norm_nonneg _) hd).mp
      rw [hd₂]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hm' : ‖M₁‖ ≤ c₂ * μ * ‖P - U‖ := by
      dsimp only [M₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
      exact (mul_le_mul_of_nonneg_left (hM S hS P U) hμ).trans_eq (by ring)
    have hl₀ : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    have hc : 0 ≤ 1 / (6 * c₀ * cH * (l : ℝ)) := by positivity
    calc
      _ ≤ ‖H₁‖ + ‖M₁‖ := norm_blocks_le_add H₁ M₁
      _ ≤ (a + c₂ * μ) * ‖P - U‖ := by rw [add_mul]; exact add_le_add hE hm'
      _ ≤ (1 / (6 * c₀ * cH * (l : ℝ))) * d := mul_le_mul hsmall hp (norm_nonneg _) hc
      _ = _ := by ring
  rw [hX]
  exact comparison_of_perturbation (by omega) hc₀ hcH hd hmain hZ₀ hZ₁

end FatSingularSets.FarComparison
