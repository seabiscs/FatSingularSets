module

public import FatSingularSets.RotationDerivative
public import FatSingularSets.MarkerLipschitz
public import FatSingularSets.QuadraticPerturbation

@[expose] public section

/-!
# Comparison in one active center

Step 3 of Proposition 4.6 for the shifted packed gradients (defX).
-/

open scoped InnerProductSpace

namespace FatSingularSets.NearComparison

open CellCutoff (center directionClock transitionScale branchBasis)
open CellMap (phi rho V)
open CellQuadratic (ConeBlocks GradientBlocks MarkerBlocks MarkerMatrix I Q Q_apply Q₂_I norm_I_sq blockH scalarBlocks)
open MarkerComparison (markerMatrix norm_scalarBlocks_sub_sq_ge)
open ModelMap (Vec3)
open RotationError (rotationError)

/-- The derivative of the cell map in the carrier of (defQ). -/
noncomputable def packedGradient (l m : ℕ) (R K γ T ε μ : ℝ) (x : Vec3) : GradientBlocks l m :=
  CellNull.pack (WithLp.toLp 2
    (fun b : Fin 3 => fderiv ℝ (V l m R K γ T ε μ) x (EuclideanSpace.single b 1)))

/-- The shifted cell gradient in (defX), written in the carrier of (defQ). -/
noncomputable def X (l m : ℕ) (R K γ T ε μ : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) (x : Vec3) :
    GradientBlocks l m :=
  packedGradient l m R K γ T ε μ x + WithLp.toLp 2 (0, I m ξ)

private theorem norm_markerSlot_sub {m : ℕ} (i : Fin m) (A B : MarkerMatrix) :
    ‖scalarBlocks (branchBasis i) A - scalarBlocks (branchBasis i) B‖ = ‖A - B‖ := by
  rw [MarkerComparison.scalarBlocks_branchBasis_eq_single,
    MarkerComparison.scalarBlocks_branchBasis_eq_single, ← PiLp.single_sub, PiLp.norm_single]

theorem norm_blocks_le_add {l m : ℕ} (A : ConeBlocks l m) (B : MarkerBlocks m) :
    ‖(WithLp.toLp 2 (A, B) : GradientBlocks l m)‖ ≤ ‖A‖ + ‖B‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ _
  nlinarith only [mul_nonneg (norm_nonneg A) (norm_nonneg B)]

/-- Apply Lemma 2.1 to a main term and error in the actual cell-gradient carrier. -/
theorem comparison_of_perturbation {l m : ℕ} (hl : 2 ≤ l) {c₀ cH d : ℝ}
    (hc₀ : 1 ≤ c₀) (hcH : 1 ≤ cH) (hd : 0 ≤ d) {Z₀ Z₁ : GradientBlocks l m}
    (hmain : d ^ 2 / c₀ ≤ Q l m Z₀) (hZ₀ : ‖Z₀‖ ≤ cH * d)
    (hZ₁ : ‖Z₁‖ ≤ d / (6 * c₀ * cH * (l : ℝ))) :
    ‖Z₀ + Z₁‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤ Q l m (Z₀ + Z₁) := by
  have hl₀ : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hQ (Z : GradientBlocks l m) : |Q l m Z| ≤ (l : ℝ) * ‖Z‖ ^ 2 := CellQuadratic.abs_Q_le hl m Z
  let : InnerProductSpace ℝ (ConePairing.GradientSpace l) :=
    PiLp.innerProductSpace (fun _ : Fin 3 => ModelMap.Sym3 l)
  let : InnerProductSpace ℝ (ConeBlocks l m) :=
    PiLp.innerProductSpace (fun _ : Fin m => ConePairing.GradientSpace l)
  let : InnerProductSpace ℝ (MarkerBlocks m) := PiLp.innerProductSpace (fun _ : Fin m => MarkerMatrix)
  let : InnerProductSpace ℝ (GradientBlocks l m) := WithLp.instProdInnerProductSpace
  obtain ⟨hZ, hn, _⟩ := quadratic_add_perturbation (V := GradientBlocks l m)
    (Q l m) hc₀ hcH hl₀ hd hQ hmain hZ₀ hZ₁
  exact hn.trans hZ

/-- The same-center case of (single) in Proposition 4.6. The smallness
condition is the one used in Step 3 before applying Lemma 2.1. -/
theorem same_center_comparison {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c₀ cH c₂ c₃ : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ : ℝ}, 1 ≤ R → 8 ≤ K → 4 ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ μ → Real.sqrt 2 * (c₃ * ε + c₂ * μ) ≤
          1 / (6 * c₀ * cH * (l : ℝ)) →
        (∀ i : Fin m, Function.Injective (phi R i)) →
        ∀ {x y : Vec3}, (∀ j : Fin m, x ≠ center m j) → (∀ j : Fin m, y ≠ center m j) →
          ∀ i : Fin m, 1 ≤ rho R K γ i x → 1 ≤ rho R K γ i y →
          ∀ ξ ζ : EuclideanSpace ℝ (Fin m),
            ‖X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤
              Q l m (X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y) := by
  obtain ⟨c₀, b, hc₀, _, hH⟩ := CellQuadratic.exists_blockH_bounds hl he hγ hγ' hchoice
  obtain ⟨c₂, hc₂, hM⟩ := MarkerLipschitz.markerMatrix_lipschitz γ
  obtain ⟨c₃, hc₃, hRerr⟩ := RotationError.rotationError_bounds l γ
  let cH := max 2 b
  have hcH₂ : 2 ≤ cH := le_max_left _ _
  have hcH : 1 ≤ cH := (by norm_num : (1 : ℝ) ≤ 2).trans hcH₂
  have hb : b ≤ cH := le_max_right _ _
  have hcH₃ : 3 ≤ cH ^ 2 := (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) hcH₂ 2)
  refine ⟨c₀, cH, c₂, c₃, hc₀, hcH, hc₂, hc₃, ?_⟩
  intro m hm R K T ε μ hR hK hT hε hε₁ hμ hsmall hφ x y hx hy i hxi hyi ξ ζ
  let p := CellMap.gauge R K γ i x
  let q := CellMap.gauge R K γ i y
  let a := directionClock i T ε ‖p‖
  let b' := directionClock i T ε ‖q‖
  let P := scalarBlocks a p
  let U := scalarBlocks b' q
  let H₀ := blockH l m (1 - γ) P - blockH l m (1 - γ) U
  let S := transitionScale T ε
  let M₁ := μ • (scalarBlocks (branchBasis i) (markerMatrix S γ p) -
    scalarBlocks (branchBasis i) (markerMatrix S γ q))
  let H₁ := rotationError l i γ T ε p - rotationError l i γ T ε q
  let Z₀ : GradientBlocks l m := WithLp.toLp 2 (H₀, I m (ξ - ζ))
  let Z₁ : GradientBlocks l m := WithLp.toLp 2 (H₁, M₁)
  let d := Real.sqrt (‖P - U‖ ^ 2 + ‖ξ - ζ‖ ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d ^ 2 = ‖P - U‖ ^ 2 + ‖ξ - ζ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hT₀ : 0 < T := by linarith only [hT]
  have hT₁ : 1 / 2 ≤ T := by linarith only [hT]
  have hS : 4 ≤ S := hT.trans (CellCutoff.le_transitionScale hT₀.le hε)
  have hX : X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y = Z₀ + Z₁ := by
    have hxC : (packedGradient l m R K γ T ε μ x).fst = blockH l m (1 - γ) P + rotationError l i γ T ε p :=
      RotationDerivative.cone_derivative_near_center l m hm (μ := μ) hR hK hγ hγ' hT₁ hε hφ hx i hxi
    have hyC : (packedGradient l m R K γ T ε μ y).fst = blockH l m (1 - γ) U + rotationError l i γ T ε q :=
      RotationDerivative.cone_derivative_near_center l m hm (μ := μ) hR hK hγ hγ' hT₁ hε hφ hy i hyi
    have hxM : (packedGradient l m R K γ T ε μ x).snd = μ • scalarBlocks (branchBasis i) (markerMatrix S γ p) :=
      MarkerDerivative.marker_derivative_near_center l m hm (T := T) (ε := ε) (μ := μ)
        hR hK hγ hγ' hT₀ hε hφ hx i (by linarith only [hxi])
    have hyM : (packedGradient l m R K γ T ε μ y).snd = μ • scalarBlocks (branchBasis i) (markerMatrix S γ q) :=
      MarkerDerivative.marker_derivative_near_center l m hm (T := T) (ε := ε) (μ := μ)
        hR hK hγ hγ' hT₀ hε hφ hy i (by linarith only [hyi])
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (packedGradient l m R K γ T ε μ x).fst + 0 -
        ((packedGradient l m R K γ T ε μ y).fst + 0) = H₀ + H₁
      rw [hxC, hyC, add_zero, add_zero]
      dsimp only [H₀, H₁]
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
  have hweights : ‖p - q‖ ≤ Real.sqrt 2 * d := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), hd₂]
    have hw := norm_scalarBlocks_sub_sq_ge (CellCutoff.directionClock_norm i T ε ‖p‖)
      (CellCutoff.directionClock_norm i T ε ‖q‖) (fun j => CellCutoff.directionClock_nonneg i j T ε ‖p‖)
      (fun j => CellCutoff.directionClock_nonneg i j T ε ‖q‖) p q
    change ‖p - q‖ ^ 2 / 2 ≤ ‖P - U‖ ^ 2 at hw
    linarith only [hw, sq_nonneg ‖ξ - ζ‖]
  have hZ₁ : ‖Z₁‖ ≤ d / (6 * c₀ * cH * (l : ℝ)) := by
    have hrot := (hRerr i hT₀ hε hε₁ p q).2
    have hm' : ‖M₁‖ ≤ c₂ * μ * ‖p - q‖ := by
      dsimp only [M₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, norm_markerSlot_sub]
      exact (mul_le_mul_of_nonneg_left (hM S hS p q) hμ).trans_eq (by ring)
    have hnonneg : 0 ≤ c₃ * ε + c₂ * μ := by positivity
    calc
      _ ≤ ‖H₁‖ + ‖M₁‖ := norm_blocks_le_add H₁ M₁
      _ ≤ (c₃ * ε + c₂ * μ) * ‖p - q‖ := by
        rw [add_mul]
        exact add_le_add hrot hm'
      _ ≤ (c₃ * ε + c₂ * μ) * (Real.sqrt 2 * d) := mul_le_mul_of_nonneg_left hweights hnonneg
      _ ≤ _ := by
        have hs := mul_le_mul_of_nonneg_right hsmall hd
        calc
          _ = (Real.sqrt 2 * (c₃ * ε + c₂ * μ)) * d := by ring
          _ ≤ 1 / (6 * c₀ * cH * (l : ℝ)) * d := hs
          _ = _ := by ring
  rw [hX]
  exact comparison_of_perturbation (by omega) hc₀ hcH hd hmain hZ₀ hZ₁

end FatSingularSets.NearComparison
