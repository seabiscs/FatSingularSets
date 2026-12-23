module

public import FatSingularSets.FarConeAssembly
public import FatSingularSets.GaugeWarpError
public import FatSingularSets.GaugeFreezeError

@[expose] public section

/-!
# Uniform cone error before rotation

The full secant estimate (pre), combining the checked warp and freezing bounds.
-/

namespace FatSingularSets.FarConeEstimate

open CellCutoff (center)
open CellMap (phi rho)
open FarComparison (gaugeList coneError)
open ModelMap (Vec3)
open NearComparison (X)
open CellQuadratic (Q)

/-- The uniform estimate (pre) of Lemma 4.4 for two points before rotation.
The constants and the warp-radius threshold are chosen before the number of copies. -/
theorem coneError_secant_bound {l : ℕ} (hl : 1 ≤ l) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ R₀ C : ℝ, 8 ≤ R₀ ∧ 1 ≤ C ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ : ℝ}, R₀ ≤ R → 8 ≤ K → 0 < T → 0 ≤ ε →
        ∀ {x y : Vec3}, (∀ i : Fin m, x ≠ center m i) → (∀ i : Fin m, y ≠ center m i) →
          (∀ i : Fin m, rho R K γ i x ≤ T) → (∀ i : Fin m, rho R K γ i y ≤ T) →
          ‖coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y‖ ≤
            C * (1 / R + 1 / K) * ‖gaugeList m R K γ x - gaugeList m R K γ y‖ := by
  obtain ⟨R₁, CE, hR₁, hCE, hE⟩ := GaugeWarpError.warpCorrection_secant_bound hl hγ hγ'
  obtain ⟨CW, hCW, hW⟩ := GaugeFreezeError.freezingGradient_secant_bound hl hγ hγ'
  obtain ⟨R₂, _, hInv⟩ := InverseGaugeDerivative.exists_phi_inverse
  let C := max 1 (max CE (2 * CW))
  refine ⟨max R₁ R₂, C, hR₁.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro m hm R K T ε μ hR hK hT hε x y hx hy hxr hyr
  have hR₀ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := by linarith only [hR₀, hR₁]
  have hR' : 1 ≤ R := by linarith only [hR₀, hR₁]
  have hKpos : 0 < K := by linarith only [hK]
  have hφ (i : Fin m) : Function.Injective (phi R i) := by
    obtain ⟨e, he, _, _⟩ := hInv ((le_max_right R₁ R₂).trans hR) i
    intro a b hab
    exact e.injective (by simpa only [he] using hab)
  have hE' (i : Fin m) := hE i hR₀ hKpos
    (CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR']) i (hφ i) (hx i))
    (CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR']) i (hφ i) (hy i))
  have hW' (i : Fin m) := hW hm hR' hK hφ i hx hy
  have hpre := FarConeAssembly.coneError_secant_of_component_bounds l m hm (μ := μ) hR' hK hγ hγ' hT hε
    (div_nonneg hCE hRpos.le) (div_nonneg hCW hKpos.le) hφ hx hy hxr hyr hE' hW'
  refine hpre.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hCE' : CE ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCW' : 2 * CW ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ = CE / R + (2 * CW) / K := by ring
    _ ≤ C / R + C / K := add_le_add (div_le_div_of_nonneg_right hCE' hRpos.le)
      (div_le_div_of_nonneg_right hCW' hKpos.le)
    _ = _ := by ring

/-- Step 2 of Proposition 4.6 for the actual cell map and gauge list. -/
theorem comparison_before_rotation {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ R₀ c₀ cH c₂ : ℝ, 8 ≤ R₀ ∧ 1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₂ ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ : ℝ}, R₀ ≤ R → 8 ≤ K → 4 ≤ T →
        0 ≤ ε → 0 ≤ μ → c₂ * (1 / R + 1 / K + μ) ≤ 1 / (6 * c₀ * cH * (l : ℝ)) →
        ∀ {x y : Vec3}, (∀ j : Fin m, x ≠ center m j) → (∀ j : Fin m, y ≠ center m j) →
          (∀ i : Fin m, rho R K γ i x ≤ T) → (∀ i : Fin m, rho R K γ i y ≤ T) →
          ∀ ξ ζ : EuclideanSpace ℝ (Fin m),
            ‖X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤
              Q l m (X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y) := by
  obtain ⟨R₁, C, hR₁, _, hpre⟩ := coneError_secant_bound (show 1 ≤ l by omega) hγ hγ'
  obtain ⟨R₂, _, hInv⟩ := InverseGaugeDerivative.exists_phi_inverse
  obtain ⟨c₀, cH, cM, hc₀, hcH, hcM, hcomparison⟩ :=
    FarComparison.comparison_of_cone_error hl he hγ hγ' hchoice
  let c₂ := max C cM
  refine ⟨max R₁ R₂, c₀, cH, c₂, hR₁.trans (le_max_left _ _), hc₀, hcH,
    hcM.trans (le_max_right _ _), ?_⟩
  intro m hm R K T ε μ hR hK hT hε hμ hsmall x y hx hy hxr hyr ξ ζ
  have hR₀ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := by linarith only [hR₀, hR₁]
  have hR' : 1 ≤ R := by linarith only [hR₀, hR₁]
  have hKpos : 0 < K := by linarith only [hK]
  have hTpos : 0 < T := by linarith only [hT]
  have hφ (i : Fin m) : Function.Injective (phi R i) := by
    obtain ⟨e, he, _, _⟩ := hInv ((le_max_right R₁ R₂).trans hR) i
    intro a b hab
    exact e.injective (by simpa only [he] using hab)
  have hs : C * (1 / R + 1 / K) + cM * μ ≤ 1 / (6 * c₀ * cH * (l : ℝ)) := by
    refine le_trans ?_ hsmall
    rw [mul_add c₂]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ)
  exact hcomparison hm hR' hK hT hε hμ hs hφ hx hy
    (hpre hm hR₀ hK hTpos hε hx hy hxr hyr) ξ ζ

end FatSingularSets.FarConeEstimate
