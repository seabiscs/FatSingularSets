module

public import FatSingularSets.CellParameterChoice
public import FatSingularSets.SingleCellComparison
public import FatSingularSets.GaugeWarpError
public import FatSingularSets.FarConeAssembly

@[expose] public section

/-! Uniform single-cell estimates from the background-freezing secant bound. -/

open Metric Set
open FatSingularSets.CellMap FatSingularSets.CellCutoff
open FatSingularSets.FarComparison (gaugeList coneError)
open FatSingularSets.FarConeRepresentation (warpCorrection freezingGradient)
open FatSingularSets.ModelMap (Vec3)

namespace FatSingularSets.NearComparison

/-- All four estimates of Proposition 5.1 are obtained with one choice
of parameters, independent of the number of copies. The only remaining
input is the secant estimate for the actual background-freezing gradient. -/
theorem exists_uniformCellBounds_of_freezing_secant (Rmin : ℝ) {l : ℕ} (hl : 8 ≤ l) (he : Even l)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ))
    {D : ℝ} (hD : 0 ≤ D)
    (hfreeze : ∀ {m : ℕ}, 2 ≤ m → ∀ {R K : ℝ}, 8 ≤ R → 8 ≤ K →
      (∀ i : Fin m, Function.Injective (phi R i)) →
      ∀ {x y : Vec3}, (∀ i : Fin m, x ≠ center m i) → (∀ i : Fin m, y ≠ center m i) →
        ∀ i : Fin m, ‖freezingGradient l R K γ i x - freezingGradient l R K γ i y‖ ≤
          D / K * ‖gauge R K γ i x - gauge R K γ i y‖) :
    ∃ (R K T ε μ δ c₁ cLower cUpper c₀ cH c₂ c₃ : ℝ),
      Rmin ≤ R ∧ K = R ∧
      1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
      μ = cellTolerance l c₀ cH / (4 * c₂) ∧
      ε = cellTolerance l c₀ cH * μ / (4 * c₃) ∧
      δ = cellTolerance l c₀ cH * μ / 8 ∧
      8 ≤ R ∧ 8 ≤ K ∧ 4 ≤ T ∧ 0 < ε ∧ ε < 1 ∧ 0 < μ ∧ μ < 1 ∧ 0 < δ ∧ δ < 1 ∧
      1 ≤ c₁ ∧ 1 ≤ cLower ∧ 1 ≤ cUpper ∧
      ∀ {m : ℕ}, 2 ≤ m → (∀ i : Fin m, Function.Injective (phi R i)) ∧
        HasSingleCellBounds l m R K γ T ε μ δ c₁ cLower cUpper := by
  obtain ⟨R₀, C, _, hC, hwarp⟩ :=
    GaugeWarpError.warpCorrection_secant_bound (by omega : 1 ≤ l) hγ hγ'
  obtain ⟨R₁, _, hinv⟩ := InverseGaugeDerivative.exists_phi_inverse
  obtain ⟨p, hp, hcases⟩ := exists_selectedCellEstimates hl he hγ hγ' hchoice hC hD
    (max (max R₀ R₁) Rmin)
  have hRboth : max R₀ R₁ ≤ p.R := (le_max_left _ _).trans hp.R_min
  let c₁ := 64 * p.c₀ * p.cH ^ 2
  let cLower := p.K * (4 * p.R + 1) ^ γ
  let cUpper := max (2 * p.cH) p.c₄
  have hc₁ : 1 ≤ c₁ := by
    change 1 ≤ 64 * p.c₀ * p.cH ^ 2
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hp.c₀_ge) (one_le_pow₀ hp.cH_ge)
  have hcLower : 1 ≤ cLower := by
    change 1 ≤ p.K * (4 * p.R + 1) ^ γ
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hp.K_ge])
      (Real.one_le_rpow (by linarith only [hp.R_ge]) hγ.le)
  have hcUpper : 1 ≤ cUpper := hp.c₄_ge.trans (le_max_right _ _)
  refine ⟨p.R, p.K, p.T, p.ε, p.μ, p.δ, c₁, cLower, cUpper,
    p.c₀, p.cH, p.c₂, p.c₃, (le_max_right _ _).trans hp.R_min,
    hp.K_eq, hp.c₀_ge, hp.cH_ge, hp.c₂_ge, hp.c₃_ge, hp.μ_eq, hp.ε_eq, hp.δ_eq,
    hp.R_ge, hp.K_ge, hp.T_ge, hp.ε_pos, hp.ε_lt, hp.μ_pos, hp.μ_lt, hp.δ_pos, hp.δ_lt,
    hc₁, hcLower, hcUpper, ?_⟩
  intro m hm
  have hφ (i : Fin m) : Function.Injective (phi p.R i) := by
    obtain ⟨e, heq, _, _⟩ := hinv ((le_max_right R₀ R₁).trans hRboth) i
    exact (funext heq : (e : Vec3 → Vec3) = phi p.R i) ▸ e.injective
  refine ⟨hφ, ?_⟩
  have hR : 1 ≤ p.R := by linarith only [hp.R_ge]
  have hK : 0 < p.K := by linarith only [hp.K_ge]
  have hT : 0 < p.T := by linarith only [hp.T_ge]
  have heq := hcases hm hφ
  have hErr {x y : Vec3} (hx : ∀ i : Fin m, x ≠ center m i)
      (hy : ∀ i : Fin m, y ≠ center m i)
      (hxr : ∀ i : Fin m, rho p.R p.K γ i x ≤ p.T)
      (hyr : ∀ i : Fin m, rho p.R p.K γ i y ≤ p.T) :
      ‖coneError l m p.R p.K γ p.T p.ε p.μ x - coneError l m p.R p.K γ p.T p.ε p.μ y‖ ≤
        p.a * ‖gaugeList m p.R p.K γ x - gaugeList m p.R p.K γ y‖ := by
    rw [hp.a_eq, mul_div_assoc]
    exact FarConeAssembly.coneError_secant_of_component_bounds l m hm (μ := p.μ) hR hp.K_ge hγ hγ'
      hT hp.ε_pos.le (div_nonneg hC (by linarith only [hp.R_ge]))
      (div_nonneg hD hK.le) hφ hx hy hxr hyr
      (fun i => hwarp i ((le_max_left R₀ R₁).trans hRboth) hK
        (phi_ne_zero (by linarith only [hR]) i (hφ i) (hx i))
        (phi_ne_zero (by linarith only [hR]) i (hφ i) (hy i)))
      (hfreeze hm hp.R_ge hp.K_ge hφ hx hy)
  refine hasSingleCellBounds_of_cases hl hm hR hp.K_ge hγ hγ' hp.T_ge hp.ε_pos.le hp.μ_pos.le hφ
    hp.c₀_ge hp.cH_ge hp.mixed_threshold ?_ ?_ ?_ ?_
  · intro x y ξ ζ hx hy _ _ hxr hyr
    exact heq.far_comparison hx hy
      (hErr hx hy (fun i => (rho_le_maxGauge _ _ _ _ i).trans hxr)
        (fun i => (rho_le_maxGauge _ _ _ _ i).trans hyr)) ξ ζ
  · intro x y ξ ζ hx hy hξ hζ hxr hyr
    obtain ⟨i, hi⟩ := exists_rho_eq_maxGauge (by omega : 0 < m) p.R p.K γ x
    obtain ⟨j, hj⟩ := exists_rho_eq_maxGauge (by omega : 0 < m) p.R p.K γ y
    by_cases hij : i = j
    · subst j
      exact heq.same_center hx hy i (hi ▸ hxr) (hj ▸ hyr) ξ ζ
    · exact heq.distinct_center hx hy hij (hi ▸ hxr) (hj ▸ hyr) hξ hζ
  · intro x ξ hx hξ hxr
    obtain ⟨i, hi⟩ := exists_rho_eq_maxGauge (by omega : 0 < m) p.R p.K γ x
    rw [hi]
    exact heq.near_size hx i (hi ▸ hxr) ξ hξ
  · intro x ξ hx hξ hx₁
    have hxr (i : Fin m) : rho p.R p.K γ i x ≤ p.T :=
      ((rho_le_maxGauge _ _ _ _ i).trans hx₁).trans (by linarith only [hp.T_ge])
    rw [hp.c₄_eq]
    exact far_gradient_size_of_cone_secant hl hm hp.R_ge hp.K_ge hγ hγ' hp.T_ge
      hp.ε_pos.le hp.μ_pos.le hp.μ_lt.le hp.δ_lt.le hp.a_le hp.c₂_ge hp.main_norm_le hφ
      heq.marker_lipschitz hx hx₁ (fun _ hy hyr => hErr hx hy hxr hyr) ξ hξ

end FatSingularSets.NearComparison
