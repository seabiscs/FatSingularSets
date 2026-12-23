module

public import FatSingularSets.DistinctCenterComparison
public import FatSingularSets.CellSize

@[expose] public section

/-!
# Choice of the cell parameters

The constants from the individual cell estimates can be enlarged to common
constants. The parameters are then chosen simultaneously before choosing the
number of centers, and the mixed-case threshold is fixed last.
-/

namespace FatSingularSets.NearComparison

open CellMap (phi rho)
open CellCutoff (center transitionScale)
open CellQuadratic (Q MarkerTarget MarkerBlocks)
open FarComparison (coneError gaugeList)
open ModelMap (Vec3)

/-- The constants and parameters chosen before the number of copies. -/
structure CellParameters where
  c₀ : ℝ
  cH : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  R : ℝ
  K : ℝ
  T : ℝ
  ε : ℝ
  μ : ℝ
  δ : ℝ
  a : ℝ

/-- The tolerance in (sigma0). -/
noncomputable def cellTolerance (l : ℕ) (c₀ cH : ℝ) : ℝ :=
  1 / (6 * c₀ * cH * (l : ℝ))

/-- The explicit choice in (choice) and (choiceT), with the radius increased
to accommodate both constants in the cone-error estimate. -/
noncomputable def chooseCellParameters (l : ℕ) (γ C D Rmin c₀ cH c₂ c₃ : ℝ) : CellParameters :=
  let σ := cellTolerance l c₀ cH
  let R := max (max 8 Rmin) (2 * (C + 2 * D) / σ)
  let μ := σ / (4 * c₂)
  let c₄ := (cH + 1 + c₂) * Real.sqrt (1 + 8 / (1 - 2 * γ)) + 2
  { c₀ := c₀
    cH := cH
    c₂ := c₂
    c₃ := c₃
    c₄ := c₄
    R := R
    K := R
    T := max 4 (16 * (l : ℝ) * c₀ * cH ^ 2 * c₄)
    ε := σ * μ / (4 * c₃)
    μ := μ
    δ := σ * μ / 8
    a := C / R + 2 * D / R }

/-- All numerical conditions needed by the four case estimates, the size
estimates, and the mixed comparison. -/
structure CellParameters.Admissible (l : ℕ) (γ C D Rmin : ℝ) (p : CellParameters) : Prop where
  c₀_ge : 1 ≤ p.c₀
  cH_ge : 1 ≤ p.cH
  c₂_ge : 1 ≤ p.c₂
  c₃_ge : 1 ≤ p.c₃
  main_norm_le : Real.sqrt ((1 - γ) ^ 2 + 2 * (l : ℝ)) ≤ p.cH
  c₄_ge : 1 ≤ p.c₄
  c₄_eq : p.c₄ = (p.cH + 1 + p.c₂) * Real.sqrt (1 + 8 / (1 - 2 * γ)) + 2
  R_ge : 8 ≤ p.R
  R_min : Rmin ≤ p.R
  K_eq : p.K = p.R
  μ_eq : p.μ = cellTolerance l p.c₀ p.cH / (4 * p.c₂)
  ε_eq : p.ε = cellTolerance l p.c₀ p.cH * p.μ / (4 * p.c₃)
  δ_eq : p.δ = cellTolerance l p.c₀ p.cH * p.μ / 8
  K_ge : 8 ≤ p.K
  T_ge : 4 ≤ p.T
  ε_pos : 0 < p.ε
  ε_lt : p.ε < 1
  μ_pos : 0 < p.μ
  μ_lt : p.μ < 1
  δ_pos : 0 < p.δ
  δ_lt : p.δ < 1
  a_eq : p.a = C / p.R + 2 * D / p.K
  a_nonneg : 0 ≤ p.a
  a_le : p.a ≤ 1
  same_small : Real.sqrt 2 * (p.c₃ * p.ε + p.c₂ * p.μ) ≤ cellTolerance l p.c₀ p.cH
  distinct_small : p.c₃ * p.ε ≤ cellTolerance l p.c₀ p.cH * p.μ / 4
  distinct_shift : p.δ ≤ cellTolerance l p.c₀ p.cH * p.μ / 8
  near_small : p.c₃ * p.ε + Real.sqrt 3 * p.μ + Real.sqrt 3 * p.δ ≤ cellTolerance l p.c₀ p.cH
  far_small : p.a + p.c₂ * p.μ ≤ cellTolerance l p.c₀ p.cH
  mixed_threshold : 16 * (l : ℝ) * p.c₀ * p.cH ^ 2 * p.c₄ ≤ p.T

/-- Verification of the simultaneous numerical parameter choice. -/
theorem chooseCellParameters_admissible {l : ℕ} (hl : 1 ≤ l)
    {γ C D Rmin c₀ cH c₂ c₃ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc₀ : 1 ≤ c₀) (hcH : 1 ≤ cH) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃)
    (hH : Real.sqrt ((1 - γ) ^ 2 + 2 * (l : ℝ)) ≤ cH) :
    (chooseCellParameters l γ C D Rmin c₀ cH c₂ c₃).Admissible l γ C D Rmin := by
  let p := chooseCellParameters l γ C D Rmin c₀ cH c₂ c₃
  let σ := cellTolerance l c₀ cH
  let R := max (max 8 Rmin) (2 * (C + 2 * D) / σ)
  let μ := σ / (4 * c₂)
  let ε := σ * μ / (4 * c₃)
  let δ := σ * μ / 8
  let a := C / R + 2 * D / R
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (l : ℝ) := zero_lt_one.trans_le hl'
  have hc₀' := zero_lt_one.trans_le hc₀
  have hcH' := zero_lt_one.trans_le hcH
  have hc₂' := zero_lt_one.trans_le hc₂
  have hc₃' := zero_lt_one.trans_le hc₃
  have hσ₀ : 0 < σ := by dsimp only [σ, cellTolerance]; positivity
  have hσ₁ : σ ≤ 1 := by
    change 1 / (6 * c₀ * cH * (l : ℝ)) ≤ 1
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc₀) hcH) hl'
  have hR : 8 ≤ R := (le_max_left 8 Rmin).trans (le_max_left _ _)
  have hRmin : Rmin ≤ R := (le_max_right 8 Rmin).trans (le_max_left _ _)
  have hR₀ : 0 < R := by linarith only [hR]
  have hμ₀ : 0 < μ := by dsimp only [μ]; positivity
  have hμσ : μ ≤ σ / 4 := div_le_div_of_nonneg_left hσ₀.le (by norm_num) (by linarith only [hc₂])
  have hμ₁ : μ < 1 := by linarith only [hμσ, hσ₁]
  have hε₀ : 0 < ε := by dsimp only [ε]; positivity
  have hδ₀ : 0 < δ := by dsimp only [δ]; positivity
  have hσμ : σ * μ ≤ σ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ₁.le hσ₀.le
  have hεσ : ε ≤ σ / 4 := by
    calc
      _ ≤ σ * μ / 4 := div_le_div_of_nonneg_left (mul_nonneg hσ₀.le hμ₀.le) (by norm_num)
        (by linarith only [hc₃])
      _ ≤ _ := div_le_div_of_nonneg_right hσμ (by norm_num)
  have hδσ : δ ≤ σ / 8 := div_le_div_of_nonneg_right hσμ (by norm_num)
  have ha₀ : 0 ≤ a := by dsimp only [a]; positivity
  have haσ : a ≤ σ / 2 := by
    change C / R + 2 * D / R ≤ σ / 2
    rw [← add_div]
    apply (div_le_iff₀ hR₀).2
    have hb := (div_le_iff₀ hσ₀).1 (le_max_right (max 8 Rmin) (2 * (C + 2 * D) / σ))
    linarith only [hb]
  have hc₂μ : c₂ * μ = σ / 4 := by dsimp only [μ]; field_simp
  have hc₃ε : c₃ * ε = σ * μ / 4 := by dsimp only [ε]; field_simp
  have hc₃εσ : c₃ * ε ≤ σ / 4 := hc₃ε.trans_le (div_le_div_of_nonneg_right hσμ (by norm_num))
  have hsqrt₂ : Real.sqrt 2 ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt₃ : Real.sqrt 3 ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc₄ : 1 ≤ p.c₄ := by
    change 1 ≤ (cH + 1 + c₂) * Real.sqrt (1 + 8 / (1 - 2 * γ)) + 2
    have hb : 0 ≤ (cH + 1 + c₂) * Real.sqrt (1 + 8 / (1 - 2 * γ)) := by positivity
    linarith only [hb]
  refine {
    c₀_ge := hc₀
    cH_ge := hcH
    c₂_ge := hc₂
    c₃_ge := hc₃
    main_norm_le := hH
    c₄_ge := hc₄
    c₄_eq := rfl
    R_ge := hR
    R_min := hRmin
    K_eq := rfl
    μ_eq := rfl
    ε_eq := rfl
    δ_eq := rfl
    K_ge := hR
    T_ge := le_max_left _ _
    ε_pos := hε₀
    ε_lt := (show ε < 1 by linarith only [hεσ, hσ₁])
    μ_pos := hμ₀
    μ_lt := hμ₁
    δ_pos := hδ₀
    δ_lt := (show δ < 1 by linarith only [hδσ, hσ₁])
    a_eq := rfl
    a_nonneg := ha₀
    a_le := (show a ≤ 1 by linarith only [haσ, hσ₁])
    same_small := ?_
    distinct_small := hc₃ε.le
    distinct_shift := le_rfl
    near_small := ?_
    far_small := ?_
    mixed_threshold := le_max_right _ _ }
  · change Real.sqrt 2 * (c₃ * ε + c₂ * μ) ≤ σ
    rw [hc₂μ]
    have hb := mul_le_mul_of_nonneg_right hsqrt₂ (show 0 ≤ c₃ * ε + σ / 4 by positivity)
    linarith only [hb, hc₃εσ]
  · change c₃ * ε + Real.sqrt 3 * μ + Real.sqrt 3 * δ ≤ σ
    have hμb := mul_le_mul_of_nonneg_right hsqrt₃ hμ₀.le
    have hδb := mul_le_mul_of_nonneg_right hsqrt₃ hδ₀.le
    linarith only [hμb, hδb, hμσ, hδσ, hc₃εσ, hσ₀]
  · change a + c₂ * μ ≤ σ
    linarith only [haσ, hc₂μ, hσ₀]


/-- The shifted gradient at the chosen cell parameters. -/
noncomputable abbrev CellParameters.shiftedGradient (p : CellParameters) (l m : ℕ) (γ : ℝ) :=
  X l m p.R p.K γ p.T p.ε p.μ

/-- The four cell estimates at a single set of parameters, together with the
marker Lipschitz bound in the same constants. -/
structure SelectedCellEstimates (l m : ℕ) (γ : ℝ) (p : CellParameters) : Prop where
  same_center : ∀ {x y : Vec3}, (∀ j : Fin m, x ≠ center m j) → (∀ j : Fin m, y ≠ center m j) →
    ∀ i : Fin m, 1 ≤ rho p.R p.K γ i x → 1 ≤ rho p.R p.K γ i y →
      ∀ ξ ζ : EuclideanSpace ℝ (Fin m),
        let Z := p.shiftedGradient l m γ ξ x - p.shiftedGradient l m γ ζ y
        ‖Z‖ ^ 2 / (8 * p.c₀ * p.cH ^ 2) ≤ Q l m Z
  distinct_center : ∀ {x y : Vec3}, (∀ j : Fin m, x ≠ center m j) → (∀ j : Fin m, y ≠ center m j) →
    ∀ {i j : Fin m}, i ≠ j → 1 ≤ rho p.R p.K γ i x → 1 ≤ rho p.R p.K γ j y →
      ∀ {ξ ζ : EuclideanSpace ℝ (Fin m)}, ‖ξ‖ ≤ p.δ → ‖ζ‖ ≤ p.δ →
        let Z := p.shiftedGradient l m γ ξ x - p.shiftedGradient l m γ ζ y
        ‖Z‖ ^ 2 / (8 * p.c₀ * p.cH ^ 2) ≤ Q l m Z
  near_size : ∀ {x : Vec3}, (∀ j : Fin m, x ≠ center m j) →
    ∀ i : Fin m, 1 ≤ rho p.R p.K γ i x → ∀ ξ : EuclideanSpace ℝ (Fin m), ‖ξ‖ ≤ p.δ →
      let Z := p.shiftedGradient l m γ ξ x
      ‖Z‖ ^ 2 / (8 * p.c₀ * p.cH ^ 2) ≤ Q l m Z ∧
        3 * rho p.R p.K γ i x ≤ ‖Z‖ ∧ ‖Z‖ ≤ 2 * p.cH * rho p.R p.K γ i x
  far_comparison : ∀ {x y : Vec3}, (∀ j : Fin m, x ≠ center m j) → (∀ j : Fin m, y ≠ center m j) →
    ‖coneError l m p.R p.K γ p.T p.ε p.μ x - coneError l m p.R p.K γ p.T p.ε p.μ y‖ ≤
      p.a * ‖gaugeList m p.R p.K γ x - gaugeList m p.R p.K γ y‖ →
    ∀ ξ ζ : EuclideanSpace ℝ (Fin m),
      let Z := p.shiftedGradient l m γ ξ x - p.shiftedGradient l m γ ζ y
      ‖Z‖ ^ 2 / (8 * p.c₀ * p.cH ^ 2) ≤ Q l m Z
  marker_lipschitz : ∀ u v : MarkerTarget m,
    ‖(WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix
        (transitionScale p.T p.ε) γ (u i)) : MarkerBlocks m) -
      WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix
        (transitionScale p.T p.ε) γ (v i))‖ ≤ p.c₂ * ‖u - v‖

private theorem cellTolerance_le {l : ℕ} (hl : 1 ≤ l) {c₀ cH c₀' cH' : ℝ}
    (hc₀ : 1 ≤ c₀) (hcH : 1 ≤ cH) (h₀ : c₀ ≤ c₀') (hH : cH ≤ cH') :
    cellTolerance l c₀' cH' ≤ cellTolerance l c₀ cH := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have h₀₀ := zero_lt_one.trans_le hc₀
  have hH₀ := zero_lt_one.trans_le hcH
  have h₀'₀ := h₀₀.trans_le h₀
  change 1 / (6 * c₀' * cH' * (l : ℝ)) ≤ 1 / (6 * c₀ * cH * (l : ℝ))
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num))
      hH hH₀.le (by positivity)) hl'.le)

private theorem weaken_cell_coercivity {c₀ cH c₀' cH' A B : ℝ} (hc₀ : 1 ≤ c₀)
    (hcH : 1 ≤ cH) (h₀ : c₀ ≤ c₀') (hH : cH ≤ cH')
    (h : A ^ 2 / (8 * c₀ * cH ^ 2) ≤ B) : A ^ 2 / (8 * c₀' * cH' ^ 2) ≤ B := by
  have h₀₀ := zero_lt_one.trans_le hc₀
  have hH₀ := zero_lt_one.trans_le hcH
  have h₀'₀ := h₀₀.trans_le h₀
  exact (div_le_div_of_nonneg_left (sq_nonneg A) (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num))
      (pow_le_pow_left₀ hH₀.le hH 2) (sq_nonneg _) (by positivity))).trans h

/-- Simultaneous parameters for the four case estimates, independent of `m`.
The cone-error constants `C,D` and admissible lower radius `Rmin` are chosen
before calling this theorem. -/
theorem exists_selectedCellEstimates {l : ℕ} (hl : 8 ≤ l) (he : Even l)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (Rmin : ℝ) :
    ∃ p : CellParameters, p.Admissible l γ C D Rmin ∧
      ∀ {m : ℕ}, 2 ≤ m → (∀ i : Fin m, Function.Injective (phi p.R i)) →
        SelectedCellEstimates l m γ p := by
  obtain ⟨s₀, sH, s₂, s₃, hs₀, hsH, hs₂, hs₃, hsame⟩ :=
    same_center_comparison hl he hγ hγ' hchoice
  obtain ⟨d₀, dH, d₃, hd₀, hdH, hd₃, hdistinct⟩ :=
    DistinctCenterComparison.distinct_center_comparison hl he hγ hγ' hchoice
  obtain ⟨n₀, nH, n₃, hn₀, hnH, hn₃, hnear⟩ := near_center_size hl he hγ hγ' hchoice
  obtain ⟨f₀, fH, f₂, hf₀, hfH, hf₂, hfar⟩ :=
    FarComparison.comparison_of_cone_error hl he hγ hγ' hchoice
  obtain ⟨b₂, hb₂, hmarker⟩ := MarkerLipschitz.markerBlocks_lipschitz γ
  let B := Real.sqrt ((1 - γ) ^ 2 + 2 * (l : ℝ))
  let c₀ := max (max s₀ d₀) (max n₀ f₀)
  let cH := max (max (max sH dH) (max nH fH)) B
  let c₂ := max s₂ (max f₂ b₂)
  let c₃ := max (max s₃ d₃) n₃
  have hs₀' : s₀ ≤ c₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hd₀' : d₀ ≤ c₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hn₀' : n₀ ≤ c₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hf₀' : f₀ ≤ c₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hsH' : sH ≤ cH := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hdH' : dH ≤ cH := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hnH' : nH ≤ cH := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hfH' : fH ≤ cH := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hs₂' : s₂ ≤ c₂ := le_max_left _ _
  have hf₂' : f₂ ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hb₂' : b₂ ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hs₃' : s₃ ≤ c₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hd₃' : d₃ ≤ c₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hn₃' : n₃ ≤ c₃ := le_max_right _ _
  let p := chooseCellParameters l γ C D Rmin c₀ cH c₂ c₃
  have hl' : 1 ≤ l := by omega
  have hp : p.Admissible l γ C D Rmin :=
    chooseCellParameters_admissible hl' hC hD (hs₀.trans hs₀') (hsH.trans hsH')
      (hs₂.trans hs₂') (hs₃.trans hs₃') (le_max_right _ _)
  refine ⟨p, hp, ?_⟩
  intro m hm hφ
  have hR : 1 ≤ p.R := (by norm_num : (1 : ℝ) ≤ 8).trans hp.R_ge
  have hs : Real.sqrt 2 * (s₃ * p.ε + s₂ * p.μ) ≤ cellTolerance l s₀ sH := by
    refine le_trans ?_ (hp.same_small.trans (cellTolerance_le hl' hs₀ hsH hs₀' hsH'))
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hs₃' hp.ε_pos.le)
      (mul_le_mul_of_nonneg_right hs₂' hp.μ_pos.le)) (Real.sqrt_nonneg _)
  have hdσ := cellTolerance_le hl' hd₀ hdH hd₀' hdH'
  have hd : d₃ * p.ε ≤ cellTolerance l d₀ dH * p.μ / 4 :=
    ((mul_le_mul_of_nonneg_right hd₃' hp.ε_pos.le).trans hp.distinct_small).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdσ hp.μ_pos.le) (by norm_num))
  have hδ : p.δ ≤ cellTolerance l d₀ dH * p.μ / 8 := hp.distinct_shift.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdσ hp.μ_pos.le) (by norm_num))
  have hn : n₃ * p.ε + Real.sqrt 3 * p.μ + Real.sqrt 3 * p.δ ≤ cellTolerance l n₀ nH := by
    refine le_trans ?_ (hp.near_small.trans (cellTolerance_le hl' hn₀ hnH hn₀' hnH'))
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hn₃' hp.ε_pos.le) le_rfl) le_rfl
  have hf : p.a + f₂ * p.μ ≤ cellTolerance l f₀ fH :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf₂' hp.μ_pos.le)).trans
      (hp.far_small.trans (cellTolerance_le hl' hf₀ hfH hf₀' hfH'))
  refine {
    same_center := ?_
    distinct_center := ?_
    near_size := ?_
    far_comparison := ?_
    marker_lipschitz := ?_ }
  · intro x y hx hy i hxi hyi ξ ζ
    exact weaken_cell_coercivity hs₀ hsH hs₀' hsH'
      (hsame hm hR hp.K_ge hp.T_ge hp.ε_pos.le hp.ε_lt.le hp.μ_pos.le hs hφ hx hy i hxi hyi ξ ζ)
  · intro x y hx hy i j hij hxi hyj ξ ζ hξ hζ
    have hd' : d₃ * p.ε ≤ p.μ / (4 * (6 * d₀ * dH * (l : ℝ))) := hd.trans_eq (by
      unfold cellTolerance
      rw [one_div_mul_eq_div, div_div, mul_comm (6 * d₀ * dH * (l : ℝ))])
    have hδ' : p.δ ≤ p.μ / (8 * (6 * d₀ * dH * (l : ℝ))) := hδ.trans_eq (by
      unfold cellTolerance
      rw [one_div_mul_eq_div, div_div, mul_comm (6 * d₀ * dH * (l : ℝ))])
    exact weaken_cell_coercivity hd₀ hdH hd₀' hdH'
      (hdistinct hm hR hp.K_ge hp.T_ge hp.ε_pos hp.ε_lt.le hp.μ_pos.le hd' hδ' hφ hx hy hij hxi hyj hξ hζ)
  · intro x hx i hxi ξ hξ
    obtain ⟨hQ, hLower, hUpper⟩ := hnear hm hR hp.K_ge hp.T_ge hp.ε_pos.le hp.ε_lt.le
      hp.μ_pos.le hp.δ_pos.le hn hφ hx i hxi ξ hξ
    refine ⟨weaken_cell_coercivity hn₀ hnH hn₀' hnH' hQ, hLower, hUpper.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnH' (by norm_num))
      (zero_le_one.trans hxi)
  · intro x y hx hy herr ξ ζ
    exact weaken_cell_coercivity hf₀ hfH hf₀' hfH'
      (hfar hm hR hp.K_ge hp.T_ge hp.ε_pos.le hp.μ_pos.le hf hφ hx hy herr ξ ζ)
  · intro u v
    have hT₀ : 0 ≤ p.T := by linarith only [hp.T_ge]
    have hτ : 4 ≤ transitionScale p.T p.ε := hp.T_ge.trans
      (CellCutoff.le_transitionScale hT₀ hp.ε_pos.le)
    exact (hmarker _ hτ u v).trans (mul_le_mul_of_nonneg_right hb₂' (norm_nonneg _))

end FatSingularSets.NearComparison
