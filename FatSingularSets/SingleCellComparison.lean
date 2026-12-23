module

public import FatSingularSets.FarCellSize

@[expose] public section

/-! Case assembly for the comparison and size bounds in Proposition 5.1. -/

open Metric Set
open FatSingularSets.CellMap FatSingularSets.CellCutoff FatSingularSets.CellQuadratic
open FatSingularSets.ModelMap (Vec3)
open FatSingularSets.FarComparison (gaugeList)
open scoped NNReal

namespace FatSingularSets.NearComparison

theorem exists_rho_eq_maxGauge {m : ℕ} (hm : 0 < m) (R K γ : ℝ) (x : Vec3) :
    ∃ i : Fin m, maxGauge m R K γ x = rho R K γ i x := by
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin m)) ⟨i₀, Finset.mem_univ _⟩
    (fun j => ‖gauge R K γ j x‖₊)
  exact ⟨i, congrArg NNReal.toReal hi⟩

/-- Conditions (single), (alone), (lower), and (upper) on the actual
shifted cell derivative. -/
def HasSingleCellBounds (l m : ℕ) (R K γ T ε μ δ c₁ cLower cUpper : ℝ) : Prop :=
  let Z := X l m R K γ T ε μ
  let regular := fun x : Vec3 => ∀ i : Fin m, x ≠ center m i
  (∀ x y ξ ζ, regular x → regular y → ‖ξ‖ ≤ δ → ‖ζ‖ ≤ δ →
    ‖Z ξ x - Z ζ y‖ ^ 2 / c₁ ≤ Q l m (Z ξ x - Z ζ y)) ∧
  (∀ x ξ, regular x → ‖ξ‖ ≤ δ → ‖Z ξ x‖ ^ 2 / c₁ ≤ Q l m (Z ξ x)) ∧
  (∀ x ξ, regular x → ‖ξ‖ ≤ δ → ‖x‖ ≤ 4 * R → 1 / cLower ≤ ‖Z ξ x‖) ∧
  (∀ x ξ, regular x → ‖ξ‖ ≤ δ → ‖Z ξ x‖ ≤ cUpper * max 1 (maxGauge m R K γ x))

/-- The selected comparisons and separate size estimates imply all four
bounds, including the mixed near/far case and the limit at infinity. -/
theorem hasSingleCellBounds_of_cases {l m : ℕ} (hl : 8 ≤ l) (hm : 2 ≤ m)
    {R K γ T ε μ δ c₀ cH c₄ : ℝ}
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 4 ≤ T) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hc₀ : 1 ≤ c₀) (hcH : 1 ≤ cH)
    (hlarge : 16 * (l : ℝ) * c₀ * cH ^ 2 * c₄ ≤ T) :
    let Z := X l m R K γ T ε μ
    let regular := fun x : Vec3 => ∀ i : Fin m, x ≠ center m i
    let c := 8 * c₀ * cH ^ 2
    (∀ x y ξ ζ, regular x → regular y → ‖ξ‖ ≤ δ → ‖ζ‖ ≤ δ →
      maxGauge m R K γ x ≤ T → maxGauge m R K γ y ≤ T →
      ‖Z ξ x - Z ζ y‖ ^ 2 / c ≤ Q l m (Z ξ x - Z ζ y)) →
    (∀ x y ξ ζ, regular x → regular y → ‖ξ‖ ≤ δ → ‖ζ‖ ≤ δ →
      1 ≤ maxGauge m R K γ x → 1 ≤ maxGauge m R K γ y →
      ‖Z ξ x - Z ζ y‖ ^ 2 / c ≤ Q l m (Z ξ x - Z ζ y)) →
    (∀ x ξ, regular x → ‖ξ‖ ≤ δ → 1 ≤ maxGauge m R K γ x →
      ‖Z ξ x‖ ^ 2 / c ≤ Q l m (Z ξ x) ∧
      3 * maxGauge m R K γ x ≤ ‖Z ξ x‖ ∧ ‖Z ξ x‖ ≤ 2 * cH * maxGauge m R K γ x) →
    (∀ x ξ, regular x → ‖ξ‖ ≤ δ → maxGauge m R K γ x ≤ 1 →
      3 * ‖gaugeList m R K γ x‖ ≤ ‖Z ξ x‖ ∧ ‖Z ξ x‖ ≤ c₄) →
    HasSingleCellBounds l m R K γ T ε μ δ (64 * c₀ * cH ^ 2)
      (K * (4 * R + 1) ^ γ) (max (2 * cH) c₄) := by
  dsimp only
  intro hfar hnear hnearSize hfarSize
  let Z := X l m R K γ T ε μ
  let P := maxGauge m R K γ
  let c := 8 * c₀ * cH ^ 2
  let a := 64 * c₀ * cH ^ 2
  let b := K * (4 * R + 1) ^ γ
  have hc : 0 < c := by dsimp [c]; positivity
  have hca : c ≤ a := by
    have haEq : a = 8 * c := by dsimp only [a, c]; ring
    rw [haEq]
    linarith only [hc]
  have hconvert {X Y : GradientBlocks l m}
      (h : ‖X - Y‖ ^ 2 / c ≤ Q l m (X - Y)) :
      ‖X - Y‖ ^ 2 / a ≤ Q l m (X - Y) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) hc hca).trans h
  have hflip {A B : GradientBlocks l m}
      (h : ‖A - B‖ ^ 2 / a ≤ Q l m (A - B)) :
      ‖B - A‖ ^ 2 / a ≤ Q l m (B - A) := by
    have he := QuadraticMap.map_neg (Q l m) (A - B)
    rw [neg_sub] at he
    rwa [norm_sub_rev, he]
  have hsingle : ∀ x y ξ ζ, (∀ i : Fin m, x ≠ center m i) → (∀ i : Fin m, y ≠ center m i) →
      ‖ξ‖ ≤ δ → ‖ζ‖ ≤ δ → ‖Z ξ x - Z ζ y‖ ^ 2 / a ≤ Q l m (Z ξ x - Z ζ y) := by
    intro x y ξ ζ hx hy hξ hζ
    by_cases hfarBoth : P x ≤ T ∧ P y ≤ T
    · exact hconvert (hfar x y ξ ζ hx hy hξ hζ hfarBoth.1 hfarBoth.2)
    by_cases hnearBoth : 1 ≤ P x ∧ 1 ≤ P y
    · exact hconvert (hnear x y ξ ζ hx hy hξ hζ hnearBoth.1 hnearBoth.2)
    have hT₁ : 1 ≤ T := by linarith only [hT]
    have hmixed : (1 ≤ P x ∧ P y ≤ 1 ∧ T ≤ P x) ∨ (1 ≤ P y ∧ P x ≤ 1 ∧ T ≤ P y) := by
      by_cases hpx : P x ≤ T
      · have hpy := le_of_not_ge (fun h => hfarBoth ⟨hpx, h⟩)
        have hpy₁ := hT₁.trans hpy
        exact Or.inr ⟨hpy₁, le_of_not_ge (fun h => hnearBoth ⟨h, hpy₁⟩), hpy⟩
      · have hpxT := le_of_not_ge hpx
        have hpx₁ := hT₁.trans hpxT
        exact Or.inl ⟨hpx₁, le_of_not_ge (fun h => hnearBoth ⟨hpx₁, h⟩), hpxT⟩
    rcases hmixed with ⟨hx₁, hy₁, hxT⟩ | ⟨hy₁, hx₁, hyT⟩
    · obtain ⟨hA, hAnorm, _⟩ := hnearSize x ξ hx hξ hx₁
      exact mixed_comparison (by omega) hc₀ hcH hlarge hxT hA hAnorm (hfarSize y ζ hy hζ hy₁).2
    · obtain ⟨hA, hAnorm, _⟩ := hnearSize y ζ hy hζ hy₁
      exact hflip (mixed_comparison (by omega) hc₀ hcH hlarge hyT hA hAnorm
        (hfarSize x ξ hx hξ hx₁).2)
  have hK₀ : 0 < K := by linarith only [hK]
  have hb : 1 ≤ b := by
    dsimp only [b]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hK])
      (Real.one_le_rpow (by linarith only [hR]) hγ.le)
  refine ⟨hsingle, ?_, ?_, ?_⟩
  · intro x ξ hx hξ
    have hδ : 0 ≤ δ := (norm_nonneg _).trans hξ
    exact alone_of_single_along_ray hl hm hR hK hγ hγ' hT hε hμ hφ
      (fun y hy => hsingle x y ξ 0 hx hy hξ (by rw [norm_zero]; exact hδ))
  · intro x ξ hx hξ hxb
    by_cases h : 1 ≤ P x
    · have hnorm := (hnearSize x ξ hx hξ h).2.1
      have hinv := div_le_one_of_le₀ hb (by positivity : 0 ≤ b)
      linarith only [hinv, hnorm, h]
    · have hnorm := (hfarSize x ξ hx hξ (le_of_not_ge h)).1
      have hg := one_div_le_norm_gaugeList hm hR hK₀ hγ hφ hx hxb
      linarith only [hnorm, hg, norm_nonneg (gaugeList m R K γ x)]
  · intro x ξ hx hξ
    by_cases h : 1 ≤ P x
    · rw [max_eq_right h]
      exact ((hnearSize x ξ hx hξ h).2.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans h))
    · have h' := le_of_not_ge h
      rw [max_eq_left h', mul_one]
      exact (hfarSize x ξ hx hξ h').2.trans (le_max_right _ _)


/-- The uniform small-gauge bound in Step 5, with the explicit constant
used in choosing the threshold for Step 6. -/
theorem far_gradient_size_of_cone_secant {l m : ℕ} (hl : 8 ≤ l)
    {R K γ T ε μ δ a cH D : ℝ} (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 4 ≤ T) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hδ : δ ≤ 1)
    (ha : a ≤ 1) (hD : 1 ≤ D)
    (hB : Real.sqrt ((1 - γ) ^ 2 + 2 * (l : ℝ)) ≤ cH)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hM : ∀ p q : MarkerTarget m,
      ‖(WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix
          (transitionScale T ε) γ (p i)) : MarkerBlocks m) -
        WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix
          (transitionScale T ε) γ (q i))‖ ≤ D * ‖p - q‖)
    {x : Vec3} (hx : ∀ i : Fin m, x ≠ center m i) (hx₁ : maxGauge m R K γ x ≤ 1)
    (hsec : ∀ y : Vec3, (∀ i : Fin m, y ≠ center m i) →
      (∀ i : Fin m, rho R K γ i y ≤ T) →
      ‖FarComparison.coneError l m R K γ T ε μ x - FarComparison.coneError l m R K γ T ε μ y‖ ≤
        a * ‖gaugeList m R K γ x - gaugeList m R K γ y‖)
    (ξ : EuclideanSpace ℝ (Fin m)) (hξ : ‖ξ‖ ≤ δ) :
    3 * ‖gaugeList m R K γ x‖ ≤ ‖X l m R K γ T ε μ ξ x‖ ∧
      ‖X l m R K γ T ε μ ξ x‖ ≤ (cH + 1 + D) * Real.sqrt (1 + 8 / (1 - 2 * γ)) + 2 := by
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hE := norm_coneError_of_far_secant l m hm hR₁ hK hγ hγ' hT hε hφ hsec
  obtain ⟨hlower, hupper⟩ :=
    far_gradient_size hl hm hR₁ hK hγ hγ' hT hε hμ ha hφ hM hx hE ξ
  refine ⟨hlower, hupper.trans ?_⟩
  let P := gaugeList m R K γ x
  let A := Real.sqrt (1 + 8 / (1 - 2 * γ))
  have hA₀ : 0 ≤ 1 + 8 / (1 - 2 * γ) := by
    have h : 0 < 1 - 2 * γ := by linarith only [hγ']
    positivity
  have hP : ‖P‖ ≤ A := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hA₀]
    have hn : 0 ≤ maxGauge m R K γ x := (norm_nonneg _).trans
      (rho_le_maxGauge R K γ x ⟨0, by omega⟩)
    have hsq := pow_le_pow_left₀ hn hx₁ 2
    exact (norm_gaugeList_sq_le hm hR hK hγ hγ' hφ hx).trans
      (add_le_add (by simpa only [one_pow] using hsq) le_rfl)
  have hc : 0 ≤ cH + 1 + D := by linarith only [Real.sqrt_nonneg ((1 - γ) ^ 2 + 2 * (l : ℝ)), hB, hD]
  apply add_le_add
  · have hμD : μ * D ≤ D := mul_le_of_le_one_left (zero_le_one.trans hD) hμ₁
    exact (mul_le_mul_of_nonneg_right (by linarith only [hB, ha, hμD]) (norm_nonneg P)).trans
      (mul_le_mul_of_nonneg_left hP hc)
  · have hs : Real.sqrt 3 ≤ 2 := by
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hξ.trans hδ)).trans hs

end FatSingularSets.NearComparison
