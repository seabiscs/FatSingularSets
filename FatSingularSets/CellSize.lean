module

public import FatSingularSets.NearComparison
public import FatSingularSets.FarComparison

@[expose] public section

/-!
# Size of the shifted cell gradients

The near-centre size and coercivity estimates in Step 5 of Proposition 4.6.
-/

open Filter Metric Set
open scoped NNReal Topology

namespace FatSingularSets.NearComparison

open CellMap CellCutoff CellQuadratic
open ModelMap (Vec3 H H_zero)
open MarkerComparison (markerMatrix)
open RotationError (rotationError)

private theorem norm_scalarBlocks {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (p : Vec3) :
    ‖scalarBlocks a p‖ = ‖a‖ * ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ‖a i • p‖ ^ 2 = ‖a i‖ ^ 2 * ‖p‖ ^ 2
  rw [norm_smul, mul_pow]

/-- The estimate (alonenear) in terms of the gauge at the active centre.
Its constants are chosen before the number of copies. -/
theorem near_center_size {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c₀ cH c₃ : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₃ ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ δ : ℝ}, 1 ≤ R → 8 ≤ K → 4 ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ μ → 0 ≤ δ →
        c₃ * ε + Real.sqrt 3 * μ + Real.sqrt 3 * δ ≤ 1 / (6 * c₀ * cH * (l : ℝ)) →
        (∀ i : Fin m, Function.Injective (phi R i)) →
        ∀ {x : Vec3}, (∀ j : Fin m, x ≠ center m j) →
          ∀ i : Fin m, 1 ≤ rho R K γ i x → ∀ ξ : EuclideanSpace ℝ (Fin m), ‖ξ‖ ≤ δ →
          let Z := X l m R K γ T ε μ ξ x
          ‖Z‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤ Q l m Z ∧
          3 * rho R K γ i x ≤ ‖Z‖ ∧ ‖Z‖ ≤ 2 * cH * rho R K γ i x := by
  obtain ⟨c₀, cH, hc₀, hcH, hcone⟩ := exists_blockH_bounds hl he hγ hγ' hchoice
  obtain ⟨c₃, hc₃, herr⟩ := RotationError.rotationError_bounds l γ
  refine ⟨c₀, cH, c₃, hc₀, hcH, hc₃, ?_⟩
  intro m hm R K T ε μ δ hR hK hT hε hε₁ hμ hδ hs hφ x hx i hri ξ hξ
  dsimp only
  let p := gauge R K γ i x
  let r := ‖p‖
  let S := transitionScale T ε
  let a := directionClock i T ε r
  let P := scalarBlocks a p
  let Z₀ : GradientBlocks l m := WithLp.toLp 2 (blockH l m (1 - γ) P, 0)
  let Z₁ : GradientBlocks l m := WithLp.toLp 2
    (rotationError l i γ T ε p, μ • scalarBlocks (branchBasis i) (markerMatrix S γ p) + I m ξ)
  have hr : 1 ≤ r := hri
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hT₀ : 0 < T := by linarith only [hT]
  have hS : 1 ≤ S := (by linarith only [hT] : 1 ≤ T).trans (le_transitionScale hT₀.le hε)
  have hX : X l m R K γ T ε μ ξ x = Z₀ + Z₁ := by
    have hc : (packedGradient l m R K γ T ε μ x).fst = blockH l m (1 - γ) P +
        rotationError l i γ T ε p :=
      RotationDerivative.cone_derivative_near_center l m hm (μ := μ) hR hK hγ hγ'
        (by linarith only [hT]) hε hφ hx i hri
    have hM : (packedGradient l m R K γ T ε μ x).snd =
        μ • scalarBlocks (branchBasis i) (markerMatrix S γ p) :=
      MarkerDerivative.marker_derivative_near_center l m hm (T := T) (ε := ε) (μ := μ)
        hR hK hγ hγ' hT₀ hε hφ hx i (by linarith only [hri])
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (packedGradient l m R K γ T ε μ x).fst + 0 = _
      rw [add_zero, hc]
      rfl
    · change (packedGradient l m R K γ T ε μ x).snd + I m ξ = _
      rw [hM]
      change _ = 0 + _
      rw [zero_add]
      rfl
  have hP : ‖P‖ = r := by
    rw [show P = scalarBlocks a p from rfl, norm_scalarBlocks, directionClock_norm, one_mul]
  have hH₀ : blockH l m (1 - γ) 0 = 0 := by
    apply PiLp.ext
    intro j
    simp only [blockH_apply, PiLp.zero_apply, H_zero]
  have hZ₀ : ‖Z₀‖ = ‖blockH l m (1 - γ) P‖ := WithLp.norm_toLp_fst 2 _ _ _
  have hmain := hcone m P 0
  rw [hH₀, sub_zero, sub_zero, hP] at hmain
  have hQmain : r ^ 2 / c₀ ≤ Q l m Z₀ := by
    rw [Q_apply]
    change r ^ 2 / c₀ ≤ Q₁ l m (blockH l m (1 - γ) P) + Q₂ m 0
    rw [QuadraticMap.map_zero, add_zero]
    exact hmain.1
  have hZ₀Upper : ‖Z₀‖ ≤ cH * r := by rw [hZ₀]; exact hmain.2
  have hZ₀Lower : 4 * r ≤ ‖Z₀‖ := by
    rw [hZ₀, norm_blockH (l := l) (by omega), hP]
    apply mul_le_mul_of_nonneg_right _ hr₀
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have hl' : 8 ≤ (l : ℝ) := by exact_mod_cast hl
    linarith only [hl', sq_nonneg (1 - γ)]
  have hI : ‖I m ξ‖ = Real.sqrt 3 * ‖ξ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_I_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  have hB := (MarkerComparison.markerMatrix_bounds hS hγ.le hγ'.le
    (p := p) hr).2
  have hη := (eta_mem_Icc (S := S) hr₀).2
  have hM : ‖μ • scalarBlocks (branchBasis i) (markerMatrix S γ p) + I m ξ‖ ≤
      μ * (Real.sqrt 3 * r) + Real.sqrt 3 * δ := by
    have h := norm_add_le (μ • scalarBlocks (branchBasis i) (markerMatrix S γ p)) (I m ξ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, hI,
      MarkerComparison.scalarBlocks_branchBasis_eq_single, PiLp.norm_single] at h
    rw [MarkerComparison.scalarBlocks_branchBasis_eq_single]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
      (hB.trans (mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg _))) hμ)
      (mul_le_mul_of_nonneg_left hξ (Real.sqrt_nonneg _)))
  have hb : ‖Z₁‖ ≤ r / (6 * c₀ * cH * (l : ℝ)) := by
    calc
      _ ≤ ‖rotationError l i γ T ε p‖ +
          ‖μ • scalarBlocks (branchBasis i) (markerMatrix S γ p) + I m ξ‖ := norm_blocks_le_add _ _
      _ ≤ c₃ * ε * r + (μ * (Real.sqrt 3 * r) + Real.sqrt 3 * δ) :=
        add_le_add (herr i hT₀ hε hε₁ p p).1 hM
      _ ≤ (c₃ * ε + Real.sqrt 3 * μ + Real.sqrt 3 * δ) * r := by
        have hδr := mul_le_mul_of_nonneg_left hr (mul_nonneg (Real.sqrt_nonneg 3) hδ)
        calc
          _ ≤ c₃ * ε * r + (μ * (Real.sqrt 3 * r) + (Real.sqrt 3 * δ) * r) := by
            have h := hδr
            rw [mul_one] at h
            linarith only [h]
          _ = _ := by ring
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_comm r]
        exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hs) hr₀
  let : InnerProductSpace ℝ (ConePairing.GradientSpace l) :=
    PiLp.innerProductSpace (fun _ : Fin 3 => ModelMap.Sym3 l)
  let : InnerProductSpace ℝ (ConeBlocks l m) :=
    PiLp.innerProductSpace (fun _ : Fin m => ConePairing.GradientSpace l)
  let : InnerProductSpace ℝ (MarkerBlocks m) := PiLp.innerProductSpace (fun _ : Fin m => MarkerMatrix)
  let : InnerProductSpace ℝ (GradientBlocks l m) := WithLp.instProdInnerProductSpace
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  obtain ⟨hQ, hratio, hUpper⟩ := quadratic_add_perturbation (Q l m) hc₀ hcH
    (zero_lt_one.trans_le hl') hr₀ (CellQuadratic.abs_Q_le (by omega) m) hQmain hZ₀Upper hb
  have hden : 1 ≤ 6 * c₀ * cH * (l : ℝ) := by
    have h₁ := one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 6) hc₀
    have h₂ := one_le_mul_of_one_le_of_one_le h₁ hcH
    exact one_le_mul_of_one_le_of_one_le h₂ hl'
  have hb' : ‖Z₁‖ ≤ r := hb.trans (div_le_self hr₀ hden)
  have hn := norm_add_le (Z₀ + Z₁) (-Z₁)
  rw [add_neg_cancel_right, norm_neg] at hn
  change ‖X l m R K γ T ε μ ξ x‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤ Q l m (X l m R K γ T ε μ ξ x) ∧
    3 * r ≤ ‖X l m R K γ T ε μ ξ x‖ ∧ ‖X l m R K γ T ε μ ξ x‖ ≤ 2 * cH * r
  rw [hX]
  exact ⟨hratio.trans hQ, by linarith only [hZ₀Lower, hn, hb'], hUpper⟩

/-- The maximum of the gauge radii (gauge2). -/
noncomputable def maxGauge (m : ℕ) (R K γ : ℝ) (x : Vec3) : ℝ :=
  (↑(Finset.univ.sup fun i : Fin m => ‖gauge R K γ i x‖₊) : ℝ)

theorem rho_le_maxGauge {m : ℕ} (R K γ : ℝ) (x : Vec3) (i : Fin m) :
    rho R K γ i x ≤ maxGauge m R K γ x := by
  exact_mod_cast (Finset.le_sup (f := fun j : Fin m => ‖gauge R K γ j x‖₊) (Finset.mem_univ i))

private theorem rho_sq {m : ℕ} {R K γ : ℝ} (hR : 1 / 2 ≤ R) (hK : 0 < K) (i : Fin m)
    (hφ : Function.Injective (phi R i)) {x : Vec3} (hx : x ≠ center m i) :
    rho R K γ i x ^ 2 = K⁻¹ ^ 2 * ((1 / (m : ℝ)) * (1 / ‖phi R i x‖ ^ (2 * γ))) := by
  have hn := norm_nonneg (phi R i x)
  rw [rho_eq hR hK i hφ hx, div_pow, one_pow, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg m), ← Real.rpow_mul_natCast hn]
  norm_num [one_div, mul_inv, inv_pow, mul_comm, mul_left_comm, mul_assoc]

/-- Uniform bound on the Euclidean gauge tuple from the maximum gauge radius
and the inverse-distance sum. -/
theorem norm_gaugeList_sq_le {m : ℕ} (hm : 2 ≤ m) {R K γ : ℝ}
    (hR : 8 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    {x : Vec3} (hx : ∀ i : Fin m, x ≠ center m i) :
    ‖FarComparison.gaugeList m R K γ x‖ ^ 2 ≤ maxGauge m R K γ x ^ 2 + 8 / (1 - 2 * γ) := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hR₁ : 1 / 2 ≤ R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hK₁ : K⁻¹ ^ 2 ≤ 1 := by
    have hh : K⁻¹ ≤ 1 := (inv_le_one₀ hK₀).mpr (by linarith only [hK])
    simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hK₀.le) hh 2
  have hγ₂ : 0 < 1 - 2 * γ := by linarith only [hγ']
  have hsum : ‖FarComparison.gaugeList m R K γ x‖ ^ 2 =
      ∑ i : Fin m, rho R K γ i x ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  by_cases hxR : ‖x‖ ≤ R
  · have hm₀ : 0 < m := by omega
    let i₀ : Fin m := ⟨0, hm₀⟩
    obtain ⟨i, hi, hnear⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
      (fun j => dist x (center m j)) ⟨i₀, Finset.mem_univ _⟩
    have hw (j : Fin m) : phi R j x = x - center m j :=
      warpedTranslation_of_norm_le hR₀ (fun _ ht => chi_eq_one ht.2) _ hxR
    have hsum' := (gauge_separation i hγ hγ' (Or.inr fun j => hnear j (Finset.mem_univ j))).2
    have hcompare : (∑ j ∈ Finset.univ.erase i, rho R K γ j x ^ 2) ≤ 8 / (1 - 2 * γ) := by
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase i, (1 / (m : ℝ)) * (1 / dist x (center m j) ^ (2 * γ)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [rho_sq hR₁ hK₀ j (hφ j) (hx j), hw, ← dist_eq_norm]
          exact mul_le_of_le_one_left (by positivity) hK₁
        _ ≤ _ := by rw [← Finset.mul_sum]; exact hsum' 
    rw [hsum, ← Finset.sum_erase_add _ _ hi]
    have hr : rho R K γ i x ^ 2 ≤ maxGauge m R K γ x ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (gauge R K γ i x)) (rho_le_maxGauge R K γ x i) 2
    linarith only [hr, hcompare]
  · have hφn (i : Fin m) : 1 ≤ ‖phi R i x‖ := by
      have hh := (norm_warpedTranslation_bounds hR₀ (fun t _ => chi_mem_Icc t) (center m i) x).1
      change ‖x‖ - ‖center m i‖ ≤ ‖phi R i x‖ at hh
      linarith only [hh, hR, lt_of_not_ge hxR, norm_center_le i]
    have hi (i : Fin m) : rho R K γ i x ^ 2 ≤ 1 / (m : ℝ) := by
      rw [rho_sq hR₁ hK₀ i (hφ i) (hx i)]
      apply (mul_le_of_le_one_left (by positivity) hK₁).trans
      apply mul_le_of_le_one_right (by positivity)
      rw [one_div, inv_le_one₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hφn i)) _)]
      exact Real.one_le_rpow (hφn i) (by linarith only [hγ])
    rw [hsum]
    calc
      _ ≤ ∑ _ : Fin m, 1 / (m : ℝ) := Finset.sum_le_sum fun i _ => hi i
      _ = 1 := by simp [Nat.ne_of_gt (show 0 < m by omega), div_eq_mul_inv]
      _ ≤ _ := by
        have h : 1 ≤ 8 / (1 - 2 * γ) := (le_div_iff₀ hγ₂).mpr (by linarith only [hγ])
        linarith only [h, sq_nonneg (maxGauge m R K γ x)]

end FatSingularSets.NearComparison
