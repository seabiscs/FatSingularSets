module

public import FatSingularSets.CellSize
public import FatSingularSets.ExteriorComparison
public import FatSingularSets.ContactChart

@[expose] public section

/-! The gauge lower bound, size estimates away from the centers, and the
mixed near/far comparison. -/

open Metric Set Filter
open scoped Topology
open FatSingularSets.CellMap FatSingularSets.CellCutoff FatSingularSets.CellQuadratic
open FatSingularSets.ModelMap (Vec3)
open FatSingularSets.FarComparison (gaugeList coneError)

namespace FatSingularSets.NearComparison

/-- All gauges on the bounded base region have a uniform collective
lower bound, even though their individual sizes decrease as m increases. -/
theorem one_div_le_norm_gaugeList {m : ℕ} (hm : 2 ≤ m)
    {R K γ : ℝ} (hR : 1 ≤ R) (hK : 0 < K) (hγ : 0 < γ)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {x : Vec3}
    (hx : ∀ i : Fin m, x ≠ center m i) (hxb : ‖x‖ ≤ 4 * R) :
    1 / (K * (4 * R + 1) ^ γ) ≤ ‖gaugeList m R K γ x‖ := by
  let d := 1 / (K * (4 * R + 1) ^ γ)
  let m₀ : ℝ := m
  have hm₀ : 0 < m₀ := by
    change (0 : ℝ) < (m : ℝ)
    exact_mod_cast (show 0 < m by omega)
  have hsqrt : 0 < Real.sqrt m₀ := Real.sqrt_pos.mpr hm₀
  have hr : 0 < 4 * R + 1 := by linarith only [hR]
  have hd : 0 < d := div_pos zero_lt_one (mul_pos hK (Real.rpow_pos_of_pos hr _))
  have hpoint (i : Fin m) : d / Real.sqrt m₀ ≤ rho R K γ i x := by
    have hphi : ‖phi R i x‖ ≤ 4 * R + 1 := by
      have h := (norm_warpedTranslation_bounds (by linarith only [hR] : 0 < R)
        (fun t _ => chi_mem_Icc t) (center m i) x).2
      change ‖warpedTranslation chi R (center m i) x‖ ≤ _
      linarith only [h, hxb, norm_center_le i]
    have hn : 0 < ‖phi R i x‖ :=
      norm_pos_iff.mpr (phi_ne_zero (by linarith only [hR]) i (hφ i) (hx i))
    rw [rho_eq (by linarith only [hR]) hK i (hφ i) (hx i)]
    have heq : d / Real.sqrt m₀ = 1 / (K * Real.sqrt m₀ * (4 * R + 1) ^ γ) := by
      dsimp only [d]
      field_simp
    rw [heq]
    exact one_div_le_one_div_of_le
      (mul_pos (mul_pos hK hsqrt) (Real.rpow_pos_of_pos hn _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le hphi hγ.le)
        (mul_nonneg hK.le hsqrt.le))
  apply (sq_le_sq₀ hd.le (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    d ^ 2 = ∑ _ : Fin m, (d / Real.sqrt m₀) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        Real.sq_sqrt hm₀.le]
      change _ = m₀ * (d ^ 2 / m₀)
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (div_nonneg hd.le hsqrt.le) (hpoint i) 2

/-- An absolute cone error bounded by the gauges and the established marker
estimate give the two bounds in (sizefar), in the shifted gradient carrier. -/
theorem far_gradient_size {l m : ℕ} (hl : 8 ≤ l)
    {R K γ T ε μ D a : ℝ} (hm : 2 ≤ m)
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 4 ≤ T) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (ha : a ≤ 1) (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hM : ∀ p q : MarkerTarget m,
      ‖(WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix
          (transitionScale T ε) γ (p i)) : MarkerBlocks m) -
        WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix
          (transitionScale T ε) γ (q i))‖ ≤ D * ‖p - q‖)
    {x : Vec3} (hx : ∀ i : Fin m, x ≠ center m i)
    (hE : ‖coneError l m R K γ T ε μ x‖ ≤ a * ‖gaugeList m R K γ x‖)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    let P := gaugeList m R K γ x
    let B := Real.sqrt ((1 - γ) ^ 2 + 2 * (l : ℝ))
    3 * ‖P‖ ≤ ‖X l m R K γ T ε μ ξ x‖ ∧
      ‖X l m R K γ T ε μ ξ x‖ ≤ (B + a + μ * D) * ‖P‖ + Real.sqrt 3 * ‖ξ‖ := by
  dsimp only
  let P := gaugeList m R K γ x
  let B := Real.sqrt ((1 - γ) ^ 2 + 2 * (l : ℝ))
  let G := packedGradient l m R K γ T ε μ x
  let E := coneError l m R K γ T ε μ x
  let η := transitionScale T ε
  have hB : 4 ≤ B := by
    have hl' : 8 ≤ (l : ℝ) := by exact_mod_cast hl
    have h : (16 : ℝ) ≤ (1 - γ) ^ 2 + 2 * (l : ℝ) := by
      nlinarith only [hl', sq_nonneg (1 - γ)]
    dsimp only [B]
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num; exact h)
  have hH : ‖blockH l m (1 - γ) P‖ = B * ‖P‖ := norm_blockH (by omega) m (1 - γ) P
  have heq : G.fst = blockH l m (1 - γ) P + E := by
    dsimp only [G, E, P, coneError]
    abel
  have hst := norm_sub_le G.fst E
  have hH' : blockH l m (1 - γ) P = G.fst - E := by
    rw [heq, add_sub_cancel_right]
  rw [← hH', hH] at hst
  have hsu := norm_add_le (blockH l m (1 - γ) P) E
  rw [← heq, hH] at hsu
  have hM' := hM P 0
  have hM0 : (WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix η γ
      ((0 : MarkerTarget m) i)) : MarkerBlocks m) = 0 := by
    apply PiLp.ext
    intro i
    exact MarkerComparison.markerMatrix_zero η γ
  rw [hM0, sub_zero, sub_zero] at hM'
  have hgM : G.snd =
      μ • (WithLp.toLp 2 (fun i : Fin m => MarkerComparison.markerMatrix η γ (P i)) : MarkerBlocks m) :=
    MarkerDerivative.marker_derivative l m hm (T := T) (ε := ε) (μ := μ) hR hK hγ hγ'
      (by linarith only [hT]) hε hφ hx
  have hMg : ‖G.snd‖ ≤ μ * D * ‖P‖ := by
    rw [hgM, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hM' hμ
  have hI : ‖I m ξ‖ = Real.sqrt 3 * ‖ξ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_I_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  have hX : X l m R K γ T ε μ ξ x = WithLp.toLp 2 (G.fst, G.snd + I m ξ) := by
    apply WithLp.ofLp_injective (p := 2)
    apply Prod.ext
    · change G.fst + 0 = G.fst
      rw [add_zero]
    · rfl
  rw [hX]
  constructor
  · have hnorm : ‖G.fst‖ ≤ ‖(WithLp.toLp 2 (G.fst, G.snd + I m ξ) : GradientBlocks l m)‖ :=
      WithLp.norm_fst_le (ConeBlocks l m) (β := MarkerBlocks m)
        (WithLp.toLp 2 (G.fst, G.snd + I m ξ))
    nlinarith only [hst, hE, hnorm, mul_le_mul_of_nonneg_right hB (norm_nonneg P),
      mul_le_mul_of_nonneg_right ha (norm_nonneg P)]
  · have h := norm_blocks_le_add G.fst (G.snd + I m ξ)
    have h' := norm_add_le G.snd (I m ξ)
    rw [hI] at h'
    nlinarith only [h, h', hsu, hE, hMg]

/-- The remaining mixed-size comparison in Step 6. The first point has the
near size and coercivity estimates and the second has the far size estimate. -/
theorem mixed_comparison {l m : ℕ} (hl : 2 ≤ l)
    {c₀ cH c₄ T g : ℝ} (hc₀ : 1 ≤ c₀) (hcH : 1 ≤ cH)
    (hT : 16 * (l : ℝ) * c₀ * cH ^ 2 * c₄ ≤ T) (hg : T ≤ g)
    {A B : GradientBlocks l m} (hA : ‖A‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤ Q l m A)
    (hAnorm : 3 * g ≤ ‖A‖) (hBnorm : ‖B‖ ≤ c₄) :
    ‖A - B‖ ^ 2 / (64 * c₀ * cH ^ 2) ≤ Q l m (A - B) := by
  let _ : InnerProductSpace ℝ (ConePairing.GradientSpace l) :=
    PiLp.innerProductSpace (fun _ : Fin 3 => ModelMap.Sym3 l)
  let _ : InnerProductSpace ℝ (ConeBlocks l m) :=
    PiLp.innerProductSpace (fun _ : Fin m => ConePairing.GradientSpace l)
  let _ : InnerProductSpace ℝ (MarkerBlocks m) := PiLp.innerProductSpace (fun _ : Fin m => MarkerMatrix)
  let _ : InnerProductSpace ℝ (GradientBlocks l m) := WithLp.instProdInnerProductSpace
  have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have ha : 1 ≤ 8 * c₀ * cH ^ 2 := by
    calc
      _ ≤ (8 : ℝ) * 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hc₀ (by norm_num))
        (one_le_pow₀ hcH) zero_le_one (by positivity)
  have hBn : ‖B‖ ≤ ‖A‖ / (6 * (8 * c₀ * cH ^ 2) * (l : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hBnorm
      (show 0 ≤ 6 * (8 * c₀ * cH ^ 2) * (l : ℝ) by positivity)
    nlinarith only [h, hAnorm, hT, hg]
  have h := quadratic_sub_perturbation (Q l m) ha hl' (CellQuadratic.abs_Q_le hl m) hA hBn
  convert h using 1
  ring


private theorem norm_gaugeList_along_ray {m : ℕ} (hm : 2 ≤ m)
    {R K γ t : ℝ} (hR : 0 < R) (hK : 0 < K) {e : Vec3} (he : ‖e‖ = 1)
    (ht : 2 * R ≤ t) :
    ‖gaugeList m R K γ (t • e)‖ = K⁻¹ * t ^ (-γ) := by
  have ht₀ : 0 < t := (by positivity : 0 < 2 * R).trans_le ht
  have htNorm : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀, he, mul_one]
  have hP (i : Fin m) : ‖gauge R K γ i (t • e)‖ =
      (K * Real.sqrt m)⁻¹ * t ^ (-γ) := by
    have hφ : phi R i (t • e) = t • e :=
      warpedTranslation_of_le_norm hR (fun _ hz => chi_eq_zero hz) _
        (htNorm.symm ▸ ht)
    have hne : t • e ≠ 0 := norm_pos_iff.mp (htNorm.symm ▸ ht₀)
    rw [CellMap.gauge, hφ, norm_radialGauge (by dsimp only [scale]; positivity) γ hne, htNorm, scale]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i : Fin m, ‖gauge R K γ i (t • e)‖ ^ 2) = _
  simp only [hP, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_inv, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  field_simp


/-- The absolute cone error in (sizefar) follows from the far secant estimate
by taking the second point to infinity along an exterior ray. -/
theorem norm_coneError_of_far_secant (l m : ℕ) (hm : 2 ≤ m)
    {R K γ T ε μ a : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 4 ≤ T) (hε : 0 ≤ ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {x : Vec3}
    (hsec : ∀ y : Vec3, (∀ i : Fin m, y ≠ center m i) →
      (∀ i : Fin m, rho R K γ i y ≤ T) →
      ‖coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y‖ ≤
        a * ‖gaugeList m R K γ x - gaugeList m R K γ y‖) :
    ‖coneError l m R K γ T ε μ x‖ ≤ a * ‖gaugeList m R K γ x‖ := by
  let e : Vec3 := PiLp.single 2 (0 : Fin 3) 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hP : Tendsto (fun t : ℝ => gaugeList m R K γ (t • e)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (tendsto_rpow_neg_atTop hγ).const_mul K⁻¹
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2 * R)] with t ht
    exact (norm_gaugeList_along_ray hm hR₀ hK₀ he ht).symm
  have hP' : Tendsto (fun t : ℝ => gaugeList m R K γ x - gaugeList m R K γ (t • e)) atTop
      (𝓝 (gaugeList m R K γ x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hP
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((hP'.norm).const_mul a)
  filter_upwards [eventually_ge_atTop (2 * R)] with t ht
  have ht₀ : 0 < t := (by positivity : 0 < 2 * R).trans_le ht
  have htNorm : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀, he, mul_one]
  have hx (i : Fin m) : t • e ≠ center m i := by
    intro h
    rw [← htNorm, h] at ht
    linarith only [ht, hR, norm_center_le i]
  have hρ (i : Fin m) : rho R K γ i (t • e) ≤ T := by
    have hφy : phi R i (t • e) = t • e :=
      warpedTranslation_of_le_norm hR₀ (fun _ hz => chi_eq_zero hz) _
        (htNorm.symm ▸ ht)
    rw [rho_eq (by linarith only [hR]) hK₀ i (hφ i) (hx i), hφy, htNorm]
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hsq : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
    have hpow : 1 ≤ t ^ γ := Real.one_le_rpow (by linarith only [ht, hR]) hγ.le
    have hk : 1 ≤ K := by linarith only [hK]
    have hden := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hsq) hpow
    exact (div_le_one_of_le₀ hden (by positivity)).trans (by linarith only [hT])
  have hg := hsec (t • e) hx hρ
  have hnorm : 2 * R ≤ ‖t • e‖ := htNorm.symm ▸ ht
  rw [ExteriorComparison.coneError_eq_zero_of_exterior l m hm (μ := μ) hR hK hγ.le hγ'
    (show 1 / 2 ≤ T by linarith only [hT]) hε hnorm, sub_zero] at hg
  exact hg

/-- On an exterior ray the shifted gradient with zero marker shift tends to
zero. This gives the unpaired (alone) estimate by passing to infinity. -/
theorem tendsto_X_zero_along_ray {l m : ℕ} (hl : 8 ≤ l) (hm : 2 ≤ m)
    {R K γ T ε μ : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 4 ≤ T) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {e : Vec3} (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => X l m R K γ T ε μ 0 (t • e)) atTop (𝓝 0) := by
  obtain ⟨D, _, hM⟩ := MarkerLipschitz.markerBlocks_lipschitz γ
  have hT₀ : 0 < T := by linarith only [hT]
  have hS : 4 ≤ transitionScale T ε := hT.trans (le_transitionScale hT₀.le hε)
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  let B := Real.sqrt ((1 - γ) ^ 2 + 2 * (l : ℝ))
  have hb : ∀ᶠ t : ℝ in atTop,
      ‖X l m R K γ T ε μ 0 (t • e)‖ ≤ ((B + μ * D) * K⁻¹) * t ^ (-γ) := by
    filter_upwards [eventually_ge_atTop (2 * R)] with t ht
    have ht₀ : 0 < t := (by positivity : 0 < 2 * R).trans_le ht
    have htNorm : ‖t • e‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀, he, mul_one]
    have hx (i : Fin m) : t • e ≠ center m i := by
      intro h
      rw [← htNorm, h] at ht
      linarith only [ht, hR, norm_center_le i]
    have hE := ExteriorComparison.coneError_eq_zero_of_exterior l m hm
      (μ := μ) hR hK hγ.le hγ' (show 1 / 2 ≤ T by linarith only [hT]) hε (htNorm.symm ▸ ht)
    have hb := (far_gradient_size hl hm hR hK hγ hγ' hT hε hμ
      (show (0 : ℝ) ≤ 1 by norm_num) hφ (hM _ hS) hx
      (by rw [hE, norm_zero, zero_mul]) 0).2
    simpa only [B, add_zero, norm_zero, mul_zero,
      norm_gaugeList_along_ray hm hR₀ hK₀ he ht, mul_assoc] using hb
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_rpow_neg_atTop hγ).const_mul ((B + μ * D) * K⁻¹)
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) hb (by simpa only [mul_zero] using h)

/-- The single-cell secant bound implies the unpaired coercivity bound when
the other endpoint is allowed to run along an exterior ray. -/
theorem alone_of_single_along_ray {l m : ℕ} (hl : 8 ≤ l) (hm : 2 ≤ m)
    {R K γ T ε μ a : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 4 ≤ T) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    {x : Vec3} {ξ : EuclideanSpace ℝ (Fin m)}
    (hsec : ∀ y : Vec3, (∀ i : Fin m, y ≠ center m i) →
      let Z := X l m R K γ T ε μ ξ x - X l m R K γ T ε μ 0 y
      ‖Z‖ ^ 2 / a ≤ Q l m Z) :
    ‖X l m R K γ T ε μ ξ x‖ ^ 2 / a ≤ Q l m (X l m R K γ T ε μ ξ x) := by
  let e : Vec3 := PiLp.single 2 (0 : Fin 3) 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let Z := fun t : ℝ => X l m R K γ T ε μ ξ x - X l m R K γ T ε μ 0 (t • e)
  have hz : Tendsto Z atTop (𝓝 (X l m R K γ T ε μ ξ x)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_X_zero_along_ray hl hm hR hK hγ hγ' hT hε hμ hφ he)
  let _ : InnerProductSpace ℝ (ConePairing.GradientSpace l) :=
    PiLp.innerProductSpace (fun _ : Fin 3 => ModelMap.Sym3 l)
  let _ : InnerProductSpace ℝ (ConeBlocks l m) :=
    PiLp.innerProductSpace (fun _ : Fin m => ConePairing.GradientSpace l)
  let _ : InnerProductSpace ℝ (MarkerBlocks m) := PiLp.innerProductSpace (fun _ : Fin m => MarkerMatrix)
  let _ : InnerProductSpace ℝ (GradientBlocks l m) := WithLp.instProdInnerProductSpace
  have hQ : Continuous (Q l m) :=
    continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_quadraticForm (Q l m) x).continuousAt
  apply le_of_tendsto_of_tendsto ((hz.norm.pow 2).div_const a) (hQ.continuousAt.tendsto.comp hz)
  filter_upwards [eventually_ge_atTop (2 * R)] with t ht
  have ht₀ : 0 ≤ t := (by linarith only [hR] : 0 ≤ 2 * R).trans ht
  have htNorm : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀, he, mul_one]
  refine hsec (t • e) (fun i hh => ?_)
  rw [← htNorm, hh] at ht
  linarith only [ht, hR, norm_center_le i]

end FatSingularSets.NearComparison
