module

public import FatSingularSets.BackgroundBounds
public import FatSingularSets.InverseGaugeDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

@[expose] public section

/-!
# The frozen-background error in gauge coordinates

The actual derivative of (defW), expressed in terms of its active gauge.
-/

open Set Filter Metric
open scoped InnerProductSpace BigOperators NNReal Topology

namespace FatSingularSets.GaugeFreezeError

open CellCutoff (center zeta)
open CellMap (phi scale rho background)
open CellQuadratic (ConeBlocks ConeTarget)
open ModelMap (Vec3 Sym3)
open BackgroundBounds (activeRadius backgroundGradient)
open FarConeRepresentation (freezingMap freezingGradient freezingGradient_eq_zero_of_rho_le_half)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (ConePairing.GradientSpace l) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => Sym3 l)

noncomputable local instance (l m : ℕ) : NormedSpace ℝ (ConeBlocks l m) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ConePairing.GradientSpace l)

noncomputable local instance (l m : ℕ) : NormedSpace ℝ (ConeTarget l m) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => Sym3 l)

noncomputable local instance (l m : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] ConeBlocks l m) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable def tensorColumns {l m : ℕ} (u : Vec3) (a : ConeTarget l m) : ConeBlocks l m :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun b : Fin 3 => u b • a j

private theorem norm_tensorColumns {l m : ℕ} (u : Vec3) (a : ConeTarget l m) :
    ‖tensorColumns u a‖ = ‖u‖ * ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2 _ (tensorColumns u a), mul_pow, PiLp.norm_sq_eq_of_L2 _ a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.norm_sq_eq_of_L2 _ (tensorColumns u a j), EuclideanSpace.real_norm_sq_eq u, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change ‖u b • a j‖ ^ 2 = u b ^ 2 * ‖a j‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem tensorColumns_bilinear (l m : ℕ) :
    IsBoundedBilinearMap ℝ (fun p : Vec3 × ConeTarget l m => tensorColumns p.1 p.2) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨1, zero_lt_one, fun u a => ?_⟩⟩
  · intro u v a
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro b
    exact add_smul (u b) (v b) (a j)
  · intro c u a
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro b
    exact mul_smul c (u b) (a j)
  · intro u a b
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro k
    exact smul_add (u k) (a j) (b j)
  · intro c u a
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro b
    exact smul_comm (u b) c (a j)
  · rw [norm_tensorColumns, one_mul]

private theorem deriv_zeta_eq_zero_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) : deriv zeta r = 0 := by
  have h := CellCutoff.contDiff_zeta.differentiable (by simp) r
  have he : EqOn zeta (fun _ => (0 : ℝ)) (Iic (1 / 2)) := fun _ hz => CellCutoff.zeta_eq_zero hz
  rw [← h.derivWithin (uniqueDiffOn_Iic (1 / 2) r hr), derivWithin_congr he (he hr)]
  change derivWithin (Function.const ℝ (0 : ℝ)) _ _ = 0
  rw [derivWithin_const]
  rfl

noncomputable def displacement (m : ℕ) (K γ : ℝ) (p : Vec3) : Vec3 :=
  radialGauge (scale K m ^ γ⁻¹) γ⁻¹ p

noncomputable def centerInverse {m : ℕ} (i : Fin m) (K γ : ℝ) (p : Vec3) : Vec3 :=
  center m i + displacement m K γ p

/-- The derivative of the freezing correction, written as a function of its
own gauge. The two terms differentiate the background and the cutoff. -/
noncomputable def freezingInGauge (l : ℕ) {m : ℕ} (i : Fin m) (R K γ : ℝ) (p : Vec3) : ConeBlocks l m :=
  let x := centerInverse i K γ p
  let d := ‖displacement m K γ p‖
  let r := ‖p‖
  (-(zeta r • backgroundGradient l R K γ i x)) + (γ * r * deriv zeta r) •
    tensorColumns (r⁻¹ • p) (d⁻¹ • (background l R K γ i x - background l R K γ i (center m i)))

private theorem freezingInGauge_eq_zero_of_norm_le_half {l m : ℕ} (i : Fin m) {R K γ : ℝ}
    {p : Vec3} (hp : ‖p‖ ≤ 1 / 2) : freezingInGauge l i R K γ p = 0 := by
  simp only [freezingInGauge, CellCutoff.zeta_eq_zero hp, deriv_zeta_eq_zero_of_le_half hp,
    zero_smul, neg_zero, mul_zero, add_zero]

private theorem centerInverse_mem_closedBall {m : ℕ} (i : Fin m) {K γ : ℝ}
    (hK : 0 < K) (hγ : 0 < γ) {p : Vec3} (hr : 1 / 2 ≤ ‖p‖) :
    centerInverse i K γ p ∈ closedBall (center m i) (activeRadius m K γ) := by
  have hp : p ≠ 0 := norm_pos_iff.mp (by linarith only [hr])
  have hm₀ : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  rw [mem_closedBall, dist_eq_norm, centerInverse, add_sub_cancel_left, displacement,
    norm_radialGauge (by positivity) γ⁻¹ hp]
  have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 / 2 by norm_num) hr
    (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [activeRadius, show -1 / γ = -(γ⁻¹) by ring, scale, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity : 0 ≤ (1 / 2 : ℝ)), ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity : 0 ≤ (1 / 2 : ℝ) * K * Real.sqrt m)]
  congr 2
  ring

private theorem direction_radialGauge_eq {c γ : ℝ} (hc : 0 < c) {y : Vec3} (hy : y ≠ 0) :
    ‖radialGauge c γ y‖⁻¹ • radialGauge c γ y = ‖y‖⁻¹ • y := by
  have hn := norm_pos_iff.mpr hy
  have hc' : c * ‖y‖ ^ (-γ) ≠ 0 := by positivity
  rw [norm_radialGauge hc γ hy, radialGauge, smul_smul,
    show -1 - γ = -γ + (-1) by ring, Real.rpow_add hn, Real.rpow_neg_one,
    ← mul_assoc c, inv_mul_cancel_left₀ hc']

private theorem hasFDerivAt_rho_active {m : ℕ} {R K γ : ℝ} (hc : 0 < scale K m)
    (i : Fin m) {x : Vec3} (hx : x ≠ center m i) (hRx : ‖x‖ < R) :
    let y := x - center m i
    HasFDerivAt (rho R K γ i)
      ((scale K m * (-γ * ‖y‖ ^ (-γ - 2))) • innerSL ℝ y) x := by
  let y := x - center m i
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have hR : 0 < R := (norm_nonneg x).trans_lt hRx
  have hshift : HasFDerivAt (fun z => z - center m i) (ContinuousLinearMap.id ℝ Vec3) x := by
    simpa only [sub_zero, Pi.sub_def, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (center m i) x)
  have hp := ((ModelMap.norm_rpow_hasFDerivAt (-γ) hy).const_mul (scale K m)).comp x hshift
  have hρ : rho R K γ i =ᶠ[𝓝 x] fun z => scale K m * ‖z - center m i‖ ^ (-γ) := by
    have hb : ∀ᶠ z : Vec3 in 𝓝 x, z ∈ ball (0 : Vec3) R :=
      isOpen_ball.eventually_mem (x := x) (by rwa [mem_ball, dist_zero_right])
    have he : ∀ᶠ z : Vec3 in 𝓝 x, z ∈ ({center m i} : Set Vec3)ᶜ :=
      isClosed_singleton.isOpen_compl.eventually_mem (by simpa using hx)
    filter_upwards [hb, he] with z hz hz'
    have hzn : ‖z‖ ≤ R := (by simpa only [mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
    rw [rho, CellMap.gauge, phi, warpedTranslation_of_norm_le hR (fun _ ht => CellCutoff.chi_eq_one ht.2) _ hzn,
      norm_radialGauge hc γ (sub_ne_zero.mpr hz')]
  have hp' : HasFDerivAt (fun z => scale K m * ‖z - center m i‖ ^ (-γ))
      ((scale K m * (-γ * ‖y‖ ^ (-γ - 2))) • innerSL ℝ y) x := by
    simpa only [ContinuousLinearMap.comp_id, smul_smul, Function.comp_def] using hp
  exact hp'.congr_of_eventuallyEq hρ

/-- The derivative of the actual freezing term is a function of its own
gauge, throughout the punctured cell domain. -/
theorem freezingGradient_eq_inGauge {l m : ℕ} (hl : 1 ≤ l) (hm : 2 ≤ m)
    (i : Fin m) {R K γ : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hφ : ∀ j : Fin m, Function.Injective (phi R j)) {x : Vec3} (hx : ∀ j : Fin m, x ≠ center m j) :
    freezingGradient l R K γ i x = freezingInGauge l i R K γ (CellMap.gauge R K γ i x) := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hm₀ : 0 < m := by omega
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hxφ (j : Fin m) := CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR]) j (hφ j) (hx j)
  by_cases hr : rho R K γ i x ≤ 1 / 2
  · rw [freezingGradient_eq_zero_of_rho_le_half hR₀ hK₀ i hxφ hr, freezingInGauge_eq_zero_of_norm_le_half i hr]
  · let r := rho R K γ i x
    let y := x - center m i
    let d := ‖y‖
    let p := CellMap.gauge R K γ i x
    have hy : y ≠ 0 := sub_ne_zero.mpr (hx i)
    have hd : 0 < d := norm_pos_iff.mpr hy
    have hball : x ∈ closedBall (center m i) (activeRadius m K γ) := by
      have h : x ∈ {z | z ≠ center m i ∧ (1 / 2 : ℝ) ≤ rho R K γ i z} := ⟨hx i, (lt_of_not_ge hr).le⟩
      rw [CellMap.rho_superlevel_eq hm hR hK hγ hγ' le_rfl i (hφ i)] at h
      exact h.1
    have hrad := gauge_radius_le hm hK hγ hγ' (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl)
    have hxR : ‖x‖ < R := (by
      simpa only [mem_ball, dist_zero_right] using center_closedBall_subset_unit i hrad hball : ‖x‖ < 1).trans_le hR
    have hφx : phi R i x = y := warpedTranslation_of_norm_le hR₀ (fun _ ht => CellCutoff.chi_eq_one ht.2) _ hxR.le
    have hp : p = radialGauge (scale K m) γ y := by rw [show p = CellMap.gauge R K γ i x from rfl, CellMap.gauge, hφx]
    have hnormp : ‖p‖ = r := rfl
    have hnorm : r = scale K m * d ^ (-γ) := by rw [← hnormp, hp, norm_radialGauge hc γ hy]
    have hdis : displacement m K γ p = y := by rw [displacement, hp, radialGauge_inverse_left hc hγ hy]
    have hinv : centerInverse i K γ p = x := by rw [centerInverse, hdis]; dsimp only [y]; abel
    have hu : r⁻¹ • p = d⁻¹ • y := by rw [← hnormp, hp, direction_radialGauge_eq hc hy]
    let Dρ : Vec3 →L[ℝ] ℝ := ((scale K m * (-γ * d ^ (-γ - 2))) • innerSL ℝ y)
    have hDρ : HasFDerivAt (rho R K γ i) Dρ x := hasFDerivAt_rho_active hc i (hx i) hxR
    have hDρb (b : Fin 3) : Dρ (EuclideanSpace.single b 1) = -(γ * r / d) * (d⁻¹ • y) b := by
      simp only [Dρ, smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
        one_mul, conj_trivial, PiLp.smul_apply]
      rw [show d ^ (-γ - 2) = d ^ (-γ) / d ^ (2 : ℕ) by rw [Real.rpow_sub hd, Real.rpow_two], hnorm]
      field_simp [hd.ne']
    have hb := (BackgroundBounds.differentiableAt_background_and_gradient hl hm hR hK hγ hγ' i hball).1
    have hz := ((CellCutoff.contDiff_zeta.differentiable (by simp) r).hasDerivAt.comp_hasFDerivAt x hDρ)
    have hW := (hz.smul (hb.hasFDerivAt.sub (hasFDerivAt_const (background l R K γ i (center m i)) x))).neg
    have hW' := hW.congr_of_eventuallyEq
      (show freezingMap l R K γ i =ᶠ[𝓝 x] _ by exact .of_forall fun _ => rfl)
    change freezingGradient l R K γ i x = freezingInGauge l i R K γ p
    rw [freezingInGauge, hinv, hdis, hnormp, hu]
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro b
    simp only [freezingGradient, hW'.fderiv, neg_apply, add_apply, smul_apply, Function.comp_apply,
      sub_zero, ContinuousLinearMap.smulRight_apply, smul_eq_mul, PiLp.neg_apply, PiLp.smul_apply,
      PiLp.add_apply, Pi.sub_apply, PiLp.sub_apply, tensorColumns, backgroundGradient,
      hDρb, smul_smul]
    rw [neg_add, ← neg_smul]
    congr 1
    rw [← neg_smul]
    congr 1
    change -(deriv zeta r * (-(γ * r / d) * (d⁻¹ * y b))) =
      γ * r * deriv zeta r * (d⁻¹ * y b * d⁻¹)
    field_simp [hd.ne']

private theorem scalar_vector_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec3 → ℝ} {a : Vec3 → E} {p : Vec3} (hf : DifferentiableAt ℝ f p)
    (ha : DifferentiableAt ℝ a p) :
    DifferentiableAt ℝ (fun q => f q • a q) p ∧
      ‖fderiv ℝ (fun q => f q • a q) p‖ ≤ |f p| * ‖fderiv ℝ a p‖ + ‖fderiv ℝ f p‖ * ‖a p‖ := by
  have h := (hf.hasFDerivAt.smul ha.hasFDerivAt).congr_of_eventuallyEq
    (show (fun q => f q • a q) =ᶠ[𝓝 p] _ by exact .of_forall fun _ => rfl)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.opNorm_smul_le _ _
  · rw [ContinuousLinearMap.norm_smulRight_apply]

private theorem tensorColumns_derivative_bound {l m : ℕ} {u : Vec3 → Vec3} {a : Vec3 → ConeTarget l m}
    {p : Vec3} (hu : DifferentiableAt ℝ u p) (ha : DifferentiableAt ℝ a p) :
    DifferentiableAt ℝ (fun q => tensorColumns (u q) (a q)) p ∧
      ‖fderiv ℝ (fun q => tensorColumns (u q) (a q)) p‖ ≤
        ‖u p‖ * ‖fderiv ℝ a p‖ + ‖fderiv ℝ u p‖ * ‖a p‖ := by
  let t := tensorColumns_bilinear l m
  have h := ((t.hasFDerivAt (u p, a p)).comp p (hu.hasFDerivAt.prodMk ha.hasFDerivAt)).congr_of_eventuallyEq
    (show (fun q => tensorColumns (u q) (a q)) =ᶠ[𝓝 p] _ by exact .of_forall fun _ => rfl)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply]
  change ‖tensorColumns (u p) (fderiv ℝ a p v) + tensorColumns (fderiv ℝ u p v) (a p)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_tensorColumns, norm_tensorColumns]
  have ha' := mul_le_mul_of_nonneg_left ((fderiv ℝ a p).le_opNorm v) (norm_nonneg (u p))
  have hu' := mul_le_mul_of_nonneg_right ((fderiv ℝ u p).le_opNorm v) (norm_nonneg (a p))
  linarith only [ha', hu']

private theorem fderiv_scalar_inv {f : Vec3 → ℝ} {p : Vec3} (hf : DifferentiableAt ℝ f p) (hp : f p ≠ 0) :
    DifferentiableAt ℝ (fun q => (f q)⁻¹) p ∧
      ‖fderiv ℝ (fun q => (f q)⁻¹) p‖ ≤ ‖fderiv ℝ f p‖ / (f p) ^ 2 := by
  have h := ((hasDerivAt_inv hp).comp_hasFDerivAt p hf.hasFDerivAt).congr_of_eventuallyEq
    (show (fun q => (f q)⁻¹) =ᶠ[𝓝 p] _ by exact .of_forall fun _ => rfl)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  have hs := ContinuousLinearMap.opNorm_smul_le (-(f p ^ 2)⁻¹) (fderiv ℝ f p)
  exact hs.trans_eq (by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), div_eq_inv_mul])

private theorem zeta_derivative_bounds : ∃ J : ℝ, 1 ≤ J ∧ ∀ r : ℝ, 0 ≤ r →
    |deriv zeta r| ≤ J ∧ |r * deriv zeta r| ≤ J ∧ |deriv zeta r + r * deriv (deriv zeta) r| ≤ J := by
  let f := fun r => |deriv zeta r| + |r * deriv zeta r| + |deriv zeta r + r * deriv (deriv zeta) r|
  have hd := (contDiff_infty_iff_deriv.mp CellCutoff.contDiff_zeta).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hcont : Continuous f := (hd.continuous.abs.add (continuous_id.mul hd.continuous).abs).add
    (hd.continuous.add (continuous_id.mul hdd.continuous)).abs
  obtain ⟨J, hJ⟩ := isCompact_Icc.bddAbove_image (f := f) (K := Icc (0 : ℝ) 2) hcont.continuousOn
  refine ⟨max 1 J, le_max_left _ _, ?_⟩
  intro r hr
  by_cases h : r ≤ 2
  · have hh : f r ≤ max 1 J := (hJ (mem_image_of_mem f ⟨hr, h⟩)).trans (le_max_right _ _)
    dsimp only [f] at hh
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [hh, abs_nonneg (deriv zeta r),
      abs_nonneg (r * deriv zeta r), abs_nonneg (deriv zeta r + r * deriv (deriv zeta) r)]
  · have he : zeta =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (lt_trans (by norm_num : (1 : ℝ) < 2) (lt_of_not_ge h))] with z hz
      exact CellCutoff.zeta_eq_one (mem_Ioi.mp hz).le
    rw [he.deriv_eq, he.deriv.deriv_eq]
    simp [show (0 : ℝ) ≤ max 1 J from zero_le_one.trans (le_max_left _ _)]

private theorem scalar_comp_derivative_bound {f : ℝ → ℝ} {a : Vec3 → ℝ} {p : Vec3} {s : ℝ}
    (hf : HasDerivAt f s (a p)) (ha : DifferentiableAt ℝ a p) :
    DifferentiableAt ℝ (f ∘ a) p ∧ ‖fderiv ℝ (f ∘ a) p‖ ≤ |s| * ‖fderiv ℝ a p‖ := by
  have h := hf.comp_hasFDerivAt p ha.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.opNorm_smul_le _ _

private theorem chain_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : Vec3 → E} {p : Vec3}
    (hf : DifferentiableAt ℝ f (a p)) (ha : DifferentiableAt ℝ a p) :
    DifferentiableAt ℝ (f ∘ a) p ∧
      ‖fderiv ℝ (f ∘ a) p‖ ≤ ‖fderiv ℝ f (a p)‖ * ‖fderiv ℝ a p‖ := by
  have h := hf.hasFDerivAt.comp p ha.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private theorem norm_differentiableAt {p : Vec3} (hp : p ≠ 0) :
    DifferentiableAt ℝ (fun q : Vec3 => ‖q‖) p := by
  simpa only [Real.rpow_one] using (ModelMap.norm_rpow_hasFDerivAt 1 hp).differentiableAt

private theorem norm_fderiv_norm_le (p : Vec3) : ‖fderiv ℝ (fun q : Vec3 => ‖q‖) p‖ ≤ 1 := by
  exact_mod_cast norm_fderiv_le_of_lipschitz ℝ (f := fun q : Vec3 => ‖q‖) (x₀ := p) lipschitzWith_one_norm

private theorem norm_freezingInGauge_derivative {l m : ℕ} (hl : 1 ≤ l) (hm : 2 ≤ m)
    (i : Fin m) {R K γ C J : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hZ : ∀ r : ℝ, 0 ≤ r → |deriv zeta r| ≤ J ∧ |r * deriv zeta r| ≤ J ∧
      |deriv zeta r + r * deriv (deriv zeta) r| ≤ J)
    (hB : ∀ {x : Vec3}, x ∈ closedBall (center m i) (activeRadius m K γ) →
      ‖backgroundGradient l R K γ i x‖ ≤ C / K ∧
      ‖fderiv ℝ (background l R K γ i) x‖ ≤ C / K ∧
      ‖x - center m i‖ * ‖fderiv ℝ (backgroundGradient l R K γ i) x‖ ≤ C / K ∧
      ‖background l R K γ i x - background l R K γ i (center m i)‖ ≤ (C / K) * ‖x - center m i‖) :
    Differentiable ℝ (freezingInGauge l i R K γ) ∧
    ∀ p : Vec3, ‖fderiv ℝ (freezingInGauge l i R K γ) p‖ ≤
      (2 * γ⁻¹ + J + γ * J * (4 + 4 * γ⁻¹ + 1)) * (C / K) := by
  have hK₀ : 0 < K := by linarith only [hK]
  have hm₀ : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  let a := C / K
  let M := (2 * γ⁻¹ + J + γ * J * (4 + 4 * γ⁻¹ + 1)) * a
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hlocal (p : Vec3) : DifferentiableAt ℝ (freezingInGauge l i R K γ) p ∧
      ‖fderiv ℝ (freezingInGauge l i R K γ) p‖ ≤ M := by
    by_cases hr : ‖p‖ < 1 / 2
    · have hnear : freezingInGauge l i R K γ =ᶠ[𝓝 p] fun _ => 0 := by
        have he := continuous_norm.continuousAt (x := p) (Iio_mem_nhds hr)
        filter_upwards [he] with q hq
        exact freezingInGauge_eq_zero_of_norm_le_half i (mem_Iio.mp hq).le
      have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : ConeBlocks l m) p).congr_of_eventuallyEq hnear
      rw [h.fderiv, ContinuousLinearMap.opNorm_zero]
      exact ⟨h.differentiableAt, hM⟩
    · have hr' : 1 / 2 ≤ ‖p‖ := le_of_not_gt hr
      let r := fun q : Vec3 => ‖q‖
      let y := displacement m K γ
      let d := fun q => ‖y q‖
      let x := centerInverse i K γ
      let Bg := backgroundGradient l R K γ i
      let B := Bg ∘ x
      let Γ := fun q : Vec3 => background l R K γ i (x q) - background l R K γ i (center m i)
      let u := fun q => (r q)⁻¹ • q
      let w := fun q => (d q)⁻¹ • Γ q
      let k := fun s : ℝ => γ * s * deriv zeta s
      have hp₀ : 0 < r p := by dsimp only [r]; linarith only [hr']
      have hp : p ≠ 0 := norm_pos_iff.mp hp₀
      have hy₀ : 0 < scale K m ^ γ⁻¹ := by positivity
      have hyp : y p ≠ 0 := radialGauge_ne_zero hy₀ _ hp
      have hd₀ : 0 < d p := norm_pos_iff.mpr hyp
      have hinv : (r p)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ hp₀]; dsimp only [r]; linarith only [hr']
      have hd_eq : ‖x p - center m i‖ = d p := by dsimp only [x, centerInverse, d, y]; rw [add_sub_cancel_left]
      have hall : x p ∈ closedBall (center m i) (activeRadius m K γ) := centerInverse_mem_closedBall i hK₀ hγ hr'
      obtain ⟨hB₁, hB₂, hB₃, hB₄⟩ := hB hall
      rw [hd_eq] at hB₃ hB₄
      change ‖Γ p‖ ≤ a * d p at hB₄
      have hB₃' : ‖fderiv ℝ Bg (x p)‖ ≤ a / d p := by rw [le_div_iff₀ hd₀, mul_comm]; exact hB₃
      have hY := (hasFDerivAt_radialGauge (scale K m ^ γ⁻¹) γ⁻¹ hp).differentiableAt
      have hY' : ‖fderiv ℝ y p‖ ≤ 2 * γ⁻¹ * d p := by
        have hα : 1 ≤ γ⁻¹ := by rw [← one_div, le_div_iff₀ hγ, one_mul]; linarith only [hγ']
        have h := InverseGaugeDerivative.norm_fderiv_radialGauge_le hy₀ hα hp
        change ‖fderiv ℝ y p‖ ≤ γ⁻¹ * (d p / r p) at h
        refine h.trans ?_
        have hi := mul_le_mul_of_nonneg_left hinv (show 0 ≤ γ⁻¹ * d p by positivity)
        rw [div_eq_mul_inv]
        linarith only [hi]
      have hxD : HasFDerivAt x (fderiv ℝ y p) p := by
        exact hY.hasFDerivAt.const_add (center m i)
      have hxD' : ‖fderiv ℝ x p‖ ≤ 2 * γ⁻¹ * d p := by rwa [hxD.fderiv]
      obtain ⟨hdD, hdD'⟩ := chain_bound (norm_differentiableAt hyp) hY
      have hdD₂ : ‖fderiv ℝ d p‖ ≤ 2 * γ⁻¹ * d p := hdD'.trans <|
        (mul_le_mul (norm_fderiv_norm_le (y p)) hY' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hrD := norm_differentiableAt hp
      have hrD' := norm_fderiv_norm_le p
      obtain ⟨hbgD, hBgD⟩ := BackgroundBounds.differentiableAt_background_and_gradient hl hm hR hK hγ hγ' i hall
      obtain ⟨hBD, hBD'⟩ := chain_bound hBgD hxD.differentiableAt
      have hBD₂ : ‖fderiv ℝ B p‖ ≤ 2 * γ⁻¹ * a := by
        refine hBD'.trans ((mul_le_mul hB₃' hxD' (norm_nonneg _) (by positivity)).trans_eq ?_)
        field_simp [hd₀.ne']
      have hΓ := (hbgD.comp p hxD.differentiableAt).sub (differentiableAt_const (background l R K γ i (center m i)))
      have hΓD : ‖fderiv ℝ Γ p‖ ≤ a * (2 * γ⁻¹ * d p) := by
        have h := ((hbgD.hasFDerivAt.comp p hxD.differentiableAt.hasFDerivAt).sub
          (hasFDerivAt_const (background l R K γ i (center m i)) p)).congr_of_eventuallyEq
          (show Γ =ᶠ[𝓝 p] _ by exact .of_forall fun _ => rfl)
        rw [h.fderiv, sub_zero]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hB₂ hxD' (norm_nonneg _) ha)
      obtain ⟨hdInv, hdInv'⟩ := fderiv_scalar_inv (f := d) hdD hd₀.ne'
      have hdInv₂ : ‖fderiv ℝ (fun q => (d q)⁻¹) p‖ ≤ (2 * γ⁻¹) / d p := by
        refine hdInv'.trans ((div_le_div_of_nonneg_right hdD₂ (sq_nonneg _)).trans_eq ?_)
        field_simp [hd₀.ne']
      obtain ⟨hwD, hwD'⟩ := scalar_vector_derivative_bound (f := fun q => (d q)⁻¹) (a := Γ) hdInv hΓ
      have hw₀ : ‖w p‖ ≤ a := by
        rw [show w p = (d p)⁻¹ • Γ p from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀)]
        exact (mul_le_mul_of_nonneg_left hB₄ (inv_nonneg.mpr hd₀.le)).trans_eq (by field_simp [hd₀.ne'])
      have hwD₂ : ‖fderiv ℝ w p‖ ≤ 4 * γ⁻¹ * a := by
        refine hwD'.trans ?_
        rw [abs_of_pos (inv_pos.mpr hd₀)]
        have h₁ := mul_le_mul_of_nonneg_left hΓD (inv_nonneg.mpr hd₀.le)
        have h₂ := mul_le_mul hdInv₂ hB₄ (norm_nonneg _) (by positivity)
        refine (add_le_add h₁ h₂).trans_eq ?_
        field_simp [hd₀.ne']
        ring
      obtain ⟨hrInv, hrInv'⟩ := fderiv_scalar_inv (f := r) hrD hp₀.ne'
      obtain ⟨huD, huD'⟩ := scalar_vector_derivative_bound (f := fun q => (r q)⁻¹) (a := fun q => q)
        hrInv (differentiableAt_id (𝕜 := ℝ) (x := p))
      have hu₀ : ‖u p‖ = 1 := by
        change ‖(r p)⁻¹ • p‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp₀)]
        exact inv_mul_cancel₀ hp₀.ne'
      have huD₂ : ‖fderiv ℝ u p‖ ≤ 4 := by
        refine huD'.trans ?_
        rw [show fderiv ℝ (fun q : Vec3 => q) p = ContinuousLinearMap.id ℝ Vec3 from fderiv_id,
          ContinuousLinearMap.norm_id, mul_one, abs_of_pos (inv_pos.mpr hp₀)]
        have h₁ := hrInv'.trans (div_le_div_of_nonneg_right hrD' (sq_nonneg _))
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))).trans ?_
        have h₂ : (1 / (r p) ^ 2) * ‖p‖ = (r p)⁻¹ := by
          change (1 / (r p) ^ 2) * r p = (r p)⁻¹
          field_simp [hp₀.ne']
        rw [h₂]
        linarith only [hinv]
      obtain ⟨hTD, hTD'⟩ := tensorColumns_derivative_bound (u := u) (a := w) huD hwD
      have hT₀ : ‖tensorColumns (u p) (w p)‖ ≤ a := by rw [norm_tensorColumns, hu₀, one_mul]; exact hw₀
      have hTD₂ : ‖fderiv ℝ (fun q => tensorColumns (u q) (w q)) p‖ ≤ (4 + 4 * γ⁻¹) * a := by
        refine hTD'.trans ?_
        rw [hu₀, one_mul, add_mul]
        exact (add_le_add hwD₂ (mul_le_mul huD₂ hw₀ (norm_nonneg _) (by norm_num))).trans_eq (add_comm _ _)
      obtain ⟨hζD, hζD'⟩ := scalar_comp_derivative_bound
        (CellCutoff.contDiff_zeta.differentiable (by simp) (r p)).hasDerivAt hrD
      have hζ₀ : |zeta (r p)| ≤ 1 := by
        rw [abs_of_nonneg (CellCutoff.zeta_mem_Icc _).1]
        exact (CellCutoff.zeta_mem_Icc _).2
      have hζD₂ : ‖fderiv ℝ (zeta ∘ r) p‖ ≤ J := hζD'.trans
        ((mul_le_mul (hZ _ hp₀.le).1 hrD' (norm_nonneg _) hJ).trans_eq (mul_one _))
      have hζ' := ((contDiff_infty_iff_deriv.mp CellCutoff.contDiff_zeta).2).differentiable (by simp) (r p)
      have hk : HasDerivAt k (γ * (deriv zeta (r p) + r p * deriv (deriv zeta) (r p))) (r p) := by
        have h := ((hasDerivAt_id (r p)).mul hζ'.hasDerivAt).const_mul γ
        have h' := h.congr_of_eventuallyEq (show k =ᶠ[𝓝 (r p)] _ by
          refine .of_forall fun q => ?_
          change γ * q * deriv zeta q = γ * (q * deriv zeta q)
          exact mul_assoc _ _ _)
        simpa only [id_eq, one_mul] using h'
      obtain ⟨hkD, hkD'⟩ := scalar_comp_derivative_bound hk hrD
      have hk₀ : |k (r p)| ≤ γ * J := by
        rw [show k (r p) = γ * (r p * deriv zeta (r p)) from by dsimp only [k]; ring, abs_mul, abs_of_pos hγ]
        exact mul_le_mul_of_nonneg_left (hZ _ hp₀.le).2.1 hγ.le
      have hkD₂ : ‖fderiv ℝ (k ∘ r) p‖ ≤ γ * J := by
        refine hkD'.trans ?_
        rw [abs_mul, abs_of_pos hγ]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hZ _ hp₀.le).2.2 hγ.le) hrD' (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      obtain ⟨hL, hL'⟩ := scalar_vector_derivative_bound hζD hBD
      obtain ⟨hR', hR₂⟩ := scalar_vector_derivative_bound hkD hTD
      have hf := (hL.hasFDerivAt.neg).add hR'.hasFDerivAt
      have hf' : HasFDerivAt (freezingInGauge l i R K γ)
          (-fderiv ℝ (fun q => (zeta ∘ r) q • B q) p +
            fderiv ℝ (fun q => (k ∘ r) q • tensorColumns (u q) (w q)) p) p := hf
      refine ⟨hf'.differentiableAt, ?_⟩
      rw [hf'.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have hLeft := hL'.trans (add_le_add (mul_le_mul hζ₀ hBD₂ (norm_nonneg _) zero_le_one)
        (mul_le_mul hζD₂ hB₁ (norm_nonneg _) hJ))
      have hRight := hR₂.trans (add_le_add (mul_le_mul hk₀ hTD₂ (norm_nonneg _) (by positivity))
        (mul_le_mul hkD₂ hT₀ (norm_nonneg _) (by positivity)))
      exact (add_le_add hLeft hRight).trans_eq (by dsimp only [M]; ring)
  exact ⟨fun p => (hlocal p).1, fun p => (hlocal p).2⟩

/-- The uniform estimate (lipW) for the actual freezing correction. -/
theorem freezingGradient_secant_bound {l : ℕ} (hl : 1 ≤ l) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 2 ≤ m → ∀ {R K : ℝ}, 1 ≤ R → 8 ≤ K →
      (∀ j : Fin m, Function.Injective (phi R j)) → ∀ (i : Fin m) {x y : Vec3},
        (∀ j : Fin m, x ≠ center m j) → (∀ j : Fin m, y ≠ center m j) →
        ‖freezingGradient l R K γ i x - freezingGradient l R K γ i y‖ ≤
          C / K * ‖CellMap.gauge R K γ i x - CellMap.gauge R K γ i y‖ := by
  obtain ⟨C₀, hC₀, hC⟩ := BackgroundBounds.background_value_and_derivative_bounds hl hγ hγ'
  obtain ⟨J, hJ, hZ⟩ := zeta_derivative_bounds
  let C := (2 * γ⁻¹ + J + γ * J * (4 + 4 * γ⁻¹ + 1)) * C₀
  have hCpos : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro m hm R K hR hK hφ i x y hx hy
  have hK₀ : 0 < K := by linarith only [hK]
  obtain ⟨hd, hp⟩ := norm_freezingInGauge_derivative hl hm i hR hK hγ hγ' hC₀ (zero_le_one.trans hJ) hZ
    (fun hx => hC hm hR hK i hx)
  have hLip : LipschitzWith (⟨C / K, by positivity⟩ : ℝ≥0) (freezingInGauge l i R K γ) := by
    refine lipschitzWith_of_nnnorm_fderiv_le hd fun p => NNReal.coe_le_coe.mp ?_
    change ‖fderiv ℝ (freezingInGauge l i R K γ) p‖ ≤ C / K
    exact (hp p).trans_eq (by dsimp only [C]; ring)
  rw [freezingGradient_eq_inGauge hl hm i hR hK hγ hγ' hφ hx,
    freezingGradient_eq_inGauge hl hm i hR hK hγ hγ' hφ hy]
  have h := hLip.dist_le_mul (CellMap.gauge R K γ i x) (CellMap.gauge R K γ i y)
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

end FatSingularSets.GaugeFreezeError
