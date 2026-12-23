module

public import FatSingularSets.CellMap
public import FatSingularSets.CellNull
public import FatSingularSets.MarkerDerivative
public import FatSingularSets.RotationError

@[expose] public section

/-!
# The derivative near a cell center

The cone component of (rotation) follows by differentiating the active direction,
freezing the background and identifying the scaled model derivative with `H`.
-/

open Set Filter Metric
open scoped BigOperators InnerProductSpace Topology

namespace FatSingularSets.RotationDerivative

open CellCutoff (center chi zeta directionClock transitionScale)
open CellMap (phi scale rho component background V)
open CellQuadratic (ConeTarget MarkerTarget Target scalarBlocks blockH)
open ModelMap (Vec3 Sym3 g H tensorPower)
open RotationError (angular rotationError)

private theorem phi_eq_shift {m : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin m) {z : Vec3}
    (hz : ‖z‖ ≤ R) : phi R i z = z - center m i :=
  warpedTranslation_of_norm_le hR (fun _ h => CellCutoff.chi_eq_one h.2) _ hz

private theorem mem_activeBall {m : ℕ} (hm : 2 ≤ m) {R K γ : ℝ}
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (i : Fin m)
    (hφ : Function.Injective (phi R i)) {z : Vec3} (hz : z ≠ center m i)
    (hr : 1 / 2 ≤ rho R K γ i z) :
    z ∈ closedBall (center m i) (((1 / 2 : ℝ) * K * Real.sqrt m) ^ (-1 / γ)) := by
  have h : z ∈ {y | y ≠ center m i ∧ (1 / 2 : ℝ) ≤ rho R K γ i y} := ⟨hz, hr⟩
  rw [CellMap.rho_superlevel_eq hm hR hK hγ hγ' le_rfl i hφ] at h
  exact h.1

private theorem other_rho_lt_half {m : ℕ} (hm : 2 ≤ m) {R K γ : ℝ}
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    {i j : Fin m} (hij : i ≠ j) (hφ : ∀ k : Fin m, Function.Injective (phi R k))
    {z : Vec3} (hz : ∀ k : Fin m, z ≠ center m k) (hi : 1 / 2 ≤ rho R K γ i z) :
    rho R K γ j z < 1 / 2 := by
  by_contra! hj
  have hbi := mem_activeBall hm hR hK hγ hγ' i (hφ i) (hz i) hi
  have hbj := mem_activeBall hm hR hK hγ hγ' j (hφ j) (hz j) hj
  have hrad := gauge_radius_le hm hK hγ hγ' (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl)
  exact Set.disjoint_left.mp (center_closedBall_disjoint hij hrad hrad) hbi hbj

private theorem eventually_off_centers {m : ℕ} {x : Vec3} (hx : ∀ k : Fin m, x ≠ center m k) :
    ∀ᶠ z in 𝓝 x, ∀ k : Fin m, z ≠ center m k := by
  let s := ⋂ k : Fin m, {z : Vec3 | z ≠ center m k}
  have hs : IsOpen s := isOpen_iInter_of_finite fun _ => isOpen_ne
  have hx' : x ∈ s := mem_iInter.mpr hx
  exact (hs.eventually_mem hx').mono fun _ hz => mem_iInter.mp hz

private theorem deriv_zeta_eq_zero {r : ℝ} (hr : 1 ≤ r) : deriv zeta r = 0 := by
  have he : EqOn zeta (fun _ => (1 : ℝ)) (Ici 1) := fun _ hz => CellCutoff.zeta_eq_one hz
  rw [← (CellCutoff.contDiff_zeta.differentiable (by simp) r).derivWithin (uniqueDiffOn_Ici 1 r hr),
    derivWithin_congr he (he hr)]
  change derivWithin (Function.const ℝ (1 : ℝ)) _ _ = 0
  rw [derivWithin_const]
  rfl

private theorem direction_radialGauge_eq {c γ : ℝ} (hc : 0 < c) {y : Vec3} (hy : y ≠ 0) :
    ‖radialGauge c γ y‖⁻¹ • radialGauge c γ y = ‖y‖⁻¹ • y := by
  have hn := norm_pos_iff.mpr hy
  have hc' : c * ‖y‖ ^ (-γ) ≠ 0 := by positivity
  rw [norm_radialGauge hc γ hy, radialGauge, smul_smul,
    show -1 - γ = -γ + (-1) by ring, Real.rpow_add hn, Real.rpow_neg_one,
    ← mul_assoc c, inv_mul_cancel_left₀ hc']

private theorem hasFDerivAt_rho_near {m : ℕ} {R K γ : ℝ} (hc : 0 < scale K m)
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
    rw [rho, CellMap.gauge, phi_eq_shift hR i hzn, norm_radialGauge hc γ (sub_ne_zero.mpr hz')]
  have hp' : HasFDerivAt (fun z => scale K m * ‖z - center m i‖ ^ (-γ))
      ((scale K m * (-γ * ‖y‖ ^ (-γ - 2))) • innerSL ℝ y) x := by
    simpa only [ContinuousLinearMap.comp_id, smul_smul, Function.comp_def] using hp
  exact hp'.congr_of_eventuallyEq hρ

private theorem hasFDerivAt_component_near {l m : ℕ} {R K γ : ℝ} (i : Fin m)
    {x : Vec3} (hx : x ≠ center m i) (hRx : ‖x‖ < R) :
    let y := x - center m i
    HasFDerivAt (component l R K γ i) (scale K m • fderiv ℝ (g l (1 - γ)) y) x := by
  let y := x - center m i
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have hR : 0 < R := (norm_nonneg x).trans_lt hRx
  have hshift : HasFDerivAt (fun z => z - center m i) (ContinuousLinearMap.id ℝ Vec3) x := by
    simpa only [sub_zero, Pi.sub_def, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (center m i) x)
  have hg := hasFDerivAt_warped_model l (γ := γ) (scale K m) hshift hy
  rw [ContinuousLinearMap.comp_id] at hg
  refine hg.congr_of_eventuallyEq ?_
  have hb : ∀ᶠ z : Vec3 in 𝓝 x, z ∈ ball (0 : Vec3) R :=
    isOpen_ball.eventually_mem (x := x) (by rwa [mem_ball, dist_zero_right])
  filter_upwards [hb] with z hz
  have hzn : ‖z‖ ≤ R := (by simpa only [mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
  rw [component, phi_eq_shift hR i hzn]

private theorem component_eq_radial {l m : ℕ} {R K γ : ℝ} (hc : 0 < scale K m)
    (hγ : γ < 1 / 2) (i : Fin m) {x : Vec3} (hx : x ≠ center m i) (hRx : ‖x‖ < R) :
    let y := x - center m i
    component l R K γ i x = (rho R K γ i x * ‖y‖) • tensorPower l (‖y‖⁻¹ • y) := by
  let y := x - center m i
  let d := ‖y‖
  let u := d⁻¹ • y
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have hd : 0 < d := norm_pos_iff.mpr hy
  have hu : ‖u‖ = 1 := by
    rw [show u = d⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have hGu : g l (1 - γ) u = tensorPower l u := by
    have hne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    rw [g, ite_eq_right hne, hu, Real.one_rpow, one_smul]
  have hscale : d • u = y := by rw [show u = d⁻¹ • y from rfl, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hGy : g l (1 - γ) y = d ^ (1 - γ) • tensorPower l u := by
    rw [← hscale, ModelMap.g_smul l (by linarith only [hγ]) hd.le, hGu]
  have hφx : phi R i x = y := phi_eq_shift ((norm_nonneg x).trans_lt hRx) i hRx.le
  have hpow : d ^ (1 - γ) = d ^ (-γ) * d := by
    rw [show 1 - γ = -γ + 1 by ring, Real.rpow_add hd, Real.rpow_one]
  change component l R K γ i x = (rho R K γ i x * d) • tensorPower l u
  rw [component, hφx, hGy, smul_smul, rho, CellMap.gauge, hφx, norm_radialGauge hc γ hy,
    mul_assoc, hpow]

private theorem differentiableAt_background_coord {m l : ℕ} {R K γ : ℝ} (hR : 0 < R)
    (i j : Fin m) {x : Vec3} (hx : ∀ k : Fin m, phi R k x ≠ 0) :
    DifferentiableAt ℝ (fun z => background l R K γ i z j) x := by
  let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => Sym3 l) j
  have he (z : Vec3) : background l R K γ i z j =
      ∑ k ∈ Finset.univ.erase i, CellCutoff.branchBasis k j • component l R K γ k z := by
    change e (∑ k ∈ Finset.univ.erase i, scalarBlocks (CellCutoff.branchBasis k) (component l R K γ k z)) = _
    rw [map_sum]
    rfl
  simp_rw [he]
  refine DifferentiableAt.fun_sum fun k _ => ?_
  exact (hasFDerivAt_warped_model l (γ := γ) (scale K m)
    ((CellMap.contDiff_phi hR k).differentiable (by simp) x).hasFDerivAt
    (hx k)).differentiableAt.const_smul (CellCutoff.branchBasis k j : ℝ)

private theorem differentiableAt_V {m l : ℕ} {R K γ T ε μ : ℝ} (hR : 0 < R)
    (hK : 0 < K) (hT : 0 < T) (hε : 0 ≤ ε) {x : Vec3} (hx : ∀ i : Fin m, phi R i x ≠ 0) :
    DifferentiableAt ℝ (V l m R K γ T ε μ) x := by
  let U := ⋂ i : Fin m, {z : Vec3 | phi R i z ≠ 0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_ne (x := (0 : Vec3))).preimage (CellMap.contDiff_phi hR i).continuous
  have hf := CellMap.contDiffOn_V l m (γ := γ) (μ := μ) hR hK hT hε (s := U)
    (fun _ hz => mem_iInter.mp hz)
  have hxU : x ∈ U := mem_iInter.mpr hx
  exact ((hf x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)

/-- The cone component of (rotation), in the packed gradient carrier of (defQ). -/
theorem cone_derivative_near_center (l m : ℕ) (hm : 2 ≤ m)
    {R K γ T ε μ : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 1 / 2 ≤ T) (hε : 0 ≤ ε) (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    {x : Vec3} (hx : ∀ i : Fin m, x ≠ center m i) (i : Fin m) (hr : 1 ≤ rho R K γ i x) :
    let p := CellMap.gauge R K γ i x
    (CellNull.pack (WithLp.toLp 2
      (fun b : Fin 3 => fderiv ℝ (V l m R K γ T ε μ) x (EuclideanSpace.single b 1)))).fst =
      blockH l m (1 - γ) (scalarBlocks (directionClock i T ε ‖p‖) p) + rotationError l i γ T ε p := by
  let y := x - center m i
  let d := ‖y‖
  let r := rho R K γ i x
  let p := CellMap.gauge R K γ i x
  let u := d⁻¹ • y
  let c := scale K m
  have hy : y ≠ 0 := sub_ne_zero.mpr (hx i)
  have hd : 0 < d := norm_pos_iff.mpr hy
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hT₀ : 0 < T := by linarith only [hT]
  have hm₀ : 0 < m := by omega
  have hc : 0 < c := by dsimp only [c, scale]; positivity
  have hri : 1 / 2 ≤ rho R K γ i x := by linarith only [hr]
  have hxφ (j : Fin m) := CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR]) j (hφ j) (hx j)
  have hrad := gauge_radius_le hm hK hγ hγ' (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl)
  have hball := mem_activeBall hm hR hK hγ hγ' i (hφ i) (hx i) hri
  have hxR : ‖x‖ < R := (by
    simpa only [mem_ball, dist_zero_right] using center_closedBall_subset_unit i hrad hball : ‖x‖ < 1).trans_le hR
  have hφx : phi R i x = y := phi_eq_shift hR₀ i hxR.le
  have hp : p = radialGauge c γ y := by rw [show p = CellMap.gauge R K γ i x from rfl, CellMap.gauge, hφx]
  have hp₀ : p ≠ 0 := hp ▸ radialGauge_ne_zero hc γ hy
  have hrp : ‖p‖ = r := rfl
  have hdirection : ‖p‖⁻¹ • p = u := by rw [hp, direction_radialGauge_eq hc hy]
  have hradial : r = c * d ^ (-γ) := by rw [← hrp, hp, norm_radialGauge hc γ hy]
  let Dρ : Vec3 →L[ℝ] ℝ := ((c * (-γ * d ^ (-γ - 2))) • innerSL ℝ y)
  have hDρ : HasFDerivAt (rho R K γ i) Dρ x := hasFDerivAt_rho_near hc i (hx i) hxR
  have hρbasis (b : Fin 3) : Dρ (EuclideanSpace.single b 1) = -(γ * r / d) * u b := by
    simp only [Dρ, u, smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      one_mul, conj_trivial, PiLp.smul_apply]
    have hpw : d ^ (-γ - 2) = d ^ (-γ) / d ^ (2 : ℕ) := by rw [Real.rpow_sub hd, Real.rpow_two]
    rw [hpw, hradial]
    field_simp [hd.ne']
  let DG : Vec3 →L[ℝ] Sym3 l := c • fderiv ℝ (g l (1 - γ)) y
  have hDG : HasFDerivAt (component l R K γ i) DG x :=
    hasFDerivAt_component_near i (hx i) hxR
  have hH (b : Fin 3) : DG (EuclideanSpace.single b 1) = H l (1 - γ) p b := by
    have h := scaled_gradient_eq_H_radialGauge l hc hγ' hy
    rw [hp]
    exact congrArg (fun Z : ConePairing.GradientSpace l => Z b) h
  have hG : component l R K γ i x = (r*d) • tensorPower l u :=
    component_eq_radial hc hγ' i (hx i) hxR (l := l)
  have hnear : ∀ᶠ z in 𝓝 x, 1 / 2 < rho R K γ i z :=
    hDρ.continuousAt (Ioi_mem_nhds (show 1 / 2 < rho R K γ i x by linarith only [hr]))
  have hV : DifferentiableAt ℝ (V l m R K γ T ε μ) x :=
    differentiableAt_V hR₀ hK₀ hT₀ hε hxφ
  have hw := ((CellCutoff.contDiffOn_directionClock i hT₀ hε).contDiffAt
    (Ioi_mem_nhds (by linarith only [hr] : 0 < rho R K γ i x))).differentiableAt (by simp)
  have hζ := (CellCutoff.contDiff_zeta.differentiable (by simp) r).hasDerivAt
  rw [deriv_zeta_eq_zero hr] at hζ
  dsimp only
  rw [CellQuadratic.blockH_scalarBlocks l m _ _ (fun j => CellCutoff.directionClock_nonneg i j T ε ‖p‖)]
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro b
  let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j
  let proj : Target l m →L[ℝ] Sym3 l := (PiLp.proj 2 (fun _ : Fin m => Sym3 l) j).comp
    (WithLp.fstL 2 ℝ (ConeTarget l m) (MarkerTarget m))
  let dV : Vec3 →L[ℝ] Target l m := fderiv ℝ (V l m R K γ T ε μ) x
  have hproj : HasFDerivAt (proj ∘ V l m R K γ T ε μ) (proj.comp dV) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := WithLp 2 (ConeTarget l m × MarkerTarget m)) x
      (proj.hasFDerivAt (x := V l m R K γ T ε μ x)) hV.hasFDerivAt
  let bg := fun z : Vec3 => background l R K γ i z j
  let dbg := fderiv ℝ bg x
  have hbg : HasFDerivAt bg dbg x := (differentiableAt_background_coord hR₀ i j hxφ).hasFDerivAt
  have hwj := (e.hasFDerivAt (x := directionClock i T ε r)).comp_hasDerivAt r hw.hasDerivAt
  have hrotate := (hwj.comp_hasFDerivAt x hDρ).smul hDG
  have hfreeze := (hζ.comp_hasFDerivAt x hDρ).smul
    (hbg.sub (hasFDerivAt_const (bg (center m i)) x))
  have hlocal := (hrotate.sub hfreeze).add hbg
  have heq : (proj ∘ V l m R K γ T ε μ) =ᶠ[𝓝 x]
      fun z => (e (directionClock i T ε (rho R K γ i z)) • component l R K γ i z -
        zeta (rho R K γ i z) • (bg z - bg (center m i))) + bg z := by
    filter_upwards [hnear, eventually_off_centers hx] with z hz hz'
    rw [Function.comp_apply, CellMap.V_of_other_rho_le_half l hT i z
      (fun k hk => (other_rho_lt_half hm hR hK hγ hγ' hk.symm hφ hz' hz.le).le)]
    rfl
  have hactual := hlocal.congr_of_eventuallyEq heq
  change ((proj.comp dV) (EuclideanSpace.single b 1)) = _
  rw [← hproj.fderiv, hactual.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    Function.comp_apply, CellCutoff.zeta_eq_one hr, zero_smul, zero_apply, add_zero, sub_zero,
    one_smul, sub_add_cancel]
  rw [hH, hρbasis, hG, rotationError, ite_eq_right hp₀, hdirection]
  simp only [angular, scalarBlocks, PiLp.smul_apply, smul_smul, PiLp.add_apply,
    smul_eq_mul, e, PiLp.proj_apply]
  congr 1
  congr 1
  rw [show ‖CellMap.gauge R K γ i x‖ = r from rfl]
  dsimp only [r]
  field_simp [hd.ne']

end FatSingularSets.RotationDerivative
