module

public import FatSingularSets.FarComparison
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

@[expose] public section

/-!
# The cone error before rotation

The representation (repr) as the sum of the derivative corrections due to
warping the centers and freezing the background.
-/

open Set Filter
open scoped InnerProductSpace BigOperators Topology

namespace FatSingularSets.FarConeRepresentation

open CellCutoff (center zeta directionClock branchBasis)
open CellMap (phi scale rho component background coneSummand V)
open CellQuadratic (ConeBlocks ConeTarget MarkerTarget Target scalarBlocks blockH)
open ModelMap (Vec3 Sym3 g H)
open NearComparison (packedGradient)
open FarComparison (gaugeList coneError)

/-- The frozen-background correction (defW). The cutoff already makes it
zero beyond the closed active ball. -/
noncomputable def freezingMap (l : ℕ) {m : ℕ} (R K γ : ℝ) (i : Fin m) (x : Vec3) : ConeTarget l m :=
  -(zeta (rho R K γ i x) • (background l R K γ i x - background l R K γ i (center m i)))

/-- The columns of the cone correction `D Wᵢ`. -/
noncomputable def freezingGradient (l : ℕ) {m : ℕ} (R K γ : ℝ) (i : Fin m) (x : Vec3) : ConeBlocks l m :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun b : Fin 3 =>
    fderiv ℝ (freezingMap l R K γ i) x (EuclideanSpace.single b 1) j

/-- The cone correction `Eⱼ` obtained by composing the scaled model derivative
with the differential of the displacement of center `j`. -/
noncomputable def warpCorrection (l : ℕ) {m : ℕ} (R K γ : ℝ) (j : Fin m) (x : Vec3) :
    ConePairing.GradientSpace l :=
  WithLp.toLp 2 fun b : Fin 3 =>
    (scale K m) • fderiv ℝ (g l (1 - γ)) (phi R j x)
      ((fderiv ℝ (phi R j) x - ContinuousLinearMap.id ℝ Vec3) (EuclideanSpace.single b 1))

private theorem differentiableAt_rho {m : ℕ} {R K γ : ℝ} (hR : 0 < R) (hc : 0 < scale K m)
    (i : Fin m) {x : Vec3} (hx : phi R i x ≠ 0) : DifferentiableAt ℝ (rho R K γ i) x := by
  have hp := ((CellMap.contDiff_phi hR i).differentiable (by simp) x).hasFDerivAt
  have hg := (hasFDerivAt_radialGauge (scale K m) γ hx).comp x hp
  have h := (ModelMap.norm_rpow_hasFDerivAt 1 (radialGauge_ne_zero hc γ hx)).comp x hg
  simp only [Function.comp_def, Real.rpow_one] at h
  exact h.differentiableAt

private theorem differentiableAt_background {l m : ℕ} {R K γ : ℝ} (hR : 0 < R)
    (i : Fin m) {x : Vec3} (hx : ∀ j : Fin m, phi R j x ≠ 0) :
    DifferentiableAt ℝ (background l R K γ i) x := by
  rw [differentiableAt_piLp 2]
  intro j
  let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => Sym3 l) j
  have he (z : Vec3) : background l R K γ i z j =
      ∑ k ∈ Finset.univ.erase i, branchBasis k j • component l R K γ k z := by
    change e (∑ k ∈ Finset.univ.erase i, scalarBlocks (branchBasis k) (component l R K γ k z)) = _
    rw [map_sum]
    rfl
  simp_rw [he]
  refine DifferentiableAt.fun_sum fun k _ => ?_
  exact (hasFDerivAt_warped_model l (γ := γ) (scale K m)
    ((CellMap.contDiff_phi hR k).differentiable (by simp) x).hasFDerivAt
    (hx k)).differentiableAt.const_smul (branchBasis k j : ℝ)

private theorem differentiableAt_freezingMap {l m : ℕ} {R K γ : ℝ} (hR : 0 < R) (hc : 0 < scale K m)
    (i : Fin m) {x : Vec3} (hx : ∀ j : Fin m, phi R j x ≠ 0) :
    DifferentiableAt ℝ (freezingMap l R K γ i) x := by
  have hρ := differentiableAt_rho (γ := γ) hR hc i (hx i)
  have hz := ((CellCutoff.contDiff_zeta.differentiable (by simp)) (rho R K γ i x)).comp x hρ
  have hb : DifferentiableAt ℝ (background l R K γ i) x := differentiableAt_background hR i hx
  rw [differentiableAt_piLp 2] at hb ⊢
  intro j
  exact (hz.smul ((hb j).sub (differentiableAt_const (background l R K γ i (center m i) j)))).neg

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

private theorem hasDerivAt_directionClock_eq_basis {m : ℕ} (i : Fin m) {T ε r : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hr : 0 < r) (hrT : r ≤ T) :
    HasDerivAt (directionClock i T ε) 0 r := by
  have h := ((CellCutoff.contDiffOn_directionClock i hT hε).contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)
  have he : EqOn (directionClock i T ε) (fun _ => branchBasis i) (Iic T) :=
    fun _ hz => CellCutoff.directionClock_eq_basis i hz
  have hzero : deriv (directionClock i T ε) r = 0 := by
    rw [← h.derivWithin (uniqueDiffOn_Iic T r hrT), derivWithin_congr he (he hrT)]
    change derivWithin (Function.const ℝ (branchBasis i)) _ _ = 0
    rw [derivWithin_const]
    rfl
  simpa only [hzero] using h.hasDerivAt

/-- The cone error before rotation is the packed sum of the warp and
frozen-background corrections (repr). This includes the level `ρᵢ=T`. -/
theorem coneError_eq_warp_add_freezing (l m : ℕ) {R K γ T ε μ : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hγ' : γ < 1 / 2) (hT : 0 < T) (hε : 0 ≤ ε)
    {x : Vec3} (hx : ∀ i : Fin m, phi R i x ≠ 0) (hr : ∀ i : Fin m, rho R K γ i x ≤ T) :
    coneError l m R K γ T ε μ x =
      WithLp.toLp 2 (fun j : Fin m => warpCorrection l R K γ j x) +
        ∑ i : Fin m, freezingGradient l R K γ i x := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro b
  let bc := EuclideanSpace.single b (1 : ℝ)
  let proj : Target l m →L[ℝ] Sym3 l := (PiLp.proj 2 (fun _ : Fin m => Sym3 l) j).comp
    (WithLp.fstL 2 ℝ (ConeTarget l m) (MarkerTarget m))
  let dV : Vec3 →L[ℝ] Target l m := fderiv ℝ (V l m R K γ T ε μ) x
  let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => Sym3 l) j
  let ej := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j
  let eG := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ConePairing.GradientSpace l) j
  let eb := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => Sym3 l) b
  let D (i : Fin m) := (scale K m • fderiv ℝ (g l (1 - γ)) (phi R i x)).comp (fderiv ℝ (phi R i) x)
  let DW (i : Fin m) := e.comp (fderiv ℝ (freezingMap l R K γ i) x)
  have hm₀ : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hV : DifferentiableAt ℝ (V l m R K γ T ε μ) x := differentiableAt_V hR hK hT hε hx
  have hproj : HasFDerivAt (proj ∘ V l m R K γ T ε μ) (proj.comp dV) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := WithLp 2 (ConeTarget l m × MarkerTarget m)) x
      (proj.hasFDerivAt (x := V l m R K γ T ε μ x)) hV.hasFDerivAt
  have hsum (i : Fin m) : HasFDerivAt (fun z => coneSummand l R K γ T ε i z j)
      ((branchBasis i j : ℝ) • D i + DW i) x := by
    have hiρ := (differentiableAt_rho (γ := γ) hR hc i (hx i)).hasFDerivAt
    have hir : 0 < rho R K γ i x := norm_pos_iff.mpr (radialGauge_ne_zero hc γ (hx i))
    have hw := hasDerivAt_directionClock_eq_basis i hT hε hir (hr i)
    have hwi := (ej.hasFDerivAt (x := directionClock i T ε (rho R K γ i x))).comp_hasDerivAt _ hw
    have hiG : HasFDerivAt (component l R K γ i) (D i) x := hasFDerivAt_warped_model l
      (scale K m) ((CellMap.contDiff_phi hR i).differentiable (by simp) x).hasFDerivAt (hx i)
    have hW : HasFDerivAt (e ∘ freezingMap l R K γ i) (DW i) x :=
      HasFDerivAt.comp (𝕜 := ℝ) (F := PiLp 2 (fun _ : Fin m => Sym3 l)) x
        (e.hasFDerivAt (x := freezingMap l R K γ i x))
        (differentiableAt_freezingMap hR hc i hx).hasFDerivAt
    have hfull := ((hwi.comp_hasFDerivAt x hiρ).smul hiG).add hW
    have hh := hfull.congr_of_eventuallyEq (show (fun z => coneSummand l R K γ T ε i z j) =ᶠ[𝓝 x] _ by
      refine .of_forall fun z => ?_
      change coneSummand l R K γ T ε i z j =
        ej (directionClock i T ε (rho R K γ i z)) • component l R K γ i z + e (freezingMap l R K γ i z)
      simp only [coneSummand, freezingMap, sub_eq_add_neg]
      rfl)
    have hbasis : ej (branchBasis i) = branchBasis i j := rfl
    simpa only [Function.comp_apply, PiLp.proj_apply, CellCutoff.directionClock_eq_basis i (hr i),
      map_zero, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero, hbasis] using hh
  have htotal := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hsum i)).congr_of_eventuallyEq
    (show (proj ∘ V l m R K γ T ε μ) =ᶠ[𝓝 x] _ by
      refine .of_forall fun z => ?_
      change e (∑ k : Fin m, coneSummand l R K γ T ε k z) = _
      rw [map_sum]
      rfl)
  have hd : proj.comp dV = ∑ i : Fin m, ((branchBasis i j : ℝ) • D i + DW i) :=
    hproj.fderiv.symm.trans htotal.fderiv
  have hH : (scale K m) • fderiv ℝ (g l (1 - γ)) (phi R j x) bc =
      H l (1 - γ) (CellMap.gauge R K γ j x) b :=
    congrArg (fun G : ConePairing.GradientSpace l => G b) (scaled_gradient_eq_H_radialGauge l hc hγ' (hx j))
  change (proj.comp dV) bc - H l (1 - γ) (CellMap.gauge R K γ j x) b =
    warpCorrection l R K γ j x b + eb (eG (∑ k : Fin m, freezingGradient l R K γ k x))
  rw [hd, sum_apply, map_sum, map_sum]
  simp only [add_apply, smul_apply, Finset.sum_add_distrib, CellCutoff.branchBasis_apply]
  have hsingle : (∑ i : Fin m, (if j = i then (1 : ℝ) else 0) • D i bc) = D j bc := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi.symm, zero_smul]
    · simp
  rw [hsingle]
  have heval (i : Fin m) : eb (eG (freezingGradient l R K γ i x)) = DW i bc := rfl
  simp only [heval]
  rw [add_sub_right_comm]
  congr 1
  rw [← hH]
  change (scale K m) • fderiv ℝ (g l (1 - γ)) (phi R j x) (fderiv ℝ (phi R j) x bc) -
      (scale K m) • fderiv ℝ (g l (1 - γ)) (phi R j x) bc =
    (scale K m) • fderiv ℝ (g l (1 - γ)) (phi R j x) ((fderiv ℝ (phi R j) x - ContinuousLinearMap.id ℝ Vec3) bc)
  rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, smul_sub]

/-- The derivative of the freezing correction vanishes wherever the gauge
does not exceed the cutoff, including its boundary. -/
theorem freezingGradient_eq_zero_of_rho_le_half {l m : ℕ} {R K γ : ℝ} (hR : 0 < R)
    (hK : 0 < K) (i : Fin m) {x : Vec3} (hx : ∀ j : Fin m, phi R j x ≠ 0)
    (hr : rho R K γ i x ≤ 1 / 2) : freezingGradient l R K γ i x = 0 := by
  have hm₀ : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hρ := (differentiableAt_rho (γ := γ) hR hc i (hx i)).hasFDerivAt
  let r := rho R K γ i x
  have hdz := (CellCutoff.contDiff_zeta.differentiable (by simp) r).hasDerivAt
  have hz0 : deriv zeta r = 0 := by
    have he : EqOn zeta (fun _ => (0 : ℝ)) (Iic (1 / 2)) := fun _ hz => CellCutoff.zeta_eq_zero hz
    rw [← hdz.differentiableAt.derivWithin (uniqueDiffOn_Iic (1 / 2) r hr),
      derivWithin_congr he (he hr)]
    change derivWithin (Function.const ℝ (0 : ℝ)) _ _ = 0
    rw [derivWithin_const]
    rfl
  rw [hz0] at hdz
  have hbg := (differentiableAt_piLp 2).mp
    (differentiableAt_background (l := l) (K := K) (γ := γ) hR i hx)
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro b
  let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => Sym3 l) j
  have hf : HasFDerivAt (e ∘ freezingMap l R K γ i) (0 : Vec3 →L[ℝ] Sym3 l) x := by
    have h := ((hdz.comp_hasFDerivAt x hρ).smul
      ((hbg j).hasFDerivAt.sub (hasFDerivAt_const (background l R K γ i (center m i) j) x))).neg
    have he := h.congr_of_eventuallyEq
      (show (e ∘ freezingMap l R K γ i) =ᶠ[𝓝 x] _ by exact .of_forall fun _ => rfl)
    simpa only [Function.comp_apply, CellCutoff.zeta_eq_zero hr, zero_smul,
      ContinuousLinearMap.zero_smulRight, add_zero, neg_zero] using he
  have hproj : HasFDerivAt (e ∘ freezingMap l R K γ i)
      (e.comp (fderiv ℝ (freezingMap l R K γ i) x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := PiLp 2 (fun _ : Fin m => Sym3 l)) x
      (e.hasFDerivAt (x := freezingMap l R K γ i x)) (differentiableAt_freezingMap hR hc i hx).hasFDerivAt
  change (e.comp (fderiv ℝ (freezingMap l R K γ i) x)) (EuclideanSpace.single b 1) = 0
  rw [← hproj.fderiv, hf.fderiv, zero_apply]

end FatSingularSets.FarConeRepresentation
