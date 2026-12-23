module

public import FatSingularSets.CellMap
public import FatSingularSets.CellNull
public import FatSingularSets.GaugeGeometry
public import FatSingularSets.MarkerComparison

@[expose] public section

/-!
# Differentiating the marker of the replacement cell

The marker identity (marker) for the map (defV), in its Euclidean block coordinates.
-/

open Filter Metric Set
open scoped BigOperators InnerProductSpace Topology

namespace FatSingularSets.MarkerDerivative

open CellCutoff (center chi eta transitionScale branchBasis)
open CellMap (phi scale rho V)
open CellQuadratic (ConeTarget MarkerBlocks MarkerTarget Target scalarBlocks scalarMatrix_apply)
open MarkerComparison (markerMatrix directionSquare_apply)
open ModelMap (Vec3)

private theorem deriv_eta_eq_zero {S r : ℝ} (hr : r ≤ 1 / 2) : deriv (eta S) r = 0 := by
  have hu := uniqueDiffOn_Iic (1 / 2 : ℝ) r hr
  have he : EqOn (eta S) (fun _ => (0 : ℝ)) (Iic (1 / 2)) :=
    fun _ h => CellCutoff.eta_eq_zero h
  rw [← ((CellCutoff.contDiff_eta S).differentiable (by simp) r).derivWithin hu,
    derivWithin_congr he (he hr)]
  change derivWithin (Function.const ℝ (0 : ℝ)) _ _ = 0
  rw [derivWithin_const]
  rfl

private theorem markerMatrix_eq_zero {S γ : ℝ} {p : Vec3} (hp : ‖p‖ ≤ 1 / 2) :
    markerMatrix S γ p = 0 := by
  by_cases hp₀ : p = 0
  · simp [hp₀]
  · simp [markerMatrix, hp₀, CellCutoff.eta_eq_zero hp, deriv_eta_eq_zero hp]

private theorem direction_radialGauge_eq {c γ : ℝ} (hc : 0 < c) {y : Vec3} (hy : y ≠ 0) :
    ‖radialGauge c γ y‖⁻¹ • radialGauge c γ y = ‖y‖⁻¹ • y := by
  have hnorm := norm_pos_iff.mpr hy
  have hc' : c * ‖y‖ ^ (-γ) ≠ 0 := by positivity
  rw [norm_radialGauge hc γ hy, radialGauge, smul_smul,
    show -1 - γ = -γ + (-1) by ring, Real.rpow_add hnorm, Real.rpow_neg_one,
    ← mul_assoc c, inv_mul_cancel_left₀ hc']

private noncomputable def markerVector {m : ℕ} (R K γ S : ℝ) (i : Fin m) (x : Vec3) : Vec3 :=
  eta S (rho R K γ i x) • (x - center m i)

private theorem markerVector_hasFDerivAt_of_inactive {m : ℕ} {R K γ S : ℝ}
    (hR : 0 < R) (hc : 0 < scale K m) (i : Fin m) {x : Vec3} (hx : phi R i x ≠ 0)
    (hr : rho R K γ i x ≤ 1 / 2) :
    HasFDerivAt (markerVector R K γ S i) (0 : Vec3 →L[ℝ] Vec3) x := by
  have hp := ((CellMap.contDiff_phi hR i).differentiable (by simp) x).hasFDerivAt
  have hg := (hasFDerivAt_radialGauge (scale K m) γ hx).comp x hp
  have hρ := (ModelMap.norm_rpow_hasFDerivAt 1 (radialGauge_ne_zero hc γ hx)).comp x hg
  simp only [Function.comp_def, Real.rpow_one] at hρ
  change HasFDerivAt (rho R K γ i) _ x at hρ
  have he := ((CellCutoff.contDiff_eta S).differentiable (by simp) (rho R K γ i x)).hasDerivAt
  rw [deriv_eta_eq_zero hr] at he
  have h := (he.comp_hasFDerivAt x hρ).smul
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (center m i) x))
  simp only [Function.comp_apply, CellCutoff.eta_eq_zero hr, zero_smul, zero_add,
    ContinuousLinearMap.zero_smulRight] at h
  exact h.congr_of_eventuallyEq (.of_forall fun _ => rfl)

private theorem markerVector_hasFDerivAt_of_active {m : ℕ} {R K γ S : ℝ}
    (hc : 0 < scale K m) (i : Fin m) {x : Vec3} (hx : phi R i x ≠ 0) (hR : ‖x‖ < R) :
    ∃ D : Vec3 →L[ℝ] Vec3, HasFDerivAt (markerVector R K γ S i) D x ∧
      ∀ a b : Fin 3, (D (EuclideanSpace.single b 1)) a =
        markerMatrix S γ (CellMap.gauge R K γ i x) (a, b) := by
  let y := x - center m i
  let c := scale K m
  have hφ (z : Vec3) (hz : ‖z‖ ≤ R) : phi R i z = z - center m i :=
    warpedTranslation_of_norm_le (lt_of_le_of_lt (norm_nonneg x) hR)
      (fun _ h => CellCutoff.chi_eq_one h.2) _ hz
  have hφx : phi R i x = y := hφ x hR.le
  have hy : y ≠ 0 := hφx ▸ hx
  have hn := norm_pos_iff.mpr hy
  have hshift : HasFDerivAt (fun z => z - center m i) (ContinuousLinearMap.id ℝ Vec3) x := by
    simpa only [sub_zero, Pi.sub_def, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (center m i) x)
  have hp : HasFDerivAt (fun z => c * ‖z - center m i‖ ^ (-γ))
      ((c * (-γ * ‖y‖ ^ (-γ - 2))) • innerSL ℝ y) x := by
    have h := ((ModelMap.norm_rpow_hasFDerivAt (-γ) hy).const_mul c).comp x hshift
    simpa only [ContinuousLinearMap.comp_id, smul_smul, Function.comp_def] using h
  have he := ((CellCutoff.contDiff_eta S).differentiable (by simp) (c * ‖y‖ ^ (-γ))).hasDerivAt
  have hd := (he.comp_hasFDerivAt x hp).smul hshift
  have hnbr : markerVector R K γ S i =ᶠ[𝓝 x]
      fun z => eta S (c * ‖z - center m i‖ ^ (-γ)) • (z - center m i) := by
    have hball : ∀ᶠ z : Vec3 in 𝓝 x, z ∈ ball (0 : Vec3) R :=
      isOpen_ball.eventually_mem (x := x) (by rwa [mem_ball, dist_zero_right])
    have hne : ∀ᶠ z : Vec3 in 𝓝 x, z ∈ ({center m i} : Set Vec3)ᶜ :=
      isClosed_singleton.isOpen_compl.eventually_mem (by simpa using sub_ne_zero.mp hy)
    filter_upwards [hball, hne] with z hz hz'
    have hzn : ‖z‖ ≤ R := (by simpa only [mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
    rw [markerVector, rho, CellMap.gauge, hφ z hzn,
      norm_radialGauge hc γ (sub_ne_zero.mpr hz')]
  refine ⟨_, hd.congr_of_eventuallyEq hnbr, ?_⟩
  intro a b
  have hg : CellMap.gauge R K γ i x = radialGauge c γ y := by rw [CellMap.gauge, hφx]
  rw [hg, markerMatrix, ite_eq_right (radialGauge_ne_zero hc γ hy), direction_radialGauge_eq hc hy,
    norm_radialGauge hc γ hy]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, scalarMatrix_apply,
    directionSquare_apply, PiLp.single_apply, Function.comp_apply]
  change eta S (c * ‖y‖ ^ (-γ)) * (if a = b then 1 else 0) +
      (deriv (eta S) (c * ‖y‖ ^ (-γ)) * ((c * (-γ * ‖y‖ ^ (-γ - 2))) * y b)) * y a =
    (if a = b then eta S (c * ‖y‖ ^ (-γ)) else 0) -
      (γ * (c * ‖y‖ ^ (-γ)) * deriv (eta S) (c * ‖y‖ ^ (-γ))) *
        ((‖y‖⁻¹ * y a) * (‖y‖⁻¹ * y b))
  have hpw : ‖y‖ ^ (-γ - 2) = ‖y‖ ^ (-γ) / ‖y‖ ^ (2 : ℕ) := by
    rw [Real.rpow_sub hn, Real.rpow_two]
  rw [hpw]
  split_ifs <;> field_simp [hn.ne'] <;> ring

private theorem markerVector_hasFDerivAt {m : ℕ} {R K γ S : ℝ}
    (hR : 0 < R) (hc : 0 < scale K m) (i : Fin m) {x : Vec3} (hx : phi R i x ≠ 0)
    (hregion : 1 / 2 < rho R K γ i x → ‖x‖ < R) :
    ∃ D : Vec3 →L[ℝ] Vec3, HasFDerivAt (markerVector R K γ S i) D x ∧
      ∀ a b : Fin 3, (D (EuclideanSpace.single b 1)) a =
        markerMatrix S γ (CellMap.gauge R K γ i x) (a, b) := by
  by_cases hr : rho R K γ i x ≤ 1 / 2
  · refine ⟨0, markerVector_hasFDerivAt_of_inactive hR hc i hx hr, ?_⟩
    intro a b
    rw [markerMatrix_eq_zero hr]
    rfl
  · exact markerVector_hasFDerivAt_of_active hc i hx (hregion (lt_of_not_ge hr))

private theorem contDiffAt_V_off_centers (l m : ℕ) {R K γ T ε μ : ℝ} (hR : 0 < R)
    (hK : 0 < K) (hT : 0 < T) (hε : 0 ≤ ε) {x : Vec3} (hx : ∀ i : Fin m, phi R i x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (V l m R K γ T ε μ) x := by
  let U := ⋂ i : Fin m, {z : Vec3 | phi R i z ≠ 0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_ne (x := (0 : Vec3))).preimage (CellMap.contDiff_phi hR i).continuous
  have hxU : x ∈ U := mem_iInter.mpr hx
  exact (CellMap.contDiffOn_V l m hR hK hT hε (s := U)
    (fun _ hz => mem_iInter.mp hz) x hxU).contDiffAt (hU.mem_nhds hxU)

private theorem proj_marker_V (l m : ℕ) (R K γ T ε μ : ℝ) (i : Fin m) (z : Vec3) :
    (V l m R K γ T ε μ z).snd i = μ • markerVector R K γ (transitionScale T ε) i z := by
  let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => Vec3) i
  change e (μ • ∑ j : Fin m, CellMap.markerSummand R K γ T ε j z) = _
  rw [map_smul, map_sum, Finset.sum_eq_single i]
  · rw [CellMap.markerSummand, map_smul]
    change μ • eta (transitionScale T ε) (rho R K γ i z) •
      (branchBasis i i • (z - center m i)) = _
    rw [CellCutoff.branchBasis_apply, ite_eq_left rfl, one_smul]
    rfl
  · intro j _ hji
    rw [CellMap.markerSummand, map_smul]
    change eta (transitionScale T ε) (rho R K γ j z) •
      (branchBasis j i • (z - center m j)) = 0
    rw [CellCutoff.branchBasis_apply, ite_eq_right hji.symm, zero_smul, smul_zero]
  · simp

private theorem mem_gauge_closedBall {m : ℕ} (hm : 2 ≤ m) {R K γ : ℝ}
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (i : Fin m)
    (hφ : Function.Injective (phi R i)) {x : Vec3} (hx : x ≠ center m i)
    (hr : 1 / 2 ≤ rho R K γ i x) :
    x ∈ closedBall (center m i) (((1 / 2 : ℝ) * K * Real.sqrt m) ^ (-1 / γ)) := by
  have hK₀ : 0 < K := by linarith only [hK]
  have hm₀ : 0 < m := by omega
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hφx := CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR]) i hφ hx
  have hrho : rho R K γ i x = 1 / (K * Real.sqrt m * ‖phi R i x‖ ^ γ) := by
    rw [rho, CellMap.gauge, norm_radialGauge hc γ hφx, Real.rpow_neg (norm_nonneg _), scale,
      ← mul_inv, one_div]
  have htrans (z : Vec3) (hz : z ∈ ball (0 : Vec3) 1) : phi R i z = z - center m i := by
    have hzn : ‖z‖ ≤ R := (by simpa only [mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le.trans hR
    exact warpedTranslation_of_norm_le (by linarith only [hR])
      (fun _ ht => CellCutoff.chi_eq_one ht.2) _ hzn
  let r := ((1 / 2 : ℝ) * K * Real.sqrt m) ^ (-1 / γ)
  have hball : x ∈ closedBall (center m i) r \ {center m i} := by
    rw [← gauge_superlevel_eq_punctured_closedBall hm i _ hφ htrans hK hγ hγ' le_rfl]
    exact ⟨hx, hrho ▸ hr⟩
  exact hball.1

/-- The derivative of the marker components of the actual cell map (marker),
with rows and columns packed into the carrier of (defQ). -/
theorem marker_derivative (l m : ℕ) (hm : 2 ≤ m) {R K γ T ε μ : ℝ} (hR : 1 ≤ R)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hT : 0 < T) (hε : 0 ≤ ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {x : Vec3}
    (hx : ∀ i : Fin m, x ≠ center m i) :
    (CellNull.pack (WithLp.toLp 2
      (fun b : Fin 3 => fderiv ℝ (V l m R K γ T ε μ) x (EuclideanSpace.single b 1)))).snd =
      (μ • WithLp.toLp 2 (fun i : Fin m => markerMatrix (transitionScale T ε) γ
        (CellMap.gauge R K γ i x)) : MarkerBlocks m) := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hm₀ : 0 < m := by omega
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hxφ (i : Fin m) := CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR]) i (hφ i) (hx i)
  have hV := ((contDiffAt_V_off_centers l m (γ := γ) (μ := μ) hR₀ hK₀ hT hε hxφ).differentiableAt
    (by simp)).hasFDerivAt
  apply PiLp.ext
  intro i
  apply PiLp.ext
  rintro ⟨a,b⟩
  let proj : Target l m →L[ℝ] Vec3 := (PiLp.proj 2 (fun _ : Fin m => Vec3) i).comp
    (WithLp.sndL 2 ℝ (ConeTarget l m) (MarkerTarget m))
  let dV : Vec3 →L[ℝ] Target l m := fderiv ℝ (V l m R K γ T ε μ) x
  have hproj : HasFDerivAt (proj ∘ V l m R K γ T ε μ) (proj.comp dV) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := WithLp 2 (ConeTarget l m × MarkerTarget m)) x
      (proj.hasFDerivAt (x := V l m R K γ T ε μ x)) hV
  obtain ⟨D, hD, hcols⟩ := markerVector_hasFDerivAt (S := transitionScale T ε) hR₀ hc i (hxφ i)
    (fun hr => by
      have hball := mem_gauge_closedBall hm hR hK hγ hγ' i (hφ i) (hx i) hr.le
      have hunit := center_closedBall_subset_unit i (gauge_radius_le hm hK hγ hγ'
        (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)) hball
      exact (by simpa only [mem_ball, dist_zero_right] using hunit : ‖x‖ < 1).trans_le hR)
  have hD' : HasFDerivAt (proj ∘ V l m R K γ T ε μ) (μ • D) x :=
    (hD.const_smul μ).congr_of_eventuallyEq (.of_forall (proj_marker_V l m R K γ T ε μ i))
  change ((proj.comp dV) (EuclideanSpace.single b 1)) a = _
  rw [← hproj.fderiv, hD'.fderiv, smul_apply, PiLp.smul_apply, hcols]
  rfl

/-- The marker component of (rotation). The marker of every other center
vanishes because the closed active balls are disjoint. -/
theorem marker_derivative_near_center (l m : ℕ) (hm : 2 ≤ m) {R K γ T ε μ : ℝ}
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hT : 0 < T) (hε : 0 ≤ ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {x : Vec3} (hx : ∀ i : Fin m, x ≠ center m i)
    (i : Fin m) (hr : 1 / 2 ≤ rho R K γ i x) :
    (CellNull.pack (WithLp.toLp 2
      (fun b : Fin 3 => fderiv ℝ (V l m R K γ T ε μ) x (EuclideanSpace.single b 1)))).snd =
      μ • scalarBlocks (branchBasis i) (markerMatrix (transitionScale T ε) γ
        (CellMap.gauge R K γ i x)) := by
  have hi := mem_gauge_closedBall hm hR hK hγ hγ' i (hφ i) (hx i) hr
  have hradius := gauge_radius_le hm hK hγ hγ' (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  have hj (j : Fin m) (hji : j ≠ i) : rho R K γ j x ≤ 1 / 2 := by
    by_contra! h
    have hball := mem_gauge_closedBall hm hR hK hγ hγ' j (hφ j) (hx j) h.le
    exact Set.disjoint_left.mp (center_closedBall_disjoint hji hradius hradius) hball hi
  rw [marker_derivative l m hm hR hK hγ hγ' hT hε hφ hx]
  congr 1
  apply PiLp.ext
  intro j
  change markerMatrix (transitionScale T ε) γ (CellMap.gauge R K γ j x) =
    branchBasis i j • markerMatrix (transitionScale T ε) γ (CellMap.gauge R K γ i x)
  by_cases hji : j = i
  · rw [hji, CellCutoff.branchBasis_apply, ite_eq_left rfl, one_smul]
  · rw [CellCutoff.branchBasis_apply, ite_eq_right hji, zero_smul, markerMatrix_eq_zero (hj j hji)]

end FatSingularSets.MarkerDerivative
