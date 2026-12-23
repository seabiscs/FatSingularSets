module

public import FatSingularSets.FarConeRepresentation
public import FatSingularSets.WarpDerivativeBounds

@[expose] public section

/-!
# Uniform background derivatives in the active balls

The estimates (background2) for the frozen-background map.
-/

open Set Filter Metric
open scoped InnerProductSpace BigOperators Topology

namespace FatSingularSets.BackgroundBounds

open CellCutoff (center chi branchBasis)
open CellMap (phi scale component background)
open CellQuadratic (ConeBlocks)
open ModelMap (Vec3 Sym3 g H)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (ConePairing.GradientSpace l) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => Sym3 l)

noncomputable local instance (l m : ℕ) : NormedSpace ℝ (ConeBlocks l m) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ConePairing.GradientSpace l)

noncomputable local instance (l m : ℕ) : NormedSpace ℝ (CellQuadratic.ConeTarget l m) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => Sym3 l)

noncomputable local instance (l m : ℕ) : NormedSpace ℝ (Vec3 →L[ℝ] ConeBlocks l m) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- The outer radius of the cutoff ball around one center, `r(1/2)`. -/
noncomputable def activeRadius (m : ℕ) (K γ : ℝ) : ℝ :=
  (((1 / 2 : ℝ) * K * Real.sqrt m) ^ (-1 / γ))

/-- The actual derivative of the background, packed by branches. -/
noncomputable def backgroundGradient (l : ℕ) {m : ℕ} (R K γ : ℝ) (i : Fin m) (x : Vec3) : ConeBlocks l m :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun b : Fin 3 =>
    fderiv ℝ (background l R K γ i) x (EuclideanSpace.single b 1) j

private noncomputable def localGradient (l : ℕ) {m : ℕ} (K γ : ℝ) (i : Fin m) (x : Vec3) : ConeBlocks l m :=
  WithLp.toLp 2 fun j => if j = i then 0 else
    H l (1 - γ) (radialGauge (scale K m) γ (x - center m j))

private theorem hasFDerivAt_phi_translation {m : ℕ} (i : Fin m) {R : ℝ} {x : Vec3}
    (hx : ‖x‖ < R) : HasFDerivAt (phi R i) (ContinuousLinearMap.id ℝ Vec3) x := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  have hs : HasFDerivAt (fun z => z - center m i) (ContinuousLinearMap.id ℝ Vec3) x := by
    simpa only [sub_zero, Pi.sub_def, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (center m i) x)
  refine hs.congr_of_eventuallyEq ?_
  have he := continuous_norm.continuousAt (x := x) (Iio_mem_nhds hx)
  filter_upwards [he] with z hz
  exact warpedTranslation_of_norm_le hR (fun _ ht => CellCutoff.chi_eq_one ht.2) _ (mem_Iio.mp hz).le

private theorem hasFDerivAt_background_coord {m l : ℕ} {R K γ : ℝ} (i j : Fin m) {x : Vec3}
    (hRx : ‖x‖ < R) (hx : ∀ k : Fin m, k ≠ i → x ≠ center m k) :
    HasFDerivAt (fun z => background l R K γ i z j)
      (if j = i then 0 else scale K m • fderiv ℝ (g l (1 - γ)) (x - center m j)) x := by
  have hform (z : Vec3) : background l R K γ i z j = if j = i then 0 else component l R K γ j z := by
    let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => Sym3 l) j
    change e (∑ k ∈ Finset.univ.erase i,
      CellQuadratic.scalarBlocks (branchBasis k) (component l R K γ k z)) = _
    rw [map_sum]
    have he (k : Fin m) : e (CellQuadratic.scalarBlocks (branchBasis k) (component l R K γ k z)) =
        (if j = k then 1 else 0 : ℝ) • component l R K γ k z := by
      change branchBasis k j • component l R K γ k z = _
      rw [CellCutoff.branchBasis_apply]
    simp only [he]
    by_cases hj : j = i
    · rw [ite_eq_left hj]
      subst j
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm, zero_smul]
    · rw [ite_eq_right hj, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        rw [ite_eq_right hkj.symm, zero_smul]
      · simp [hj]
  by_cases hj : j = i
  · simp only [ite_eq_left hj]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : Sym3 l) x).congr_of_eventuallyEq
      (.of_forall fun z => (hform z).trans (ite_eq_left hj))
  · simp only [ite_eq_right hj]
    have hφ := hasFDerivAt_phi_translation j hRx
    have hR := (norm_nonneg x).trans_lt hRx
    have hφx : phi R j x = x - center m j :=
      warpedTranslation_of_norm_le hR (fun _ ht => CellCutoff.chi_eq_one ht.2) _ hRx.le
    have hne : phi R j x ≠ 0 := by rw [hφx]; exact sub_ne_zero.mpr (hx j hj)
    have h := hasFDerivAt_warped_model l (γ := γ) (scale K m) hφ hne
    rw [hφx, ContinuousLinearMap.comp_id] at h
    exact h.congr_of_eventuallyEq (.of_forall fun z => (hform z).trans (ite_eq_right hj))

private theorem backgroundGradient_eq_local {l m : ℕ} (i : Fin m) {R K γ : ℝ}
    (hc : 0 < scale K m) (hγ' : γ < 1 / 2) {x : Vec3} (hRx : ‖x‖ < R)
    (hx : ∀ j : Fin m, j ≠ i → x ≠ center m j) :
    backgroundGradient l R K γ i x = localGradient l K γ i x := by
  have hBG : DifferentiableAt ℝ (background l R K γ i) x := (differentiableAt_piLp 2).mpr
    fun j => (hasFDerivAt_background_coord (l := l) (K := K) (γ := γ) i j hRx hx).differentiableAt
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro b
  let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => Sym3 l) j
  have hproj : HasFDerivAt (fun z => background l R K γ i z j)
      (e.comp (fderiv ℝ (background l R K γ i) x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := PiLp 2 (fun _ : Fin m => Sym3 l)) x
      (e.hasFDerivAt (x := background l R K γ i x)) hBG.hasFDerivAt
  have hD := (hasFDerivAt_background_coord (l := l) (K := K) (γ := γ) i j hRx hx).fderiv
  change (e.comp (fderiv ℝ (background l R K γ i) x)) (EuclideanSpace.single b 1) =
    (if j = i then 0 else H l (1 - γ) (radialGauge (scale K m) γ (x - center m j))) b
  rw [← hproj.fderiv, hD]
  by_cases hj : j = i
  · rw [ite_eq_left hj, ite_eq_left hj]
    rfl
  · rw [ite_eq_right hj, ite_eq_right hj]
    exact congrArg (fun G : ConePairing.GradientSpace l => G b)
      (scaled_gradient_eq_H_radialGauge l hc hγ' (sub_ne_zero.mpr (hx j hj)))

private theorem norm_fderiv_radialGauge_le {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ)
    {y : Vec3} (hy : y ≠ 0) :
    ‖fderiv ℝ (radialGauge c γ) y‖ ≤ (2 + γ) * (‖radialGauge c γ y‖ / ‖y‖) := by
  have hy₀ := norm_pos_iff.mpr hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fderiv_radialGauge_apply hc hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : ‖((1 + γ) * ⟪y, v⟫_ℝ / ‖y‖ ^ 2) • y‖ ≤ (1 + γ) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖y‖), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 + γ)]
    calc
      _ ≤ ((1 + γ) * (‖y‖ * ‖v‖) / ‖y‖ ^ 2) * ‖y‖ := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (by positivity)) (sq_nonneg _)) hy₀.le
      _ = _ := by field_simp [hy₀.ne']
  have hbound := (norm_sub_le v (((1 + γ) * ⟪y, v⟫_ℝ / ‖y‖ ^ 2) • y)).trans
    (add_le_add (le_refl _) h)
  calc
    _ ≤ (‖radialGauge c γ y‖ / ‖y‖) * (‖v‖ + (1 + γ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

private theorem localGradient_coord_hasFDerivAt {m l : ℕ} (i j : Fin m) (hij : j ≠ i)
    {K γ L : ℝ} (hc : 0 < scale K m) (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    (hH : ∀ p : Vec3, p ≠ 0 → ‖fderiv ℝ (H l (1 - γ)) p‖ ≤ L)
    {x : Vec3} (hx : x ≠ center m j) : ∃ D : Vec3 →L[ℝ] ConePairing.GradientSpace l,
    HasFDerivAt (fun z => localGradient l K γ i z j) D x ∧
      ‖D‖ ≤ L * (2 + γ) * (‖radialGauge (scale K m) γ (x - center m j)‖ / ‖x - center m j‖) := by
  let y := x - center m j
  let p := radialGauge (scale K m) γ y
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have hp : p ≠ 0 := radialGauge_ne_zero hc γ hy
  have hs : HasFDerivAt (fun z => z - center m j) (ContinuousLinearMap.id ℝ Vec3) x := by
    simpa only [sub_zero, Pi.sub_def, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (center m j) x)
  have hpD := ((hasFDerivAt_radialGauge (scale K m) γ hy).comp x hs)
  rw [ContinuousLinearMap.comp_id, ← (hasFDerivAt_radialGauge (scale K m) γ hy).fderiv] at hpD
  have hHd := ((ModelMap.contDiffOn_H l (1 - γ) (n := 1)).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show p ∈ ({0} : Set Vec3)ᶜ from hp))).differentiableAt one_ne_zero
  have hcomp := hHd.hasFDerivAt.comp x hpD
  refine ⟨_, hcomp.congr_of_eventuallyEq (.of_forall fun _ => ?_), ?_⟩
  · simp only [localGradient, PiLp.toLp_apply, ite_eq_right hij, Function.comp_apply]
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hH p hp) (norm_fderiv_radialGauge_le hc hγ hy) (norm_nonneg _) hL).trans_eq (by ring))

private theorem sum_radius_gauges_sq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) {K γ : ℝ}
    (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) {x : Vec3}
    (hx : x ∈ closedBall (center m i) (activeRadius m K γ))
    (hxne : ∀ j : Fin m, j ≠ i → x ≠ center m j) :
    (∑ j : Fin m, if j = i then 0 else ‖radialGauge (scale K m) γ (x - center m j)‖ ^ 2) ≤
      (Real.sqrt (8 / (1 - 2 * γ)) / K) ^ 2 := by
  have hK₀ : 0 < K := by linarith only [hK]
  have hm₀ : 0 < m := by omega
  have hm₀' : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hrad := gauge_radius_le hm hK hγ hγ' (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl)
  have hsep := (gauge_separation i hγ hγ' (Or.inl (closedBall_subset_closedBall hrad hx))).2
  have he (j : Fin m) (hji : j ≠ i) : ‖radialGauge (scale K m) γ (x - center m j)‖ ^ 2 =
      (scale K m) ^ 2 * (1 / dist x (center m j) ^ (2 * γ)) := by
    rw [norm_radialGauge hc γ (sub_ne_zero.mpr (hxne j hji)), mul_pow,
      ← Real.rpow_two (‖x - center m j‖ ^ (-γ)), ← Real.rpow_mul (norm_nonneg _),
      show -γ * (2 : ℝ) = -(2 * γ) by ring, Real.rpow_neg (norm_nonneg _), ← dist_eq_norm, one_div]
  have hsum : (∑ j : Fin m, if j = i then 0 else ‖radialGauge (scale K m) γ (x - center m j)‖ ^ 2) =
      (scale K m) ^ 2 * (∑ j ∈ Finset.univ.erase i, 1 / dist x (center m j) ^ (2 * γ)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left rfl, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), he j (Finset.ne_of_mem_erase hj)]
  have hden : 0 ≤ 1 - 2 * γ := by linarith only [hγ']
  rw [hsum, div_pow, Real.sq_sqrt (div_nonneg (by norm_num) hden)]
  have hscale : (scale K m) ^ 2 = (K ^ 2)⁻¹ * (1 / (m : ℝ)) := by
    rw [scale, mul_inv, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hm₀'.le, one_div]
  rw [hscale, mul_assoc, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hsep (inv_nonneg.mpr (sq_nonneg K))).trans_eq (mul_comm _ _)

/-- The first derivative bound and its radius-weighted second-derivative
bound (background2), for the actual background at the actual cutoff radius. -/
theorem background_derivative_bounds {l : ℕ} (hl : 1 ≤ l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {m : ℕ}, 2 ≤ m → ∀ {R K : ℝ}, 1 ≤ R → 8 ≤ K → ∀ (i : Fin m) {x : Vec3},
      x ∈ closedBall (center m i) (activeRadius m K γ) →
      ‖backgroundGradient l R K γ i x‖ +
        ‖x - center m i‖ * ‖fderiv ℝ (backgroundGradient l R K γ i) x‖ ≤ C / K := by
  obtain ⟨L, hL, hLip, hH⟩ := ModelMap.H_lipschitz_and_derivative_bound hl (1 - γ)
  let A := Real.sqrt (8 / (1 - 2 * γ))
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨(L + L * (2 + γ)) * A, by positivity, ?_⟩
  intro m hm R K hR hK i x hx
  have hK₀ : 0 < K := by linarith only [hK]
  have hm₀ : 0 < m := by omega
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  let r := activeRadius m K γ
  have hd : ‖x - center m i‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
  have hrad : r ≤ 1 / (16 * m : ℝ) := gauge_radius_le hm hK hγ hγ' (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl)
  have hxR : ‖x‖ < R := (by
    simpa only [mem_ball, dist_zero_right] using center_closedBall_subset_unit i hrad hx : ‖x‖ < 1).trans_le hR
  have hdist (j : Fin m) (hji : j ≠ i) : r < ‖x - center m j‖ := by
    by_contra! h
    have hj : x ∈ closedBall (center m j) r := by rwa [mem_closedBall, dist_eq_norm]
    exact Set.disjoint_left.mp (center_closedBall_disjoint hji hrad hrad) hj hx
  have hxne (j : Fin m) (hji : j ≠ i) : x ≠ center m j := by
    apply sub_ne_zero.mp
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (hd.trans_lt (hdist j hji)))
  have hnear : backgroundGradient l R K γ i =ᶠ[𝓝 x] localGradient l K γ i := by
    have hball := continuous_norm.continuousAt (x := x) (Iio_mem_nhds hxR)
    let U := ⋂ j : Fin m, if j = i then Set.univ else {z : Vec3 | z ≠ center m j}
    have hU : IsOpen U := isOpen_iInter_of_finite fun j => by
      split_ifs
      · exact isOpen_univ
      · exact isOpen_ne
    have hxU : x ∈ U := by
      refine mem_iInter.mpr fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      · rw [ite_eq_right hj]
        exact hxne j hj
    filter_upwards [hball, hU.eventually_mem hxU] with z hz hzU
    exact backgroundGradient_eq_local i hc hγ' (mem_Iio.mp hz) fun j hj => by
      have h := mem_iInter.mp hzU j
      rw [ite_eq_right hj] at h
      exact h
  rw [hnear.eq_of_nhds, hnear.fderiv_eq]
  let B := localGradient l K γ i
  let G := fun j : Fin m => if j = i then 0 else ‖radialGauge (scale K m) γ (x - center m j)‖ ^ 2
  have hG : ∑ j : Fin m, G j ≤ (A / K) ^ 2 := sum_radius_gauges_sq hm i hK hγ hγ' hx hxne
  have hB : ‖B x‖ ≤ L * (A / K) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow]
    calc
      _ ≤ ∑ j : Fin m, L ^ 2 * G j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · simp [B, localGradient, G, hj]
        · dsimp only [G, B, localGradient, PiLp.toLp_apply]
          rw [ite_eq_right hj, ite_eq_right hj, ← mul_pow]
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          simpa only [ModelMap.H_zero, sub_zero] using hLip (radialGauge (scale K m) γ (x - center m j)) 0
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hG (sq_nonneg _)
  have hD (j : Fin m) : ∃ D : Vec3 →L[ℝ] ConePairing.GradientSpace l,
      HasFDerivAt (fun z => B z j) D x ∧
      ∀ v, ‖x - center m i‖ * ‖D v‖ ≤ L * (2 + γ) * Real.sqrt (G j) * ‖v‖ := by
    by_cases hj : j = i
    · refine ⟨0, (hasFDerivAt_const (𝕜 := ℝ) (0 : ConePairing.GradientSpace l) x).congr_of_eventuallyEq
        (.of_forall fun z => by simp [B, localGradient, hj]), ?_⟩
      simp [G, hj]
    · obtain ⟨D, hDd, hDn⟩ := localGradient_coord_hasFDerivAt i j hj hc hγ.le hL₀ hH (hxne j hj)
      refine ⟨D, hDd, fun v => ?_⟩
      have hj₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hxne j hj))
      calc
        _ ≤ ‖x - center m j‖ * (L * (2 + γ) * (‖radialGauge (scale K m) γ (x - center m j)‖ / ‖x - center m j‖) * ‖v‖) :=
          mul_le_mul (hd.trans (hdist j hj).le) ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hDn (norm_nonneg _)))
            (norm_nonneg _) hj₀.le
        _ = _ := by
          simp only [G, ite_eq_right hj, Real.sqrt_sq (norm_nonneg _)]
          field_simp [hj₀.ne']
  have hBd : DifferentiableAt ℝ B x := (differentiableAt_piLp 2).mpr fun j =>
    let ⟨_, h, _⟩ := hD j; h.differentiableAt
  have hDB : ‖x - center m i‖ * ‖fderiv ℝ B x‖ ≤ L * (2 + γ) * (A / K) := by
    have ho : ‖‖x - center m i‖ • fderiv ℝ B x‖ ≤ L * (2 + γ) * (A / K) := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ (fderiv ℝ B x v), Finset.mul_sum]
      calc
        _ ≤ ∑ j : Fin m, (L * (2 + γ) * Real.sqrt (G j) * ‖v‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← mul_pow]
          obtain ⟨D, hdD, hDb⟩ := hD j
          let e := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ConePairing.GradientSpace l) j
          have hproj : HasFDerivAt (fun z => B z j) (e.comp (fderiv ℝ B x)) x :=
            HasFDerivAt.comp (F := PiLp 2 (fun _ : Fin m => ConePairing.GradientSpace l)) x
              (e.hasFDerivAt (x := B x)) hBd.hasFDerivAt
          have hEq : e.comp (fderiv ℝ B x) = D := hproj.fderiv.symm.trans hdD.fderiv
          change (‖x - center m i‖ * ‖(e.comp (fderiv ℝ B x)) v‖) ^ 2 ≤ _
          rw [hEq]
          exact pow_le_pow_left₀ (by positivity) (hDb v) 2
        _ = (L * (2 + γ) * ‖v‖) ^ 2 * (∑ j : Fin m, G j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : 0 ≤ G j := by dsimp only [G]; split_ifs <;> positivity
          rw [show L * (2 + γ) * Real.sqrt (G j) * ‖v‖ = (L * (2 + γ) * ‖v‖) * Real.sqrt (G j) by ring,
            mul_pow, Real.sq_sqrt hj]
        _ ≤ _ := by
          calc
            _ ≤ (L * (2 + γ) * ‖v‖) ^ 2 * (A / K) ^ 2 := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
            _ = _ := by ring
    let d := ‖x - center m i‖
    have hd₀ : 0 ≤ d := norm_nonneg _
    rcases hd₀.eq_or_lt with hh | hh
    · change d * ‖fderiv ℝ B x‖ ≤ _
      rw [← hh, zero_mul]
      positivity
    · have h := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_smul_le d⁻¹ (d • fderiv ℝ B x)) hd₀
      have heq : d⁻¹ • (d • fderiv ℝ B x) = fderiv ℝ B x := by
        apply ContinuousLinearMap.ext
        intro v
        rw [smul_apply, smul_apply, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
      rw [heq, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hh), ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at h
      exact h.trans ho
  exact (add_le_add hB hDB).trans_eq (by ring)

/-- The background and its packed derivative are differentiable at every
point of the closed active ball, including its center. -/
theorem differentiableAt_background_and_gradient {l m : ℕ} (hl : 1 ≤ l) (hm : 2 ≤ m)
    {R K γ : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (i : Fin m) {x : Vec3} (hx : x ∈ closedBall (center m i) (activeRadius m K γ)) :
    DifferentiableAt ℝ (background l R K γ i) x ∧ DifferentiableAt ℝ (backgroundGradient l R K γ i) x := by
  have hK₀ : 0 < K := by linarith only [hK]
  have hm₀ : 0 < m := by omega
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hrad := gauge_radius_le hm hK hγ hγ' (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl)
  have hxR : ‖x‖ < R := (by
    simpa only [mem_ball, dist_zero_right] using center_closedBall_subset_unit i hrad hx : ‖x‖ < 1).trans_le hR
  have hxne (j : Fin m) (hji : j ≠ i) : x ≠ center m j := by
    intro heq
    have hj : x ∈ closedBall (center m j) (activeRadius m K γ) := by
      rw [heq]
      exact mem_closedBall_self (Real.rpow_nonneg (by positivity) _)
    exact Set.disjoint_left.mp (center_closedBall_disjoint hji hrad hrad) hj hx
  constructor
  · exact (differentiableAt_piLp 2).mpr fun j =>
      (hasFDerivAt_background_coord (l := l) (K := K) (γ := γ) i j hxR hxne).differentiableAt
  · have hnear : backgroundGradient l R K γ i =ᶠ[𝓝 x] localGradient l K γ i := by
      have hball := continuous_norm.continuousAt (x := x) (Iio_mem_nhds hxR)
      let U := ⋂ j : Fin m, if j = i then Set.univ else {z : Vec3 | z ≠ center m j}
      have hU : IsOpen U := isOpen_iInter_of_finite fun j => by
        split_ifs
        · exact isOpen_univ
        · exact isOpen_ne
      have hxU : x ∈ U := by
        refine mem_iInter.mpr fun j => ?_
        by_cases hj : j = i
        · simp [hj]
        · rw [ite_eq_right hj]
          exact hxne j hj
      filter_upwards [hball, hU.eventually_mem hxU] with z hz hzU
      exact backgroundGradient_eq_local i hc hγ' (mem_Iio.mp hz) fun j hj => by
        have h := mem_iInter.mp hzU j
        rw [ite_eq_right hj] at h
        exact h
    obtain ⟨L, hL, _, hH⟩ := ModelMap.H_lipschitz_and_derivative_bound hl (1 - γ)
    refine ((differentiableAt_piLp 2).mpr fun j => ?_).congr_of_eventuallyEq hnear
    by_cases hj : j = i
    · exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ConePairing.GradientSpace l) x).differentiableAt.congr_of_eventuallyEq
        (.of_forall fun z => by simp [localGradient, hj])
    · obtain ⟨_, hd, _⟩ := localGradient_coord_hasFDerivAt i j hj hc hγ.le
        (zero_le_one.trans hL) hH (hxne j hj)
      exact hd.differentiableAt

private theorem norm_fderiv_background_le {l m : ℕ} {R K γ : ℝ} (i : Fin m) (x : Vec3) :
    ‖fderiv ℝ (background l R K γ i) x‖ ≤ 3 * ‖backgroundGradient l R K γ i x‖ := by
  let D := fderiv ℝ (background l R K γ i) x
  let G := backgroundGradient l R K γ i x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg G))
  intro v
  have hdecomp : (∑ b : Fin 3, v b • EuclideanSpace.single b 1) = v := by
    apply PiLp.ext
    intro j
    change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j) (∑ i : Fin 3, v i • EuclideanSpace.single i 1) = v j
    simp only [map_sum, map_smul, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  have hcol (b : Fin 3) : ‖D (EuclideanSpace.single b 1)‖ ≤ ‖G‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2 _ (D (EuclideanSpace.single b 1)), PiLp.norm_sq_eq_of_L2 _ G]
    refine Finset.sum_le_sum fun j _ => ?_
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact PiLp.norm_apply_le (p := 2) (G j) b
  calc
    ‖D v‖ = ‖∑ b : Fin 3, v b • D (EuclideanSpace.single b 1)‖ := by
      conv_lhs => rw [← hdecomp, map_sum]
      simp only [map_smul]
    _ ≤ ∑ b : Fin 3, ‖v b • D (EuclideanSpace.single b 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, ‖v‖ * ‖G‖ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le (p := 2) v b) (hcol b) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

/-- The joint background bounds used when differentiating the freezing map.
The operator norm of `DΓᵢ` and its value difference are included alongside
the radius-weighted bound on `D(DΓᵢ)` in packed coordinates. -/
theorem background_value_and_derivative_bounds {l : ℕ} (hl : 1 ≤ l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {m : ℕ}, 2 ≤ m → ∀ {R K : ℝ}, 1 ≤ R → 8 ≤ K → ∀ (i : Fin m) {x : Vec3},
      x ∈ closedBall (center m i) (activeRadius m K γ) →
      ‖backgroundGradient l R K γ i x‖ ≤ C / K ∧
      ‖fderiv ℝ (background l R K γ i) x‖ ≤ C / K ∧
      ‖x - center m i‖ * ‖fderiv ℝ (backgroundGradient l R K γ i) x‖ ≤ C / K ∧
      ‖background l R K γ i x - background l R K γ i (center m i)‖ ≤ (C / K) * ‖x - center m i‖ := by
  obtain ⟨C, hC, h⟩ := background_derivative_bounds hl hγ hγ'
  refine ⟨3 * C, by positivity, ?_⟩
  intro m hm R K hR hK i x hx
  have hK₀ : 0 < K := by linarith only [hK]
  have hthree : C / K ≤ 3 * C / K := div_le_div_of_nonneg_right (by linarith only [hC]) hK₀.le
  have hgrad (z : Vec3) (hz : z ∈ closedBall (center m i) (activeRadius m K γ)) :
      ‖backgroundGradient l R K γ i z‖ ≤ C / K :=
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg (z - center m i))
      (norm_nonneg (fderiv ℝ (backgroundGradient l R K γ i) z)))).trans (h hm hR hK i hz)
  have hD (z : Vec3) (hz : z ∈ closedBall (center m i) (activeRadius m K γ)) :
      ‖fderiv ℝ (background l R K γ i) z‖ ≤ 3 * C / K :=
    (norm_fderiv_background_le i z).trans ((mul_le_mul_of_nonneg_left (hgrad z hz) (by norm_num)).trans_eq (by ring))
  have hDD := (le_add_of_nonneg_left (norm_nonneg (backgroundGradient l R K γ i x))).trans (h hm hR hK i hx)
  have hc : center m i ∈ closedBall (center m i) (activeRadius m K γ) :=
    mem_closedBall_self (Real.rpow_nonneg (by positivity) _)
  refine ⟨(hgrad x hx).trans hthree, hD x hx, hDD.trans hthree, ?_⟩
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (differentiableAt_background_and_gradient hl hm hR hK hγ hγ' i hz).1) hD hc hx

end FatSingularSets.BackgroundBounds
