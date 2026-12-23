module

public import FatSingularSets.FarConeRepresentation
public import FatSingularSets.WarpDerivativeBounds
public import FatSingularSets.InverseGaugeDerivative

@[expose] public section

/-!
# The warp error as a function of its gauge

The estimate (lipE) for the actual warped-translation contribution to (repr).
-/

open Set Filter Metric
open scoped InnerProductSpace BigOperators NNReal Topology

namespace FatSingularSets.GaugeWarpError

open CellCutoff (center chi)
open CellMap (phi scale)
open ModelMap (Vec3 Sym3 H g)
open FarConeRepresentation (warpCorrection)
open InverseGaugeDerivative (inverseGauge norm_fderiv_inverseGauge_le)

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (ConePairing.GradientSpace l) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => Sym3 l)

noncomputable local instance (l : ℕ) : NormedAddCommGroup ((Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ ((Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable def gradientOperator (l : ℕ) :
    ConePairing.GradientSpace l →L[ℝ] (Vec3 →L[ℝ] Sym3 l) :=
  ∑ b : Fin 3, (ContinuousLinearMap.smulRightL ℝ Vec3 (Sym3 l)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) b)).comp
        (PiLp.proj 2 (fun _ : Fin 3 => Sym3 l) b)

private theorem gradientOperator_columns (l : ℕ) (D : Vec3 →L[ℝ] Sym3 l) :
    gradientOperator l (WithLp.toLp 2 (fun b : Fin 3 => D (EuclideanSpace.single b 1))) = D := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [gradientOperator, sum_apply, ContinuousLinearMap.comp_apply]
  change (∑ i : Fin 3, v i • D (EuclideanSpace.single i 1)) = D v
  simp only [← map_smul D, ← map_sum D]
  congr 1
  apply PiLp.ext
  intro j
  change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j) (∑ i : Fin 3, v i • EuclideanSpace.single i 1) = v j
  simp only [map_sum, map_smul, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

private theorem norm_columns_le (l : ℕ) (D : Vec3 →L[ℝ] Sym3 l) :
    ‖(WithLp.toLp 2 (fun b : Fin 3 => D (EuclideanSpace.single b 1)) : ConePairing.GradientSpace l)‖ ≤ 2 * ‖D‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  calc
    _ ≤ ∑ _ : Fin 3, ‖D‖ ^ 2 := by
      refine Finset.sum_le_sum fun b _ => ?_
      have h := D.le_opNorm (EuclideanSpace.single b (1 : ℝ))
      rw [PiLp.norm_single, norm_one, mul_one] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      nlinarith only [sq_nonneg ‖D‖]

private theorem fderiv_phi_eq_id_exterior {m : ℕ} (i : Fin m) {R : ℝ} (hR : 0 < R)
    {x : Vec3} (hx : 2 * R < ‖x‖) : fderiv ℝ (phi R i) x = ContinuousLinearMap.id ℝ Vec3 := by
  have he : phi R i =ᶠ[𝓝 x] id := by
    have hb := continuous_norm.continuousAt (x := x) (Ioi_mem_nhds hx)
    filter_upwards [hb] with z hz
    exact warpedTranslation_of_le_norm hR (fun _ ht => CellCutoff.chi_eq_zero ht) _ (mem_Ioi.mp hz).le
  rw [he.fderiv_eq, fderiv_id]

private theorem norm_warp_le {m : ℕ} (i : Fin m) {R : ℝ} (hR : 1 ≤ R) {x : Vec3}
    (hx : ‖x‖ ≤ 2 * R) : ‖phi R i x‖ ≤ 3 * R := by
  have h := (norm_warpedTranslation_bounds (by linarith only [hR])
    (fun t _ => CellCutoff.chi_mem_Icc t) (center m i) x).2
  change ‖phi R i x‖ ≤ ‖x‖ + ‖center m i‖ at h
  linarith only [h, hx, hR, CellCutoff.norm_center_le i]

private theorem inverseGauge_left {m : ℕ} (i : Fin m) {R K γ : ℝ}
    {e : Vec3 ≃ Vec3} (he : ∀ x, e x = phi R i x) (hc : 0 < scale K m) (hγ : 0 < γ)
    {x : Vec3} (hx : phi R i x ≠ 0) :
    inverseGauge (scale K m) γ e (CellMap.gauge R K γ i x) = x := by
  rw [CellMap.gauge, inverseGauge, radialGauge_inverse_left hc hγ hx, ← he, e.symm_apply_apply]

private noncomputable def warpOperatorInGauge (l : ℕ) {m : ℕ} (i : Fin m) (R K γ : ℝ)
    (e : Vec3 ≃ Vec3) (p : Vec3) : Vec3 →L[ℝ] Sym3 l :=
  if p = 0 then 0 else (gradientOperator l (H l (1 - γ) p)).comp
    (fderiv ℝ (phi R i) (inverseGauge (scale K m) γ e p) - ContinuousLinearMap.id ℝ Vec3)

private theorem warpOperatorInGauge_apply_gauge (l : ℕ) {m : ℕ} (i : Fin m)
    {R K γ : ℝ} {e : Vec3 ≃ Vec3} (he : ∀ x, e x = phi R i x)
    (hc : 0 < scale K m) (hγ : 0 < γ) (hγ' : γ < 1 / 2) {x : Vec3} (hx : phi R i x ≠ 0) :
    (WithLp.toLp 2 (fun b : Fin 3 => warpOperatorInGauge l i R K γ e (CellMap.gauge R K γ i x)
        (EuclideanSpace.single b 1)) : ConePairing.GradientSpace l) = warpCorrection l R K γ i x := by
  have hp : CellMap.gauge R K γ i x ≠ 0 := radialGauge_ne_zero hc γ hx
  rw [warpOperatorInGauge, ite_eq_right hp, inverseGauge_left i he hc hγ hx]
  have h := scaled_gradient_eq_H_radialGauge l hc hγ' hx
  change (WithLp.toLp 2 (fun b : Fin 3 => (scale K m • fderiv ℝ (g l (1 - γ)) (phi R i x))
    (EuclideanSpace.single b 1)) : ConePairing.GradientSpace l) = H l (1 - γ) (CellMap.gauge R K γ i x) at h
  rw [← h, gradientOperator_columns]
  rfl

private theorem inverseGauge_far_of_small {m : ℕ} (i : Fin m) {R K γ : ℝ} (hR : 1 ≤ R)
    (hc : 0 < scale K m) (hγ : 0 < γ) {e : Vec3 ≃ Vec3} (he : ∀ x, e x = phi R i x)
    {p : Vec3} (hp : p ≠ 0) (hsmall : ‖p‖ < scale K m * (3 * R) ^ (-γ)) :
    2 * R < ‖inverseGauge (scale K m) γ e p‖ := by
  let x := inverseGauge (scale K m) γ e p
  by_contra! h
  have hr : 0 < scale K m ^ γ⁻¹ := by positivity
  have hφ : phi R i x = radialGauge (scale K m ^ γ⁻¹) γ⁻¹ p := by
    rw [← he, show x = inverseGauge (scale K m) γ e p from rfl, inverseGauge, e.apply_symm_apply]
  have hn : 0 < ‖phi R i x‖ := norm_pos_iff.mpr (hφ ▸ radialGauge_ne_zero hr _ hp)
  have hg : radialGauge (scale K m) γ (phi R i x) = p := by
    rw [hφ, radialGauge_inverse_right hc hγ hp]
  have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn (norm_warp_le i hR h)
    (neg_nonpos.mpr hγ.le)) hc.le
  rw [← hg, norm_radialGauge hc γ (norm_pos_iff.mp hn)] at hsmall
  exact hsmall.not_ge hle

private theorem hasFDerivAt_compOperators {l : ℕ} {p : Vec3}
    {F : Vec3 → (Vec3 →L[ℝ] Sym3 l)} {A : Vec3 → (Vec3 →L[ℝ] Vec3)}
    {DF : Vec3 →L[ℝ] (Vec3 →L[ℝ] Sym3 l)} {DA : Vec3 →L[ℝ] (Vec3 →L[ℝ] Vec3)}
    (hF : HasFDerivAt F DF p) (hA : HasFDerivAt A DA p) :
    ∃ D : Vec3 →L[ℝ] (Vec3 →L[ℝ] Sym3 l),
      HasFDerivAt (fun q => (F q).comp (A q)) D p ∧
      ∀ v, D v = (F p).comp (DA v) + (DF v).comp (A p) := by
  let B := ContinuousLinearMap.compL ℝ Vec3 Vec3 (Sym3 l)
  have hB : HasFDerivAt (B ∘ F) (B.comp DF) p :=
    HasFDerivAt.comp (F := Vec3 →L[ℝ] Sym3 l) (G := (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 →L[ℝ] Sym3 l)
      p (B.hasFDerivAt (x := F p)) hF
  refine ⟨_, hB.clm_apply hA, ?_⟩
  intro v
  rfl

private theorem warpOperatorInGauge_derivative_bound {l m : ℕ} (i : Fin m) {R K γ C L : ℝ}
    (hR : 1 ≤ R) (hc : 0 < scale K m) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {e : Vec3 ≃ Vec3} (he : ∀ x, e x = phi R i x)
    (hes : Differentiable ℝ (e.symm : Vec3 → Vec3)) (hed : ∀ z, ‖fderiv ℝ (e.symm : Vec3 → Vec3) z‖ ≤ 2)
    (hφ : ∀ x y, ‖fderiv ℝ (phi R i) x - ContinuousLinearMap.id ℝ Vec3‖ ≤ C / R ∧
      ‖fderiv ℝ (phi R i) x - fderiv ℝ (phi R i) y‖ ≤ (C / R ^ 2) * ‖x - y‖)
    (hH : ∀ p : Vec3, ‖H l (1 - γ) p‖ ≤ L * ‖p‖)
    (hHd : ∀ p : Vec3, p ≠ 0 → ‖fderiv ℝ (H l (1 - γ)) p‖ ≤ L) :
    Differentiable ℝ (warpOperatorInGauge l i R K γ e) ∧
    ∀ p, ‖fderiv ℝ (warpOperatorInGauge l i R K γ e) p‖ ≤
      ‖gradientOperator l‖ * L * C * (1 + 6 * γ⁻¹) / R := by
  let M := ‖gradientOperator l‖ * L * C * (1 + 6 * γ⁻¹) / R
  have hR₀ : 0 < R := by linarith only [hR]
  have hM : 0 ≤ M := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (norm_nonneg (gradientOperator l)) hL) hC) (by positivity)) hR₀.le
  have hlocal (p : Vec3) : DifferentiableAt ℝ (warpOperatorInGauge l i R K γ e) p ∧
      ‖fderiv ℝ (warpOperatorInGauge l i R K γ e) p‖ ≤ M := by
    let inv := inverseGauge (scale K m) γ e
    let F := fun p => gradientOperator l (H l (1 - γ) p)
    let w := fderiv ℝ (phi R i)
    let A := fun p => w (inv p) - ContinuousLinearMap.id ℝ Vec3
    have hzero (hnear : warpOperatorInGauge l i R K γ e =ᶠ[𝓝 p] fun _ => 0) :
        DifferentiableAt ℝ (warpOperatorInGauge l i R K γ e) p ∧
          ‖fderiv ℝ (warpOperatorInGauge l i R K γ e) p‖ ≤ M := by
      have hd := (hasFDerivAt_const (𝕜 := ℝ) (0 : Vec3 →L[ℝ] Sym3 l) p).congr_of_eventuallyEq hnear
      rw [hd.fderiv, ContinuousLinearMap.opNorm_zero]
      exact ⟨hd.differentiableAt, hM⟩
    by_cases hp : p = 0
    · apply hzero
      rw [hp]
      have hδ : 0 < scale K m * (3 * R) ^ (-γ) := by positivity
      filter_upwards [ball_mem_nhds (0 : Vec3) hδ] with q hq
      by_cases hq₀ : q = 0
      · rw [warpOperatorInGauge, ite_eq_left hq₀]
      · have hq' : ‖q‖ < scale K m * (3 * R) ^ (-γ) := by simpa only [mem_ball, dist_zero_right] using hq
        rw [warpOperatorInGauge, ite_eq_right hq₀, fderiv_phi_eq_id_exterior i hR₀
          (inverseGauge_far_of_small i hR hc hγ he hq₀ hq'), sub_self, ContinuousLinearMap.comp_zero]
    · have hp₀ := norm_pos_iff.mpr hp
      have hinv : DifferentiableAt ℝ inv p := by
        exact (hes _).comp p (hasFDerivAt_radialGauge (scale K m ^ γ⁻¹) γ⁻¹ hp).differentiableAt
      by_cases houter : 2 * R < ‖inv p‖
      · apply hzero
        have hext := (continuous_norm.continuousAt.comp hinv.continuousAt) (Ioi_mem_nhds houter)
        filter_upwards [hext] with q hq
        by_cases hq₀ : q = 0
        · rw [warpOperatorInGauge, ite_eq_left hq₀]
        · rw [warpOperatorInGauge, ite_eq_right hq₀, fderiv_phi_eq_id_exterior i hR₀ (mem_Ioi.mp hq),
            sub_self, ContinuousLinearMap.comp_zero]
      · have hnear : ‖inv p‖ ≤ 2 * R := le_of_not_gt houter
        have hInv := norm_fderiv_inverseGauge_le hc hγ hγ' (show (0 : ℝ) ≤ 2 by norm_num) e hes hed hp
        have hInv' : ‖fderiv ℝ inv p‖ ≤ 2 * γ⁻¹ * (3 * R / ‖p‖) := hInv.trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by rw [he]; exact norm_warp_le i hR hnear) hp₀.le)
            (by positivity))
        have hwSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) w := (CellMap.contDiff_phi hR₀ i).fderiv_right (by simp)
        have hw : Differentiable ℝ w := hwSmooth.differentiable (by simp)
        have hwLip : LipschitzWith (⟨C / R ^ 2, by positivity⟩ : ℝ≥0) w :=
          LipschitzWith.of_dist_le_mul fun x y => by
            rw [dist_eq_norm, dist_eq_norm]
            exact (hφ x y).2
        let DF := (gradientOperator l).comp (fderiv ℝ (H l (1 - γ)) p)
        let DA := (fderiv ℝ w (inv p)).comp (fderiv ℝ inv p)
        have hF : HasFDerivAt F DF p := by
          have hdiff := ((ModelMap.contDiffOn_H l (1 - γ) (n := 1)).contDiffAt
            (isClosed_singleton.isOpen_compl.mem_nhds (show p ∈ ({0} : Set Vec3)ᶜ from hp))).differentiableAt one_ne_zero
          exact HasFDerivAt.comp (F := PiLp 2 (fun _ : Fin 3 => Sym3 l)) p
            ((gradientOperator l).hasFDerivAt (x := H l (1 - γ) p)) hdiff.hasFDerivAt
        have hA : HasFDerivAt A DA p := by
          have h := ((hw (inv p)).hasFDerivAt.comp p hinv.hasFDerivAt).sub
            (hasFDerivAt_const (ContinuousLinearMap.id ℝ Vec3) p)
          rw [sub_zero] at h
          exact h.congr_of_eventuallyEq (.of_forall fun _ => rfl)
        obtain ⟨_, hprod, hprod_eval⟩ := hasFDerivAt_compOperators hF hA
        have hprod' := hprod.congr_of_eventuallyEq
          (show warpOperatorInGauge l i R K γ e =ᶠ[𝓝 p] _ by
            filter_upwards [isClosed_singleton.isOpen_compl.eventually_mem (show p ∈ ({0} : Set Vec3)ᶜ from hp)] with q hq
            rw [warpOperatorInGauge, ite_eq_right (show q ≠ 0 from hq)])
        refine ⟨hprod'.differentiableAt, ?_⟩
        rw [hprod'.fderiv]
        apply ContinuousLinearMap.opNorm_le_bound _ hM
        intro v
        rw [hprod_eval]
        have hF₁ : ‖F p‖ ≤ ‖gradientOperator l‖ * (L * ‖p‖) :=
          ((gradientOperator l).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hH p) (norm_nonneg (gradientOperator l)))
        have hF₂ : ‖DF v‖ ≤ ‖gradientOperator l‖ * (L * ‖v‖) := by
          refine ((gradientOperator l).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (gradientOperator l)))
          exact ((fderiv ℝ (H l (1 - γ)) p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hHd p hp) (norm_nonneg _))
        have hA₁ : ‖A p‖ ≤ C / R := (hφ (inv p) (inv p)).1
        have hA₂ : ‖DA v‖ ≤ C / R ^ 2 * (2 * γ⁻¹ * (3 * R / ‖p‖) * ‖v‖) := by
          refine ((fderiv ℝ w (inv p)).le_opNorm _).trans ?_
          exact mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hwLip)
            (((fderiv ℝ inv p).le_opNorm _).trans (mul_le_mul_of_nonneg_right hInv' (norm_nonneg _)))
            (norm_nonneg _) (by positivity)
        calc
          _ ≤ ‖F p‖ * ‖DA v‖ + ‖DF v‖ * ‖A p‖ := (norm_add_le _ _).trans
            (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))
          _ ≤ (‖gradientOperator l‖ * (L * ‖p‖)) * (C / R ^ 2 * (2 * γ⁻¹ * (3 * R / ‖p‖) * ‖v‖)) +
              (‖gradientOperator l‖ * (L * ‖v‖)) * (C / R) := by
            exact add_le_add (mul_le_mul hF₁ hA₂ (norm_nonneg _) (by positivity))
              (mul_le_mul hF₂ hA₁ (norm_nonneg _) (by positivity))
          _ = _ := by dsimp only [M]; field_simp [hR₀.ne', hp₀.ne']; ring
  exact ⟨fun p => (hlocal p).1, fun p => (hlocal p).2⟩

/-- The estimate (lipE), uniform in the number of copies and in `K`,
stated at gauge points of the actual warped translations. -/
theorem warpCorrection_secant_bound {l : ℕ} (hl : 1 ≤ l) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ R₀ C : ℝ, 8 ≤ R₀ ∧ 0 ≤ C ∧
      ∀ {m : ℕ} (i : Fin m) {R K : ℝ}, R₀ ≤ R → 0 < K →
        ∀ {x y : Vec3}, phi R i x ≠ 0 → phi R i y ≠ 0 →
          ‖warpCorrection l R K γ i x - warpCorrection l R K γ i y‖ ≤
            C / R * ‖CellMap.gauge R K γ i x - CellMap.gauge R K γ i y‖ := by
  obtain ⟨R₀, hR₀, hInv⟩ := InverseGaugeDerivative.exists_phi_inverse
  obtain ⟨C, hC, hφ⟩ := WarpDerivativeBounds.phi_derivative_bounds
  obtain ⟨L, hL, hLip, hHd⟩ := ModelMap.H_lipschitz_and_derivative_bound hl (1 - γ)
  have hH (p : Vec3) : ‖H l (1 - γ) p‖ ≤ L * ‖p‖ := by
    simpa only [ModelMap.H_zero, sub_zero] using hLip p 0
  let M := ‖gradientOperator l‖ * L * C * (1 + 6 * γ⁻¹)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (gradientOperator l))
    (zero_le_one.trans hL)) (zero_le_one.trans hC)) (by positivity)
  refine ⟨R₀, 2 * M, hR₀, by positivity, ?_⟩
  intro m i R K hR hK x y hx hy
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 8).trans (hR₀.trans hR)
  have hRpos : 0 < R := by linarith only [hR₁]
  have hm₀ : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  obtain ⟨e, he, hes, hed⟩ := hInv hR i
  obtain ⟨hd, hd'⟩ := warpOperatorInGauge_derivative_bound i hR₁ hc hγ (by linarith only [hγ'])
    (zero_le_one.trans hC) (zero_le_one.trans hL) he (hes.differentiable (by simp)) hed (hφ i hRpos) hH hHd
  have hLip' : LipschitzWith (⟨M / R, by positivity⟩ : ℝ≥0) (warpOperatorInGauge l i R K γ e) :=
    lipschitzWith_of_nnnorm_fderiv_le hd (fun p => NNReal.coe_le_coe.mp (hd' p))
  let p := CellMap.gauge R K γ i x
  let q := CellMap.gauge R K γ i y
  let F := warpOperatorInGauge l i R K γ e
  have heq : warpCorrection l R K γ i x - warpCorrection l R K γ i y =
      WithLp.toLp 2 (fun b : Fin 3 => (F p - F q) (EuclideanSpace.single b 1)) := by
    rw [← warpOperatorInGauge_apply_gauge l i he hc hγ hγ' hx,
      ← warpOperatorInGauge_apply_gauge l i he hc hγ hγ' hy]
    rfl
  rw [heq]
  have hW : ‖F p - F q‖ ≤ M / R * ‖p - q‖ := by
    have h := hLip'.dist_le_mul p q
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h
  exact (norm_columns_le l (F p - F q)).trans ((mul_le_mul_of_nonneg_left hW (by norm_num)).trans_eq (by ring))

end FatSingularSets.GaugeWarpError
