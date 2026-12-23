module

public import FatSingularSets.GaugeDiffeomorphism
public import FatSingularSets.FarConeEstimate
public import FatSingularSets.ExteriorComparison
public import FatSingularSets.RotationDerivative
import all FatSingularSets.GaugeWarpError

@[expose] public section

/-! # The prescribed cutoff radius in Section 4 -/

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace FatSingularSets.PrescribedRadius
open CellCutoff (center chi)
open CellMap (phi scale rho V component phi_ne_zero phi_center contDiff_phi)
open ModelMap (Vec3 Sym3 H)
open InverseGaugeDerivative (inverseGauge norm_fderiv_inverseGauge_le)
open FarConeRepresentation (warpCorrection)
open FarComparison (gaugeList coneError)

open CellCutoff (transitionScale branchBasis branchMean directionClock etaFrozen)
open CellQuadratic (MarkerTarget MarkerBlocks scalarBlocks blockH)
open MarkerComparison (markerMatrix)
open NearComparison (packedGradient)
open RotationError (rotationError)

/-- The supremum norm on the half-line in (R0). The fixed cutoff is
smooth on the real line and constant on the negative axis. -/
noncomputable def cutoffSlope : ℝ :=
  sSup ((fun r => |deriv chi r|) '' Ici (0 : ℝ))

/-- The prescribed lower endpoint, independent of all cell parameters. -/
noncomputable def radius : ℝ := max 8 cutoffSlope

theorem eight_le_radius : 8 ≤ radius := le_max_left _ _

theorem one_le_of_radius {R : ℝ} (hR : radius ≤ R) : 1 ≤ R :=
  (by norm_num : (1 : ℝ) ≤ 8).trans (eight_le_radius.trans hR)

theorem deriv_le_cutoffSlope (t : ℝ) : |deriv chi t| ≤ cutoffSlope := by
  obtain ⟨B, _, _, _, hB, _⟩ := CellCutoff.chi_derivatives_bounded
  have hb : BddAbove ((fun r => |deriv chi r|) '' Ici (0 : ℝ)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    exact hB r
  by_cases ht : 0 ≤ t
  · exact le_csSup hb ⟨t, ht, rfl⟩
  have h : chi =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds (show t < 1 by linarith)] with r hr
    exact CellCutoff.chi_eq_one (mem_Iio.mp hr).le
  rw [h.deriv_eq, deriv_const, abs_zero]
  exact (abs_nonneg (deriv chi 0)).trans (le_csSup hb ⟨0, le_rfl, rfl⟩)

private theorem offset_lipschitz_of_le {R : ℝ} (hR : radius ≤ R) {m : ℕ} (i : Fin m)
    {L : ℝ≥0} (hL : (radius / 2) / R ≤ L) :
    LipschitzWith L (fun x : Vec3 => chi (‖x‖ / R) • center m i) := by
  have hB := (abs_nonneg _).trans (deriv_le_cutoffSlope 0)
  let C : ℝ≥0 := ⟨cutoffSlope, hB⟩
  have hlip : LipschitzWith C chi := by
    refine lipschitzWith_of_nnnorm_deriv_le (CellCutoff.contDiff_chi.differentiable (by simp)) ?_
    intro t
    exact_mod_cast (show ‖deriv chi t‖ ≤ cutoffSlope by rw [Real.norm_eq_abs]; exact deriv_le_cutoffSlope t)
  have hR₀ := zero_lt_one.trans_le (one_le_of_radius hR)
  have hBR : cutoffSlope ≤ radius := le_max_right _ _
  apply lipschitz_warped_offset hR₀ hlip
  change cutoffSlope * ‖center m i‖ / R ≤ L
  refine le_trans (div_le_div_of_nonneg_right ?_ hR₀.le) hL
  exact (mul_le_mul_of_nonneg_left (CellCutoff.norm_center_le i) hB).trans (by linarith only [hBR])

private theorem radius_ratio {R : ℝ} (hR : radius ≤ R) : (radius / 2) / R ≤ 1 / 2 := by
  apply (div_le_iff₀ (zero_lt_one.trans_le (one_le_of_radius hR))).mpr
  linarith only [hR]

/-- The displacement is a contraction at every allowed radius, including
the lower endpoint. -/
theorem offset_lipschitz {R : ℝ} (hR : radius ≤ R) {m : ℕ} (i : Fin m) :
    LipschitzWith (1 / 2 : ℝ≥0) (fun x : Vec3 => chi (‖x‖ / R) • center m i) :=
  offset_lipschitz_of_le hR i (by simpa using radius_ratio hR)

/-- First derivative estimate in (propPhi) with the explicit constant R₀ / 2. -/
theorem norm_phi_sub_id_bound {R : ℝ} (hR : radius ≤ R) {m : ℕ} (i : Fin m) (x : Vec3) :
    ‖fderiv ℝ (phi R i) x - ContinuousLinearMap.id ℝ Vec3‖ ≤ (radius / 2) / R ∧
      (radius / 2) / R ≤ 1 / 2 := by
  refine ⟨?_, radius_ratio hR⟩
  have hsm := (contDiff_phi (zero_lt_one.trans_le (one_le_of_radius hR)) i).differentiable (by simp)
  have he : (fun z : Vec3 => z - phi R i z) = (fun z => chi (‖z‖ / R) • center m i) := by
    funext z
    unfold phi warpedTranslation
    abel
  have hr : 0 < radius := by linarith only [eight_le_radius]
  have hR₀ := hr.trans_le hR
  let L : ℝ≥0 := ⟨(radius / 2) / R, by positivity⟩
  have hf := offset_lipschitz_of_le hR i (L := L) le_rfl
  rw [← he] at hf
  have hb := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf
  rw [norm_sub_rev]
  have hD : HasFDerivAt (fun z => z - phi R i z)
      (ContinuousLinearMap.id ℝ Vec3 - fderiv ℝ (phi R i) x) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub (hsm x).hasFDerivAt
  rw [hD.fderiv] at hb
  exact hb

/-- The second derivative uses its own absolute constant. -/
theorem norm_second_phi_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {m : ℕ} (i : Fin m) {R : ℝ}, 0 < R →
      ∀ x : Vec3, ‖fderiv ℝ (fderiv ℝ (phi R i)) x‖ ≤ B / R ^ 2 := by
  obtain ⟨B, hB, h⟩ := WarpDerivativeBounds.phi_derivative_bounds
  refine ⟨B, hB, ?_⟩
  intro m i R hR x
  have hB₀ := zero_lt_one.trans_le hB
  have hL : LipschitzWith (⟨B / R ^ 2, by positivity⟩ : ℝ≥0) (fderiv ℝ (phi R i)) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm, dist_eq_norm]
      exact (h i hR y z).2
  exact norm_fderiv_le_of_lipschitz ℝ hL

theorem phi_inverse {R : ℝ} (hR : radius ≤ R) {m : ℕ} (i : Fin m) :
    ∃ e : Vec3 ≃ Vec3, (∀ x, e x = phi R i x) ∧
      ContDiff ℝ ∞ (e.symm : Vec3 → Vec3) ∧
      ∀ z, ‖fderiv ℝ (e.symm : Vec3 → Vec3) z‖ ≤ 2 := by
  have hR₀ := zero_lt_one.trans_le (one_le_of_radius hR)
  let f := fun x : Vec3 => chi (‖x‖ / R) • center m i
  have hf : LipschitzWith (1 / 2 : ℝ≥0) f := offset_lipschitz hR i
  have hsm : ContDiff ℝ ∞ f := by
    have h : (fun x : Vec3 => x - phi R i x) = f := by
      funext x
      change x - (x - f x) = f x
      abel
    rw [← h]
    exact contDiff_id.sub (contDiff_phi hR₀ i)
  obtain ⟨e, he, heS, heD⟩ := exists_smooth_inverse_sub_contraction
    (L := (1 / 2 : ℝ≥0)) (by norm_num) hf hsm
  exact ⟨e, he, heS, fun z => (heD z).trans (by norm_num)⟩

theorem phi_injective {R : ℝ} (hR : radius ≤ R) {m : ℕ} (i : Fin m) :
    Function.Injective (phi R i) := by
  obtain ⟨e, he, _⟩ := phi_inverse hR i
  exact fun _ _ h => e.injective (by rw [he, he, h])

/-- The Euclidean norm of the three derivative columns. -/
noncomputable def columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Vec3 →L[ℝ] E) : PiLp 2 (fun _ : Fin 3 => E) :=
  WithLp.toLp 2 fun b : Fin 3 => D (EuclideanSpace.single b 1)

theorem norm_columns_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Vec3 →L[ℝ] E) : ‖columns D‖ ≤ 2 * ‖D‖ := by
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

section ConeEstimates

noncomputable local instance (l : ℕ) : NormedSpace ℝ (PiLp 2 (fun _ : Fin 3 => Sym3 l)) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => Sym3 l)

open ModelMap (gradient gradient_eq_H_gauge)
open ConePairing (Q)

set_option maxHeartbeats 600000 in
/-- Lemma 3.1 and Proposition 3.3 with the very same constant cH.
The derivative of H uses the Euclidean norm of its three columns. -/
theorem cone_estimates {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    let l := ConeComparison.modelOrder γ hγ₁
    let β := 1 - γ
    ∃ c₀ cH : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧
      (∀ x : Vec3, x ≠ 0 → gradient l β x = H l β (‖x‖ ^ (-1 - γ) • x)) ∧
      (∀ (p : Vec3) (t : ℝ), 0 ≤ t → H l β (t • p) = t • H l β p) ∧
      (∀ p : Vec3, ‖H l β p‖ = Real.sqrt (β ^ 2 + 2 * (l : ℝ)) * ‖p‖) ∧
      ContDiffOn ℝ ∞ (H l β) ({0}ᶜ : Set Vec3) ∧
      (∀ p q : Vec3, ‖H l β p - H l β q‖ ≤ cH * ‖p - q‖) ∧
      (∀ p : Vec3, p ≠ 0 → ‖columns (fderiv ℝ (H l β) p)‖ ≤ cH) ∧
      (∀ p q : Vec3, ‖p - q‖ ^ 2 / c₀ ≤ Q l (H l β p - H l β q)) ∧
      ∀ x y : Vec3, x ≠ 0 → y ≠ 0 →
        ‖gradient l β x - gradient l β y‖ ^ 2 / (c₀ * cH ^ 2) ≤
          Q l (gradient l β x - gradient l β y) := by
  intro l β
  obtain ⟨he, hsize, hcoef⟩ := ConeComparison.modelOrder_spec γ hγ₁
  have hl : 1 ≤ l := (show 1 ≤ 8 by decide).trans hsize
  obtain ⟨c₀, hc₀, hcone⟩ := ConeComparison.exists_cone_bound hsize he hγ hγ₁ hcoef
  obtain ⟨A, hA, hLip, hD⟩ := ModelMap.H_lipschitz_and_derivative_bound hl β
  let cH := 2 * A
  have hcH : 1 ≤ cH := by unfold cH; linarith
  have hlip (p q : Vec3) : ‖H l β p - H l β q‖ ≤ cH * ‖p - q‖ :=
    (hLip p q).trans (mul_le_mul_of_nonneg_right (by unfold cH; linarith) (norm_nonneg _))
  refine ⟨c₀, cH, hc₀, hcH, fun _ hx => gradient_eq_H_gauge l hγ₁ hx,
    fun p _ ht => ModelMap.H_smul l β ht p, ModelMap.norm_H hl β,
    ModelMap.contDiffOn_H l β, hlip, ?_, hcone, ?_⟩
  · intro p hp
    exact (norm_columns_le _).trans (mul_le_mul_of_nonneg_left (hD p hp) (by norm_num))
  intro x y hx hy
  dsimp only [β]
  rw [gradient_eq_H_gauge l hγ₁ hx, gradient_eq_H_gauge l hγ₁ hy]
  let p := ‖x‖ ^ (-1 - γ) • x
  let q := ‖y‖ ^ (-1 - γ) • y
  have hs : ‖H l β p - H l β q‖ ^ 2 ≤ cH ^ 2 * ‖p - q‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hlip p q) 2
  have hpos : 0 < cH ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hcH)
  have h' : ‖H l β p - H l β q‖ ^ 2 / cH ^ 2 ≤ ‖p - q‖ ^ 2 := by
    apply (div_le_iff₀ hpos).2
    simpa only [mul_comm (cH ^ 2)] using hs
  rw [mul_comm c₀, ← div_div]
  exact (div_le_div_of_nonneg_right h' (zero_le_one.trans hc₀)).trans (hcone p q)

end ConeEstimates

/-- Lemma 4.2, first part, with both derivative norm conventions. -/
theorem puncturedGauge_inverse :
    ∀ {R : ℝ}, radius ≤ R → ∀ {m : ℕ} (i : Fin m)
      {K γ : ℝ}, 0 < K → 0 < γ → γ < 1 / 2 →
      let X := ({center m i}ᶜ : Set Vec3)
      let Y := ({0}ᶜ : Set Vec3)
      Function.Injective (phi R i) ∧ ContDiffOn ℝ ∞ (CellMap.gauge R K γ i) X ∧
      MapsTo (CellMap.gauge R K γ i) X Y ∧
      ∃ π : Vec3 → Vec3, ContDiffOn ℝ ∞ π Y ∧ MapsTo π Y X ∧
        LeftInvOn π (CellMap.gauge R K γ i) X ∧ RightInvOn π (CellMap.gauge R K γ i) Y ∧
        ∀ p ∈ Y, ‖fderiv ℝ π p‖ ≤ 2 * γ⁻¹ * (‖phi R i (π p)‖ / ‖p‖) ∧
          ‖columns (fderiv ℝ π p)‖ ≤ 4 * γ⁻¹ * (‖phi R i (π p)‖ / ‖p‖) := by
  intro R hR m i K γ hK hγ hγ' X Y
  obtain ⟨e, he, hs, hb⟩ := phi_inverse hR i
  have hR' : 1 / 2 ≤ R := (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (one_le_of_radius hR)
  have hinj : Function.Injective (phi R i) := fun x y h =>
    e.injective (by rw [he, he, h])
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by unfold scale; positivity
  have hφ : MapsTo (phi R i) X Y := fun _ hx => phi_ne_zero hR' i hinj hx
  let π := inverseGauge (scale K m) γ e
  have hπ (p : Vec3) (hp : p ∈ Y) : CellMap.gauge R K γ i (π p) = p := by
    rw [CellMap.gauge, ← he]
    simp only [π, inverseGauge, Equiv.apply_symm_apply, radialGauge_inverse_right hc hγ
      (show p ≠ 0 from hp)]
  refine ⟨hinj, (contDiffOn_radialGauge _ _).comp
    (contDiff_phi (by linarith : 0 < R) i).contDiffOn hφ,
    fun x hx => radialGauge_ne_zero hc γ (hφ hx), π,
    hs.comp_contDiffOn (contDiffOn_radialGauge _ _), ?_, ?_, hπ, ?_⟩
  · intro p hp h
    change π p = center m i at h
    have hz := hπ p hp
    rw [h, CellMap.gauge, phi_center hR', radialGauge, smul_zero] at hz
    exact hp hz.symm
  · intro x hx
    dsimp only [π, inverseGauge, CellMap.gauge]
    rw [radialGauge_inverse_left hc hγ (hφ hx), ← he, e.symm_apply_apply]
  · intro p hp
    have hd := norm_fderiv_inverseGauge_le hc hγ (by linarith) (by norm_num : (0 : ℝ) ≤ 2) e
      (hs.differentiable (by simp)) hb hp
    rw [he] at hd
    refine ⟨hd, (norm_columns_le _).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- The factor D in the chain rule is exactly H, specified by its three
columns. In the two unwarped regions the full derivative equals D. -/
theorem component_derivative_formula {m : ℕ} (l : ℕ) {R K γ : ℝ} (i : Fin m)
    (hR : radius ≤ R) (hK : 0 < K) (hγ' : γ < 1 / 2)
    {x : Vec3} (hx : x ≠ center m i) :
    ∃ D : Vec3 →L[ℝ] Sym3 l,
      (∀ j, D (EuclideanSpace.single j 1) = H l (1 - γ) (CellMap.gauge R K γ i x) j) ∧
      HasFDerivAt (component l R K γ i) (D.comp (fderiv ℝ (phi R i) x)) x ∧
      (‖x‖ < R ∨ 2 * R < ‖x‖ → fderiv ℝ (component l R K γ i) x = D) := by
  exact CellMap.component_derivative_formula l i (one_le_of_radius hR) hK hγ' (phi_injective hR i) hx

/-- The exact level ball, its radius and the two unwarped formulas on it. -/
theorem gauge_level_formulas {m : ℕ} (hm : 2 ≤ m) (i : Fin m) {R K γ t : ℝ}
    (hR : radius ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (ht : 1 / 2 ≤ t) :
    let r := (t * K * Real.sqrt m) ^ (-1 / γ)
    r ≤ 1 / (16 * m : ℝ) ∧
    {x | x ≠ center m i ∧ t ≤ rho R K γ i x} = closedBall (center m i) r \ {center m i} ∧
    ∀ x ∈ closedBall (center m i) r \ {center m i},
      CellMap.gauge R K γ i x = radialGauge (scale K m) γ (x - center m i) ∧
      rho R K γ i x = ‖x - center m i‖ ^ (-γ) / (K * Real.sqrt m) := by
  exact CellMap.gauge_level_formulas hm i (one_le_of_radius hR) hK hγ hγ' ht (phi_injective hR i)

/-- Lemma 4.3 with the smoothness of the cell and both endpoints.
The scale and injectivity conditions in the individual formulas
follow from the stated cell parameters. -/
theorem cell_profile (l : ℕ) {m : ℕ} (hm : 2 ≤ m)
    {R K γ T ε μ : ℝ} (hR : radius ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 4 ≤ T) (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (V l m R K γ T ε μ) {x | ∀ i : Fin m, x ≠ center m i} ∧
    (∀ x : Vec3, 2 * R ≤ ‖x‖ → V l m R K γ T ε μ x =
      WithLp.toLp 2 (scalarBlocks (branchMean m) (K⁻¹ • ModelMap.g l (1 - γ) x), 0)) ∧
    ∀ (i : Fin m) (x : Vec3), (∀ j : Fin m, x ≠ center m j) →
      2 * transitionScale T ε ≤ rho R K γ i x →
      V l m R K γ T ε μ x = WithLp.toLp 2
        (CellMap.background l R K γ i (center m i) + scalarBlocks (branchMean m)
          (scale K m • ModelMap.g l (1 - γ) (x - center m i)),
        (μ * etaFrozen (transitionScale T ε)) • scalarBlocks (branchBasis i) (x - center m i)) := by
  have hR₁ := one_le_of_radius hR
  have hR₀ := zero_lt_one.trans_le hR₁
  have hK₀ : 0 < K := by linarith
  have hT₀ : 0 < T := by linarith
  have hT' : 1 / 2 ≤ T := by linarith
  have hS : 1 ≤ transitionScale T ε :=
    (by linarith : 1 ≤ T).trans (CellCutoff.le_transitionScale hT₀.le hε.le)
  refine ⟨CellMap.contDiffOn_V l m hR₀ hK₀ hT₀ hε.le ?_, ?_, ?_⟩
  · intro x hx i
    exact phi_ne_zero (by linarith) i (phi_injective hR i) (hx i)
  · intro x hx
    apply CellMap.V_outer l m hR₀ hK₀ hγ.le hT' hx (by linarith)
    have hs : 1 ≤ Real.sqrt m := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ m by omega))
    have h := mul_le_mul hK hs (by norm_num : (0 : ℝ) ≤ 1) hK₀.le
    rw [scale, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [h])
  · intro i x hx hr
    exact CellMap.V_inner_of_gauge l hm hR₁ hK hγ hγ' hT' hε hS (phi_injective hR) i hx hr

section WarpCorrection

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (ConePairing.GradientSpace l) :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => Sym3 l)

open GaugeWarpError (gradientOperator warpOperatorInGauge warpOperatorInGauge_derivative_bound
  warpOperatorInGauge_apply_gauge)

/-- The estimate (lipE), uniform in the number of copies and in `K`,
stated at gauge points of the actual warped translations. -/
theorem warpCorrection_secant_bound {l : ℕ} (hl : 1 ≤ l) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {m : ℕ} (i : Fin m) {R K : ℝ}, radius ≤ R → 0 < K →
        ∀ {x y : Vec3}, phi R i x ≠ 0 → phi R i y ≠ 0 →
          ‖warpCorrection l R K γ i x - warpCorrection l R K γ i y‖ ≤
            C / R * ‖CellMap.gauge R K γ i x - CellMap.gauge R K γ i y‖ := by
  obtain ⟨C, hC, hφ⟩ := WarpDerivativeBounds.phi_derivative_bounds
  obtain ⟨L, hL, hLip, hHd⟩ := ModelMap.H_lipschitz_and_derivative_bound hl (1 - γ)
  have hH (p : Vec3) : ‖H l (1 - γ) p‖ ≤ L * ‖p‖ := by
    simpa only [ModelMap.H_zero, sub_zero] using hLip p 0
  let M := ‖gradientOperator l‖ * L * C * (1 + 6 * γ⁻¹)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (gradientOperator l))
    (zero_le_one.trans hL)) (zero_le_one.trans hC)) (by positivity)
  refine ⟨2 * M, by positivity, ?_⟩
  intro m i R K hR hK x y hx hy
  have hR₁ : 1 ≤ R := one_le_of_radius hR
  have hRpos : 0 < R := by linarith only [hR₁]
  have hm₀ : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  obtain ⟨e, he, hes, hed⟩ := phi_inverse hR i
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
  exact (norm_columns_le (F p - F q)).trans ((mul_le_mul_of_nonneg_left hW (by norm_num)).trans_eq (by ring))

end WarpCorrection

/-- The uniform estimate (pre) of Lemma 4.4 for two points before rotation.
The constants and the warp-radius threshold are chosen before the number of copies. -/
theorem coneError_secant_bound {l : ℕ} (hl : 1 ≤ l) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ : ℝ}, radius ≤ R → 8 ≤ K → 0 < T → 0 ≤ ε →
        ∀ {x y : Vec3}, (∀ i : Fin m, x ≠ center m i) → (∀ i : Fin m, y ≠ center m i) →
          (∀ i : Fin m, rho R K γ i x ≤ T) → (∀ i : Fin m, rho R K γ i y ≤ T) →
          ‖coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y‖ ≤
            C * (1 / R + 1 / K) * ‖gaugeList m R K γ x - gaugeList m R K γ y‖ := by
  obtain ⟨CE, hCE, hE⟩ := warpCorrection_secant_bound hl hγ hγ'
  obtain ⟨CW, hCW, hW⟩ := GaugeFreezeError.freezingGradient_secant_bound hl hγ hγ'

  let C := max 1 (max CE (2 * CW))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro m hm R K T ε μ hR hK hT hε x y hx hy hxr hyr
  have hR' := one_le_of_radius hR
  have hRpos := zero_lt_one.trans_le hR'
  have hKpos : 0 < K := by linarith only [hK]
  have hφ (i : Fin m) : Function.Injective (phi R i) := phi_injective hR i
  have hE' (i : Fin m) := hE i hR hKpos
    (CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR']) i (hφ i) (hx i))
    (CellMap.phi_ne_zero (show 1 / 2 ≤ R by linarith only [hR']) i (hφ i) (hy i))
  have hW' (i : Fin m) := hW hm hR' hK hφ i hx hy
  have hpre := FarConeAssembly.coneError_secant_of_component_bounds l m hm (μ := μ) hR' hK hγ hγ' hT hε
    (div_nonneg hCE hRpos.le) (div_nonneg hCW hKpos.le) hφ hx hy hxr hyr hE' hW'
  refine hpre.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hCE' : CE ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCW' : 2 * CW ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ = CE / R + (2 * CW) / K := by ring
    _ ≤ C / R + C / K := add_le_add (div_le_div_of_nonneg_right hCE' hRpos.le)
      (div_le_div_of_nonneg_right hCW' hKpos.le)
    _ = _ := by ring

/-- The marker matrix applied to each gauge entry. -/
noncomputable def markerList {m : ℕ} (S γ : ℝ) (P : MarkerTarget m) : MarkerBlocks m :=
  WithLp.toLp 2 fun i : Fin m => markerMatrix S γ (P i)

/-- All four assertions of Lemma 4.4. The same constant works for both
Lipschitz estimates and all allowed radii, including the prescribed endpoint. -/
theorem gradient_before_rotation {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    let l := ConeComparison.modelOrder γ hγ'
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ : ℝ},
      radius ≤ R → 8 ≤ K → 4 ≤ T → 0 < ε →
      (∀ x : Vec3, 2 * R ≤ ‖x‖ → coneError l m R K γ T ε μ x = 0) ∧
      (∀ x y : Vec3, (∀ i : Fin m, x ≠ center m i) → (∀ i : Fin m, y ≠ center m i) →
        (∀ i : Fin m, rho R K γ i x ≤ T) → (∀ i : Fin m, rho R K γ i y ≤ T) →
        ‖coneError l m R K γ T ε μ x - coneError l m R K γ T ε μ y‖ ≤
          c₂ * (1 / R + 1 / K) * ‖gaugeList m R K γ x - gaugeList m R K γ y‖) ∧
      (∀ x : Vec3, (∀ i : Fin m, x ≠ center m i) →
        (packedGradient l m R K γ T ε μ x).snd =
          μ • markerList (transitionScale T ε) γ (gaugeList m R K γ x)) ∧
      ∀ P U : MarkerTarget m,
        ‖markerList (transitionScale T ε) γ P - markerList (transitionScale T ε) γ U‖ ≤
          c₂ * ‖P - U‖ := by
  intro l
  have hl : 8 ≤ l := (ConeComparison.modelOrder_spec γ hγ').2.1
  obtain ⟨C, hC, hpre⟩ := coneError_secant_bound (show 1 ≤ l by omega) hγ hγ'
  obtain ⟨B, _, hM⟩ := MarkerLipschitz.markerBlocks_lipschitz γ
  refine ⟨max C B, hC.trans (le_max_left _ _), ?_⟩
  intro m hm R K T ε μ hR hK hT hε
  have hR₁ := one_le_of_radius hR
  have hR₀ := zero_lt_one.trans_le hR₁
  have hK₀ : 0 < K := by linarith
  have hT₀ : 0 < T := by linarith
  have hS := hT.trans (CellCutoff.le_transitionScale hT₀.le hε.le)
  refine ⟨fun _ hx => ExteriorComparison.coneError_eq_zero_of_exterior l m hm hR₁ hK hγ.le hγ'
    (by linarith) hε.le hx, ?_, ?_, ?_⟩
  · intro x y hx hy hr hs
    exact (hpre hm (μ := μ) hR hK hT₀ hε.le hx hy hr hs).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _))
  · intro x hx
    exact MarkerDerivative.marker_derivative l m hm (μ := μ) hR₁ hK hγ hγ' hT₀ hε.le
      (phi_injective hR) hx
  · intro P U
    exact (hM _ hS P U).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Lemma 4.5, including the two gradient formulas, the endpoint values
and both estimates on all gauge vectors. -/
theorem gradient_near_center {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    let l := ConeComparison.modelOrder γ hγ'
    ∃ c₃ : ℝ, 1 ≤ c₃ ∧ ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ : ℝ},
      radius ≤ R → 8 ≤ K → 4 ≤ T → 0 < ε → ε < 1 → ∀ i : Fin m,
      (∀ x : Vec3, (∀ j : Fin m, x ≠ center m j) → 1 ≤ rho R K γ i x →
        let p := CellMap.gauge R K γ i x
        (packedGradient l m R K γ T ε μ x).fst =
          blockH l m (1 - γ) (scalarBlocks (directionClock i T ε ‖p‖) p) +
            rotationError l i γ T ε p ∧
        (packedGradient l m R K γ T ε μ x).snd =
          μ • scalarBlocks (branchBasis i) (markerMatrix (transitionScale T ε) γ p)) ∧
      (∀ p : Vec3, ‖p‖ ≤ T ∨ transitionScale T ε ≤ ‖p‖ → rotationError l i γ T ε p = 0) ∧
      ∀ p q : Vec3, ‖rotationError l i γ T ε p‖ ≤ c₃ * ε * ‖p‖ ∧
        ‖rotationError l i γ T ε p - rotationError l i γ T ε q‖ ≤ c₃ * ε * ‖p - q‖ := by
  intro l
  obtain ⟨C, hC, herr⟩ := RotationError.rotationError_bounds l γ
  refine ⟨C, hC, ?_⟩
  intro m hm R K T ε μ hR hK hT hε hε' i
  have hR₁ := one_le_of_radius hR
  have hT₀ : 0 < T := by linarith
  refine ⟨?_, fun _ hp => RotationError.rotationError_eq_zero_of_outside i hT₀ hε hp,
    herr i hT₀ hε.le hε'.le⟩
  intro x hx hr
  exact ⟨RotationDerivative.cone_derivative_near_center l m hm (μ := μ) hR₁ hK hγ hγ'
      (by linarith : 1 / 2 ≤ T) hε.le (phi_injective hR) hx i hr,
    MarkerDerivative.marker_derivative_near_center l m hm (μ := μ) hR₁ hK hγ hγ' hT₀ hε.le
      (phi_injective hR) hx i ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hr)⟩

end FatSingularSets.PrescribedRadius
