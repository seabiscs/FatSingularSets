module

public import FatSingularSets.FarComparison

@[expose] public section

/-!
# Exact exterior cone gradient

The vanishing of the cone error outside the warped annulus in Lemma 4.4.
-/

open Set
open scoped InnerProductSpace Topology

namespace FatSingularSets.ExteriorComparison

open CellCutoff (chi center branchMean)
open CellMap (phi scale V)
open CellQuadratic (ConeTarget MarkerTarget Target Q scalarBlocks blockH)
open ModelMap (Vec3 Sym3 g H)
open NearComparison (X packedGradient)
open FarComparison (gaugeList coneError)

/-- The derivative of the exterior profile is exactly the componentwise
cone map, including the boundary `‖x‖ = 2 R`. -/
theorem coneError_eq_zero_of_exterior (l m : ℕ) (hm : 2 ≤ m)
    {R K γ T ε μ : ℝ} (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 ≤ γ) (hγ' : γ < 1 / 2)
    (hT : 1 / 2 ≤ T) (hε : 0 ≤ ε) {x : Vec3} (hx : 2 * R ≤ ‖x‖) :
    coneError l m R K γ T ε μ x = 0 := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hT₀ : 0 < T := by linarith only [hT]
  have hx₀ : 0 < ‖x‖ := by linarith only [hR, hx]
  have hxne : x ≠ 0 := norm_pos_iff.mp hx₀
  have hm₀ : 0 < m := by omega
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  have hscale : scale K m ≤ 1 / 2 := by
    have hs : 1 ≤ Real.sqrt m := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ m by omega))
    have h := mul_le_mul hK hs (by norm_num : (0 : ℝ) ≤ 1) hK₀.le
    have h' : (2 : ℝ) ≤ K * Real.sqrt m := by linarith only [h]
    rw [scale, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h'
  have hφx (i : Fin m) : phi R i x = x :=
    warpedTranslation_of_le_norm hR₀ (fun _ hz => CellCutoff.chi_eq_zero hz) _ hx
  let U := ⋂ i : Fin m, {z : Vec3 | phi R i z ≠ 0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_ne (x := (0 : Vec3))).preimage (CellMap.contDiff_phi hR₀ i).continuous
  have hxU : x ∈ U := mem_iInter.mpr fun i => by
    change phi R i x ≠ 0
    rw [hφx i]
    exact hxne
  have hV : DifferentiableAt ℝ (V l m R K γ T ε μ) x := by
    have h := CellMap.contDiffOn_V l m (γ := γ) (μ := μ) hR₀ hK₀ hT₀ hε (s := U)
      (fun _ hz => mem_iInter.mp hz)
    exact ((h x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  let s := {z : Vec3 | ‖x‖ ^ 2 ≤ ⟪x, z⟫_ℝ}
  have hxs : x ∈ s := by simp [s]
  have hs_norm {z : Vec3} (hz : z ∈ s) : ‖x‖ ≤ ‖z‖ := by
    have h := (le_abs_self ⟪x, z⟫_ℝ).trans (abs_real_inner_le_norm x z)
    apply le_of_mul_le_mul_left _ hx₀
    have hz' : ‖x‖ ^ 2 ≤ ⟪x, z⟫_ℝ := hz
    simpa only [pow_two] using hz'.trans h
  have hs_conv : Convex ℝ s :=
    convex_halfSpace_ge (f := innerSL ℝ x) ⟨map_add _, map_smul _⟩ _
  have hu : UniqueDiffWithinAt ℝ s x := by
    refine uniqueDiffOn_convex hs_conv ?_ x hxs
    let s' := {z : Vec3 | ‖x‖ ^ 2 < ⟪x, z⟫_ℝ}
    have hs' : IsOpen s' := isOpen_lt continuous_const (innerSL ℝ x).continuous
    have hsub : s' ⊆ s := fun z hz => (show ‖x‖ ^ 2 < ⟪x, z⟫_ℝ from hz).le
    refine ⟨(2 : ℝ) • x, interior_maximal hsub hs' ?_⟩
    change ‖x‖ ^ 2 < ⟪x, (2 : ℝ) • x⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith only [sq_pos_of_pos hx₀]
  apply sub_eq_zero.mpr
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro b
  let proj : Target l m →L[ℝ] Sym3 l := (PiLp.proj 2 (fun _ : Fin m => Sym3 l) j).comp
    (WithLp.fstL 2 ℝ (ConeTarget l m) (MarkerTarget m))
  let dV : Vec3 →L[ℝ] Target l m := fderiv ℝ (V l m R K γ T ε μ) x
  have hproj : HasFDerivAt (proj ∘ V l m R K γ T ε μ) (proj.comp dV) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (F := WithLp 2 (ConeTarget l m × MarkerTarget m)) x
      (proj.hasFDerivAt (x := V l m R K γ T ε μ x)) hV.hasFDerivAt
  have heq : EqOn (proj ∘ V l m R K γ T ε μ) (fun z => scale K m • g l (1 - γ) z) s := by
    intro z hz
    have hzR := hx.trans (hs_norm hz)
    have hz₁ : 1 ≤ ‖z‖ := by linarith only [hzR, hR]
    rw [Function.comp_apply, CellMap.V_outer l m hR₀ hK₀ hγ hT hzR hz₁ hscale]
    change branchMean m j • (K⁻¹ • g l (1 - γ) z) = _
    rw [CellCutoff.branchMean_apply, smul_smul, scale, mul_inv, mul_comm K⁻¹]
  have hG : HasFDerivAt (fun z => scale K m • g l (1 - γ) z)
      (scale K m • fderiv ℝ (g l (1 - γ)) x) x :=
    (ModelMap.g_hasFDerivAt l (1 - γ) hxne).differentiableAt.hasFDerivAt.const_smul (scale K m)
  have hD : proj.comp dV = scale K m • fderiv ℝ (g l (1 - γ)) x := by
    rw [← hproj.hasFDerivWithinAt.fderivWithin hu,
      fderivWithin_congr heq (heq hxs), hG.hasFDerivWithinAt.fderivWithin hu]
  change (proj.comp dV) (EuclideanSpace.single b 1) = H l (1 - γ) (CellMap.gauge R K γ j x) b
  rw [hD, CellMap.gauge, hφx j]
  exact congrArg (fun Z : ConePairing.GradientSpace l => Z b) (scaled_gradient_eq_H_radialGauge l hc hγ' hxne)

/-- The unconditional cone-error part of Step 2 for two exterior points. -/
theorem exterior_comparison {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c₀ cH c₂ : ℝ, 1 ≤ c₀ ∧ 1 ≤ cH ∧ 1 ≤ c₂ ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {R K T ε μ : ℝ}, 1 ≤ R → 8 ≤ K → 4 ≤ T →
        0 ≤ ε → 0 ≤ μ → c₂ * μ ≤ 1 / (6 * c₀ * cH * (l : ℝ)) →
        (∀ i : Fin m, Function.Injective (phi R i)) →
        ∀ {x y : Vec3}, 2 * R ≤ ‖x‖ → 2 * R ≤ ‖y‖ → ∀ ξ ζ : EuclideanSpace ℝ (Fin m),
          ‖X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y‖ ^ 2 / (8 * c₀ * cH ^ 2) ≤
            Q l m (X l m R K γ T ε μ ξ x - X l m R K γ T ε μ ζ y) := by
  obtain ⟨c₀, cH, c₂, hc₀, hcH, hc₂, h⟩ := FarComparison.comparison_of_cone_error hl he hγ hγ' hchoice
  refine ⟨c₀, cH, c₂, hc₀, hcH, hc₂, ?_⟩
  intro m hm R K T ε μ hR hK hT hε hμ hsmall hφ x y hx hy ξ ζ
  have hoff {z : Vec3} (hz : 2 * R ≤ ‖z‖) (i : Fin m) : z ≠ center m i := by
    intro heq
    rw [heq] at hz
    linarith only [hz, hR, CellCutoff.norm_center_le i]
  have hT₁ : 1 / 2 ≤ T := by linarith only [hT]
  apply h hm (a := 0) hR hK hT hε hμ (by simpa only [zero_add] using hsmall)
    hφ (hoff hx) (hoff hy) ?_ ξ ζ
  rw [coneError_eq_zero_of_exterior l m hm hR hK hγ.le hγ' hT₁ hε hx,
    coneError_eq_zero_of_exterior l m hm hR hK hγ.le hγ' hT₁ hε hy]
  simp

end FatSingularSets.ExteriorComparison
