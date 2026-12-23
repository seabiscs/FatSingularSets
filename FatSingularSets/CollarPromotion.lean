module

public import FatSingularSets.LiftedGradient
public import FatSingularSets.NearComparison

@[expose] public section

/-!
# Promotion through a collar

The high-gauge part of the exterior stopping source is a collar of its
next-generation cell. Differentiating the collar relation gives (promote).
-/

open Filter Metric Set
open scoped BigOperators Topology

namespace FatSingularSets.CellMap

open ModelMap (Vec3)
open CellCutoff (center transitionScale etaFrozen branchBasis norm_center_le)
open CellQuadratic (Target GradientBlocks ConeBlocks MarkerBlocks I)
open NearComparison (packedGradient)

/-- A stopping source lies outside all of the current centers. -/
theorem stoppingExterior_ne_center {m : ℕ} {r R : ℝ} (hR : 0 < R)
    {y : Vec3} (hy : y ∈ stoppingExterior R r (center m)) (i : Fin m) :
    y ≠ center m i := by
  intro heq
  apply hy
  exact mem_iUnion.mpr ⟨i, 0, mem_ball_zero_iff.mpr (by rw [norm_zero]; positivity), by
    rw [iterationCellMap, smul_zero, add_zero, heq]⟩

/-- A high-gauge exterior source is an exact image of a point in the
annulus `4R ≤ ‖z‖ < ρ_Λ`. -/
theorem exists_collar_preimage {s α R K T ε : ℝ} {m : ℕ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hK : 8 ≤ K) (hτ : 1 ≤ transitionScale T ε)
    (i : Fin m) (hφ : Function.Injective (phi R i)) {y : Vec3}
    (hy : y ∈ stoppingExterior R (lengthScale s m) (center m))
    (hyρ : 2 * transitionScale T ε < rho R K (s / 2 + α) i y) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    ∃ z : Vec3, y = iterationCellMap r (center m) i z ∧
      4 * R ≤ ‖z‖ ∧ ‖z‖ < iterationGaugeRadius Λ K (transitionScale T ε) γ := by
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let τ := transitionScale T ε
  have hR₀ : 0 < R := by linarith only [hR]
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hτ₀ : 0 < τ := by dsimp only [τ]; linarith only [hτ]
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hs, hα]
  have hγ₁ : γ < 1 / 2 := by dsimp only [γ]; linarith only [hα']
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hm₀ _
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hr _
  let z := replacementCoordinate r i y
  have hyz : y = iterationCellMap r (center m) i z := by
    dsimp only [z, replacementCoordinate, iterationCellMap]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hlow : 4 * R ≤ ‖z‖ := by
    by_contra! hsmall
    exact hy (mem_iUnion.mpr ⟨i, z, mem_ball_zero_iff.mpr hsmall, hyz.symm⟩)
  refine ⟨z, hyz, hlow, ?_⟩
  have hx : y ∈ {x | x ≠ center m i ∧ 2 * τ ≤ rho R K γ i x} :=
    ⟨stoppingExterior_ne_center hR₀ hy i, hyρ.le⟩
  rw [rho_superlevel_eq hm hR₁ hK hγ hγ₁ (by dsimp only [τ]; linarith only [hτ]) i hφ,
    ← lengthScale_mul_iterationGaugeRadius hs hα hα' hm hK₀ hτ₀] at hx
  have hdist := mem_closedBall.mp hx.1
  rw [hyz, iterationCellMap, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr] at hdist
  have hz : ‖z‖ ≤ iterationGaugeRadius Λ K τ γ := (mul_le_mul_iff_right₀ hr).mp hdist
  have hz₀ : 0 < ‖z‖ := by linarith only [hR, hlow]
  have hform := (rho_self hs hα hα' hm hR₁ hK (show 1 / 4 ≤ τ by dsimp only [τ]; linarith only [hτ]) i hφ hz₀ hz).1
  have hstrict : ‖z‖ ^ γ < Λ / (2 * K * τ) := by
    rw [hyz] at hyρ
    change 2 * τ < rho R K γ i (center m i + r • z) at hyρ
    rw [hform] at hyρ
    apply (lt_div_iff₀ (by positivity)).2
    have hb := (lt_div_iff₀ (by positivity)).mp hyρ
    nlinarith only [hb]
  have hrad : 0 ≤ iterationGaugeRadius Λ K τ γ := by unfold iterationGaugeRadius; positivity
  apply (Real.rpow_lt_rpow_iff (norm_nonneg _) hrad hγ).mp
  change ‖z‖ ^ γ < ((Λ / (2 * K * τ)) ^ (1 / γ : ℝ)) ^ γ
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hγ.ne', Real.rpow_one]
  exact hstrict

private theorem differentiableAt_V_of_ne_centers (l m : ℕ) {R K γ T ε μ : ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hT : 0 < T) (hε : 0 ≤ ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i)) {x : Vec3}
    (hx : ∀ i : Fin m, x ≠ center m i) : DifferentiableAt ℝ (V l m R K γ T ε μ) x := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let S := ⋂ i : Fin m, (phi R i) ⁻¹' ({0} : Set Vec3)ᶜ
  have hR₀ : 0 < R := by linarith only [hR]
  have hopen : IsOpen S := isOpen_iInter_of_finite fun i =>
    isOpen_compl_singleton.preimage (contDiff_phi hR₀ i).continuous
  have hV := contDiffOn_V l m (γ := γ) (μ := μ) hR₀ hK hT hε (s := S)
    (fun z hz i => mem_iInter.mp hz i)
  have hxS : x ∈ S := mem_iInter.mpr fun i => phi_ne_zero
    (by linarith only [hR]) i (hφ i) (hx i)
  exact (hV.contDiffAt (hopen.mem_nhds hxS)).differentiableAt (by simp)

private theorem scale_derivative_eq_of_collar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Vec3 → Y} {a z : Vec3} {r Λ : ℝ} (hr : r ≠ 0)
    {A : Vec3 → Y} {M D₁ D₂ : Vec3 →L[ℝ] Y}
    (hD₁ : HasFDerivAt W D₁ (a + r • z)) (hD₂ : HasFDerivAt W D₂ z)
    (hA : HasFDerivAt A (r • M) z)
    (hcollar : (fun v => W (a + r • v)) =ᶠ[𝓝 z] fun v => A v + (r * Λ) • W v) :
    D₁ = M + Λ • D₂ := by
  have hS : HasFDerivAt (fun v : Vec3 => a + r • v) (r • ContinuousLinearMap.id ℝ Vec3) z :=
    (((hasFDerivAt_id z).const_smul r).const_add a)
  have hL := (hD₁.comp z hS).congr_of_eventuallyEq hcollar.symm
  have hR := hA.add (hD₂.const_smul (r * Λ))
  apply smul_right_injective (M := Vec3 →L[ℝ] Y) hr
  convert hL.unique hR using 1
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  · change r • (M + Λ • D₂) = _
    rw [smul_add, smul_smul]

/-- The derivative of the exact collar identity in the annulus. -/
theorem fderiv_V_collar (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ transitionScale T ε)
    (hφ : ∀ j : Fin m, Function.Injective (phi R j)) (i : Fin m) {z : Vec3}
    (hz : 2 * R < ‖z‖)
    (hz' : ‖z‖ < iterationGaugeRadius (gradientScale s α m) K (transitionScale T ε) (s / 2 + α)) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    fderiv ℝ (V l m R K γ T ε μ) (center m i + r • z) =
      (μ * etaFrozen (transitionScale T ε)) • markerDerivative l (branchBasis i) +
        Λ • fderiv ℝ (V l m R K γ T ε μ) z := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let W := V l m R K γ T ε μ
  let A := affineCorrection l R K γ T ε μ r i
  let M := (μ * etaFrozen (transitionScale T ε)) • markerDerivative l (branchBasis i)
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hT₀ : 0 < T := by linarith only [hT]
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hs, hα]
  have hγ₁ : γ < 1 / 2 := by dsimp only [γ]; linarith only [hα']
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hm₀ _
  have hscale : r ^ (1 - γ) * (Real.sqrt m)⁻¹ = r * Λ := by
    rw [← div_eq_mul_inv]
    exact (iteration_scales hs hα' hm).2.2.1.symm
  have hρ := rho_self hs hα hα' hm hR₁ hK (by linarith only [hτ]) i (hφ i)
    (by linarith only [hR, hz]) hz'.le
  have hD₁ := differentiableAt_V_of_ne_centers l m (γ := γ) (μ := μ) hR₁ hK₀ hT₀ hε.le hφ hρ.2.2
  have hD₂ : DifferentiableAt ℝ W z := by
    apply differentiableAt_V_of_ne_centers l m hR₁ hK₀ hT₀ hε.le hφ
    intro j heq
    have hc := norm_center_le j
    rw [heq] at hz
    linarith only [hR, hz, hc]
  have hAnnulus : IsOpen {v : Vec3 | 2 * R < ‖v‖ ∧
      ‖v‖ < iterationGaugeRadius Λ K (transitionScale T ε) γ} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hloc : (fun v => W (center m i + r • v)) =ᶠ[𝓝 z] fun v => A v + (r * Λ) • W v := by
    filter_upwards [hAnnulus.eventually_mem (show z ∈ _ from ⟨hz, hz'⟩)] with v hv
    have hv₀ : 0 < ‖v‖ := by linarith only [hR, hv.1]
    have hp := rho_self hs hα hα' hm hR₁ hK (by linarith only [hτ]) i (hφ i) hv₀ hv.2.le
    exact V_collar l hm hR₁ hK hγ hγ₁ hT hε hτ hφ i hr hscale hv.1.le hp.2.2 hp.2.1
  exact scale_derivative_eq_of_collar (M := M) hr.ne' hD₁.hasFDerivAt hD₂.hasFDerivAt
    (hasFDerivAt_affineCorrection l R K γ T ε μ r i z) hloc


/-- The marker contribution as a linear map into (defX). -/
noncomputable def markerGradient (l m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] GradientBlocks l m :=
  (WithLp.linearEquiv 2 ℝ (ConeBlocks l m × MarkerBlocks m)).symm.toLinearMap.comp
    ((0 : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ConeBlocks l m).prod (I m))

@[simp] theorem markerGradient_apply (l m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    markerGradient l m ξ = WithLp.toLp 2 (0, I m ξ) := rfl

/-- The marker derivative packs exactly into the marker term of (defX). -/
theorem gradientBlocksOfDerivative_markerDerivative (l m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    gradientBlocksOfDerivative l m (markerDerivative l ξ) = markerGradient l m ξ := by
  apply WithLp.ofLp_injective (p := 2)
  apply Prod.ext
  · apply PiLp.ext
    intro j
    rfl
  · apply PiLp.ext
    intro j
    apply PiLp.ext
    rintro ⟨a, b⟩
    change (ξ j • EuclideanSpace.single b (1 : ℝ)) a = CellQuadratic.scalarMatrix (ξ j) (a, b)
    simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, CellQuadratic.scalarMatrix_apply]
    split <;> simp only [mul_zero, mul_one]

/-- The normalized marker shift of (xiw), with `ν = μ η∞`. -/
noncomputable def wordMarkerShift {m : ℕ} (Λ ν : ℝ) {k : ℕ} (w : Fin k → Fin m) :
    EuclideanSpace ℝ (Fin m) :=
  (Λ ^ k)⁻¹ • (∑ j : Fin k, Λ ^ (j : ℕ) • (ν • branchBasis (w j)))

/-- Appending a letter gives the marker recursion in (xiw2). -/
theorem wordMarkerShift_snoc {m k : ℕ} {Λ : ℝ} (hΛ : Λ ≠ 0) (ν : ℝ)
    (w : Fin k → Fin m) (i : Fin m) :
    wordMarkerShift Λ ν (Fin.snoc w i) = Λ⁻¹ • (wordMarkerShift Λ ν w + ν • branchBasis i) := by
  rw [wordMarkerShift, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc]
  rw [wordMarkerShift, pow_succ, mul_inv_rev, ← smul_smul, smul_add, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ hΛ), one_smul]

/-- The stopping derivative (word) in the exact carrier of (defX). -/
theorem packedGradient_cellIteration_stoppingWord (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    {k : ℕ} (w : Fin k → Fin m) {y : Vec3}
    (hy : stoppingSource R (lengthScale s m) (center m) k y) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let ν := μ * etaFrozen (transitionScale T ε)
    gradientBlocksOfDerivative l m (fderiv ℝ U (iterationWordMap r (center m) w y)) =
      Λ ^ k • NearComparison.X l m R K γ T ε μ (wordMarkerShift Λ ν w) y := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (GradientBlocks l m) := inferInstance
  dsimp only
  let Λ := gradientScale s α m
  let ν := μ * etaFrozen (transitionScale T ε)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < lengthScale s m := Real.rpow_pos_of_pos hm₀ _
  have hΛ : Λ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [(hasFDerivAt_cellIterationLimit_stoppingWord l m hs hα hα' hm hR hK hT hε hτ hφ
    hchoice₁ hchoice₂ w hy).fderiv]
  let pack := gradientBlocksOfDerivative l m
  have hSum (g : Fin k → Vec3 →L[ℝ] Target l m) :
      pack (∑ j, g j) = ∑ j, pack (g j) := by
    simpa only [LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe] using
      map_sum pack.toLinearMap.toAddMonoidHom g Finset.univ
  rw [pack.map_add, pack.map_smul, hSum]
  simp only [pack.map_smul, pack, gradientBlocksOfDerivative_markerDerivative]
  rw [NearComparison.X, smul_add]
  change Λ ^ k • packedGradient l m R K (s / 2 + α) T ε μ y +
      (∑ j : Fin k, Λ ^ (j : ℕ) • ν • markerGradient l m (branchBasis (w j))) =
    Λ ^ k • packedGradient l m R K (s / 2 + α) T ε μ y +
      Λ ^ k • markerGradient l m (wordMarkerShift Λ ν w)
  rw [wordMarkerShift, map_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hΛ), one_smul,
    map_sum]
  simp only [map_smul]

/-- The local scale relation for the shifted packed gradients. -/
theorem X_collar (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ transitionScale T ε)
    (hφ : ∀ j : Fin m, Function.Injective (phi R j)) (i : Fin m) {z : Vec3}
    (hz : 2 * R < ‖z‖)
    (hz' : ‖z‖ < iterationGaugeRadius (gradientScale s α m) K (transitionScale T ε) (s / 2 + α))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let ν := μ * etaFrozen (transitionScale T ε)
    NearComparison.X l m R K γ T ε μ ξ (iterationCellMap r (center m) i z) =
      Λ • NearComparison.X l m R K γ T ε μ (Λ⁻¹ • (ξ + ν • branchBasis i)) z := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (GradientBlocks l m) := inferInstance
  dsimp only
  let Λ := gradientScale s α m
  let ν := μ * etaFrozen (transitionScale T ε)
  let W := V l m R K (s / 2 + α) T ε μ
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < lengthScale s m := Real.rpow_pos_of_pos hm₀ _
  have hΛ : Λ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have h := fderiv_V_collar l m (μ := μ) hs hα hα' hm hR hK hT hε hτ hφ i hz hz'
  change gradientBlocksOfDerivative l m (fderiv ℝ W (center m i + lengthScale s m • z)) +
      markerGradient l m ξ = Λ • (gradientBlocksOfDerivative l m (fderiv ℝ W z) +
        markerGradient l m (Λ⁻¹ • (ξ + ν • branchBasis i)))
  rw [h, map_add, map_smul, map_smul, gradientBlocksOfDerivative_markerDerivative,
    smul_add, map_smul, smul_smul, mul_inv_cancel₀ hΛ, one_smul, map_add, map_smul]
  abel


/-- The uniform norm bound for the marker shifts in (xiw2). -/
theorem norm_wordMarkerShift_le {m k : ℕ} {Λ ν : ℝ} (hΛ : 1 < Λ) (hν : 0 ≤ ν)
    (w : Fin k → Fin m) : ‖wordMarkerShift Λ ν w‖ ≤ ν / (Λ - 1) := by
  have hΛ₀ : 0 < Λ := zero_lt_one.trans hΛ
  induction k with
  | zero =>
    simp only [wordMarkerShift, Finset.univ_eq_empty, Finset.sum_empty, smul_zero, norm_zero]
    exact div_nonneg hν (sub_nonneg.mpr hΛ.le)
  | succ k ih =>
    let v := Fin.init w
    let i := w (Fin.last k)
    have heq : Fin.snoc v i = w := Fin.snoc_init_self w
    rw [← heq, wordMarkerShift_snoc hΛ₀.ne', norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hΛ₀)]
    have hi : ‖ν • branchBasis i‖ = ν := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hν, CellCutoff.norm_branchBasis, mul_one]
    calc
      _ ≤ Λ⁻¹ * (‖wordMarkerShift Λ ν v‖ + ‖ν • branchBasis i‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr hΛ₀.le)
      _ ≤ Λ⁻¹ * (ν / (Λ - 1) + ν) := by
        rw [hi]
        exact mul_le_mul_of_nonneg_left (add_le_add (ih v) le_rfl) (inv_nonneg.mpr hΛ₀.le)
      _ = _ := by
        field_simp [hΛ₀.ne', sub_ne_zero.mpr hΛ.ne']
        ring

/-- Case 3 of the cross-scale comparison promotes the actual gradient by
one generation, with the last letter appended to its stopping word. -/
theorem packedGradient_cellIteration_promote (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    {k : ℕ} (w : Fin k → Fin m) {y : Vec3}
    (hy : stoppingSource R (lengthScale s m) (center m) k y)
    (i : Fin m) (hyρ : 2 * transitionScale T ε < rho R K (s / 2 + α) i y) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let ν := μ * etaFrozen (transitionScale T ε)
    ∃ z : Vec3, y = iterationCellMap r (center m) i z ∧ 4 * R ≤ ‖z‖ ∧
      ‖z‖ < iterationGaugeRadius Λ K (transitionScale T ε) γ ∧
        gradientBlocksOfDerivative l m (fderiv ℝ U (iterationWordMap r (center m) w y)) =
          Λ ^ (k + 1) • NearComparison.X l m R K γ T ε μ (wordMarkerShift Λ ν (Fin.snoc w i)) z := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (GradientBlocks l m) := inferInstance
  dsimp only
  let Λ := gradientScale s α m
  let ν := μ * etaFrozen (transitionScale T ε)
  obtain ⟨z, hyz, hz, hz'⟩ := exists_collar_preimage hs hα hα' hm hR hK hτ i (hφ i) hy.1 hyρ
  refine ⟨z, hyz, hz, hz', ?_⟩
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < lengthScale s m := Real.rpow_pos_of_pos hm₀ _
  have hΛ : Λ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [packedGradient_cellIteration_stoppingWord l m hs hα hα' hm hR hK hT hε hτ hφ
    hchoice₁ hchoice₂ w hy, hyz]
  rw [X_collar l m hs hα hα' hm hR hK hT hε hτ hφ i (by linarith only [hR, hz]) hz',
    wordMarkerShift_snoc hΛ, smul_smul, pow_succ]

end FatSingularSets.CellMap
