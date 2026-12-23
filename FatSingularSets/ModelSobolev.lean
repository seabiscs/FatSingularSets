module

public import FatSingularSets.ModelSobolevBounds
public import FatSingularSets.ModelSobolevNecessity
public import FatSingularSets.WeakDerivative
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! The second weak derivatives of the homogeneous model singularity. -/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets.ModelMap

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedSpace ℝ (Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

noncomputable local instance (l : ℕ) : NormedAddCommGroup (Vec3 →L[ℝ] Vec3 →L[ℝ] Sym3 l) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private theorem ae_ne_zero_restrict_ball (R : ℝ) :
    ∀ᵐ x ∂volume.restrict (ball (0 : Vec3) R), x ≠ 0 := by
  simp [ae_iff, measure_singleton]

private theorem aestronglyMeasurable_of_continuousOn_punctured_space {Y : Type*}
    [NormedAddCommGroup Y] {u : Vec3 → Y} {R : ℝ}
    (hu : ContinuousOn u ({0}ᶜ : Set Vec3)) :
    AEStronglyMeasurable u (volume.restrict (ball 0 R)) := by
  have hμ : (volume.restrict (ball (0 : Vec3) R)).restrict {0}ᶜ =
      volume.restrict (ball 0 R) := restrict_compl_singleton _
  rw [← hμ, Measure.restrict_restrict (measurableSet_singleton _).compl]
  exact (hu.mono inter_subset_left).aestronglyMeasurable
    ((measurableSet_singleton _).compl.inter measurableSet_ball)

private theorem memLp_two_of_power_bound {Y : Type*} [NormedAddCommGroup Y]
    {u : Vec3 → Y} {p R B : ℝ} (hR : 0 < R) (hp : -(3 / 2 : ℝ) < p)
    (hu : ContinuousOn u ({0}ᶜ : Set Vec3))
    (h : ∀ x ≠ 0, ‖u x‖ ≤ B * ‖x‖ ^ p) : MemLp u 2 (volume.restrict (ball 0 R)) := by
  have hm := aestronglyMeasurable_of_continuousOn_punctured_space (R := R) hu
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hpow := ((integrableOn_vec3_norm_rpow_iff (p := p * 2) hR).mpr
    (by linarith only [hp])).const_mul (B ^ 2)
  apply hpow.mono' (hm.norm.pow 2)
  filter_upwards [ae_ne_zero_restrict_ball R] with x hx
  change ‖‖u x‖ ^ 2‖ ≤ B ^ 2 * ‖x‖ ^ (p * 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_mul (norm_nonneg x),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) _

private theorem integrable_inv_norm_mul_norm_of_bound {Y : Type*} [NormedAddCommGroup Y]
    {u : Vec3 → Y} {p R B : ℝ} (hR : 0 < R) (hp : -(2 : ℝ) < p)
    (hu : ContinuousOn u ({0}ᶜ : Set Vec3)) (h : ∀ x ≠ 0, ‖u x‖ ≤ B * ‖x‖ ^ p) :
    IntegrableOn (fun x => ‖x‖⁻¹ * ‖u x‖) (ball 0 R) := by
  have hm := aestronglyMeasurable_of_continuousOn_punctured_space (R := R) hu
  have hn : AEStronglyMeasurable (fun x : Vec3 => ‖x‖⁻¹) (volume.restrict (ball 0 R)) :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  have hpow := ((integrableOn_vec3_norm_rpow_iff (p := -1 + p) hR).mpr
    (by linarith only [hp])).const_mul B
  apply hpow.mono' (hn.mul hm.norm)
  filter_upwards [ae_ne_zero_restrict_ball R] with x hx
  have hpos := norm_pos_iff.mpr hx
  change ‖‖x‖⁻¹ * ‖u x‖‖ ≤ B * ‖x‖ ^ (-1 + p)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_add hpos, Real.rpow_neg_one]
  calc
    _ ≤ ‖x‖⁻¹ * (B * ‖x‖ ^ p) := mul_le_mul_of_nonneg_left (h x hx) (by positivity)
    _ = _ := by ring

/-- The cutoff test establishes the weak derivative across the origin.
The derivative of the cutoff is bounded by a fixed multiple of `‖x‖⁻¹`. -/
private theorem hasWeakFDerivOn_ball_of_punctured {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {u : Vec3 → Y} {G : Vec3 → Vec3 →L[ℝ] Y} {R : ℝ}
    (hu : IntegrableOn u (ball 0 R)) (hG : IntegrableOn G (ball 0 R))
    (hu₁ : IntegrableOn (fun x => ‖x‖⁻¹ * ‖u x‖) (ball 0 R))
    (hweak : HasWeakFDerivOn (ball (0 : Vec3) R ∩ {0}ᶜ) u G) :
    HasWeakFDerivOn (ball 0 R) u G := by
  let U := ball (0 : Vec3) R
  let μ : Measure Vec3 := volume.restrict U
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict hu.locallyIntegrable,
    locallyIntegrableOn_of_locallyIntegrable_restrict hG.locallyIntegrable, ?_⟩
  intro φ hφ v
  let ρ : ContDiffBump (0 : Vec3) := ⟨1, 2, by norm_num, by norm_num⟩
  let t (j : ℕ) : ℝ := (j : ℝ) + 1
  let χ (j : ℕ) (x : Vec3) : ℝ := 1 - ρ (t j • x)
  let ψ (j : ℕ) (x : Vec3) : ℝ := χ j x * φ x
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have htc (j : ℕ) : Continuous fun x : Vec3 => t j • x :=
    (t j • ContinuousLinearMap.id ℝ Vec3).continuous
  have hχ (j : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (χ j) := by
    exact contDiff_const.sub (ρ.contDiff.comp (t j • ContinuousLinearMap.id ℝ Vec3).contDiff)
  have hχn (j : ℕ) (x : Vec3) : ‖χ j x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ρ.le_one)]
    exact sub_le_self _ ρ.nonneg
  have hnear (j : ℕ) : ∀ᶠ x in 𝓝 (0 : Vec3), χ j x = 0 := by
    have H : ∀ᶠ x in 𝓝 (0 : Vec3), ‖t j • x‖ < 1 := by
      apply IsOpen.eventually_mem (isOpen_lt (htc j).norm continuous_const)
      simp
    filter_upwards [H] with x hx
    have hx' : t j • x ∈ closedBall (0 : Vec3) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.le
    simp only [χ, ρ.one_of_mem_closedBall hx', sub_self]
  have hψsup (j : ℕ) : tsupport (ψ j) ⊆ tsupport φ := tsupport_mul_subset_right
  have hψ (j : ℕ) : SmoothCompactlySupportedIn (U ∩ {0}ᶜ) (ψ j) := by
    refine ⟨(hχ j).mul hφ.1, hφ.2.1.mono (support_mul_subset_right (χ j) φ), ?_⟩
    intro x hx
    refine ⟨hφ.2.2 (hψsup j hx), ?_⟩
    rintro rfl
    obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.mp hx {y | χ j y = 0} (hnear j)
    exact hys (by simp only [ψ, show χ j y = 0 from hy, zero_mul])
  have hfar (j : ℕ) (x : Vec3) (hx : 2 < ‖t j • x‖) : χ j =ᶠ[𝓝 x] fun _ => 1 := by
    have H : ∀ᶠ y in 𝓝 x, 2 < ‖t j • y‖ :=
      (isOpen_lt continuous_const (htc j).norm).eventually_mem hx
    filter_upwards [H] with y hy
    have hz : t j • y ∉ tsupport ρ := by
      rw [ρ.tsupport_eq, Metric.mem_closedBall, dist_zero_right]
      exact hy.not_ge
    simp only [χ, image_eq_zero_of_notMem_tsupport hz, sub_zero]
  have hχfar (x : Vec3) (hx : x ≠ 0) : ∀ᶠ j in atTop,
      χ j x = 1 ∧ fderiv ℝ (χ j) x = 0 := by
    have ht' : Tendsto t atTop atTop := tendsto_atTop_mono
      (fun j => by dsimp [t]; linarith) tendsto_natCast_atTop_atTop
    filter_upwards [(ht'.atTop_mul_const (norm_pos_iff.mpr hx)).eventually_gt_atTop 2] with j hj
    have h : 2 < ‖t j • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht j)]; exact hj
    have he := hfar j x h
    exact ⟨he.eq_of_nhds, he.fderiv_eq.trans (fderiv_const_apply 1)⟩
  have hχD (j : ℕ) (x : Vec3) : fderiv ℝ (χ j) x =
      -((fderiv ℝ ρ (t j • x)).comp (t j • ContinuousLinearMap.id ℝ Vec3)) := by
    have hρ' := ((show ContDiff ℝ 1 ρ from ρ.contDiff).differentiable (by norm_num) (t j • x)).hasFDerivAt
    have hlinear := (t j • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt (x := x)
    exact ((hρ'.comp x hlinear).const_sub 1).fderiv
  have hρD : Continuous (fderiv ℝ ρ) := (show ContDiff ℝ 1 ρ from ρ.contDiff).continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (ρ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hρD
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbd (j : ℕ) (x : Vec3) (hx : x ≠ 0) :
      ‖fderiv ℝ (χ j) x v‖ ≤ (2 * B * ‖v‖) * ‖x‖⁻¹ := by
    by_cases h : 2 < ‖t j • x‖
    · have he : fderiv ℝ (χ j) x = 0 := (hfar j x h).fderiv_eq.trans (fderiv_const_apply 1)
      rw [he, zero_apply, norm_zero]
      positivity
    · have hnx := norm_pos_iff.mpr hx
      have hd : t j ≤ 2 * ‖x‖⁻¹ := by
        rw [not_lt, norm_smul, Real.norm_eq_abs, abs_of_pos (ht j)] at h
        exact (le_div_iff₀ hnx).mpr h |>.trans_eq (div_eq_mul_inv _ _)
      rw [hχD, neg_apply, norm_neg, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
      calc
        _ ≤ ‖fderiv ℝ ρ (t j • x)‖ * ‖t j • v‖ := (fderiv ℝ ρ (t j • x)).le_opNorm _
        _ = ‖fderiv ℝ ρ (t j • x)‖ * (t j * ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht j)]
        _ ≤ B * ((2 * ‖x‖⁻¹) * ‖v‖) := by gcongr; exact hB _
        _ = _ := by ring
  have hφD : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  let P (x : Vec3) := φ x • G x v
  let Q (x : Vec3) := fderiv ℝ φ x v • u x
  let E (j : ℕ) (x : Vec3) := (fderiv ℝ (χ j) x v * φ x) • u x
  have hP : Integrable P μ := (integrable_test_smul
    ((ContinuousLinearMap.apply ℝ Y v).locallyIntegrableOn_comp
      (locallyIntegrableOn_of_locallyIntegrable_restrict hG.locallyIntegrable))
    hφ.1.continuous hφ.2.1 hφ.2.2).restrict
  have hQ : Integrable Q μ := (integrable_test_smul
    (locallyIntegrableOn_of_locallyIntegrable_restrict hu.locallyIntegrable)
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hφD)
    (hφ.2.1.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hφ.2.2)).restrict
  have hdom {F : Vec3 → Y} (hF : Integrable F μ) :
      Tendsto (fun j => ∫ x, χ j x • F x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun j => (hχ j).continuous.aestronglyMeasurable.smul hF.aestronglyMeasurable)
      hF.norm (fun j => .of_forall fun x => ?_) ?_
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχn j x)
    · filter_upwards [ae_ne_zero_restrict_ball R] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hχfar x hx] with j hj
      simp only [hj.1, one_smul]
  obtain ⟨Bφ, hBφ⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hBφ₀ : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ 0)
  let bound (x : Vec3) := (2 * B * ‖v‖ * Bφ) * (‖x‖⁻¹ * ‖u x‖)
  have hbound : Integrable bound μ := hu₁.const_mul _
  have hEm (j : ℕ) : AEStronglyMeasurable (E j) μ :=
    ((((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((hχ j).continuous_fderiv (by simp))).mul hφ.1.continuous).aestronglyMeasurable).smul
        hu.aestronglyMeasurable
  have hEb (j : ℕ) : ∀ᵐ x ∂μ, ‖E j x‖ ≤ bound x := by
    filter_upwards [ae_ne_zero_restrict_ball R] with x hx
    rw [show E j x = (fderiv ℝ (χ j) x v * φ x) • u x from rfl, norm_smul, norm_mul]
    calc
      _ ≤ ((2 * B * ‖v‖) * ‖x‖⁻¹ * Bφ) * ‖u x‖ := by
        gcongr
        · exact hbd j x hx
        · exact hBφ x
      _ = bound x := by dsimp [bound]; ring
  have hEI (j : ℕ) : Integrable (E j) μ := hbound.mono' (hEm j) (hEb j)
  have hE : Tendsto (fun j => ∫ x, E j x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := Y)]
    refine tendsto_integral_of_dominated_convergence bound hEm hbound hEb ?_
    filter_upwards [ae_ne_zero_restrict_ball R] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hχfar x hx] with j hj
    simp only [E, hj.2, zero_apply, zero_mul, zero_smul]
  have hi (j : ℕ) :
      (∫ x, χ j x • P x ∂μ) = -((∫ x, χ j x • Q x ∂μ) + ∫ x, E j x ∂μ) := by
    have h1 := hweak.2.2 (ψ j) (hψ j) v
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => ψ j x • G x v),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => fderiv ℝ (ψ j) x v • u x)] at h1
    · have h₁ (x : Vec3) : ψ j x • G x v = χ j x • P x := by rw [← mul_smul]
      have h₂ (x : Vec3) : fderiv ℝ (ψ j) x v • u x = χ j x • Q x + E j x := by
        have hder := (((hχ j).differentiable (by simp) x).hasFDerivAt.mul
          (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv
        change fderiv ℝ (ψ j) x = _ at hder
        rw [hder]
        simp only [Q, E, add_apply, smul_apply, smul_eq_mul, add_smul, mul_smul, mul_comm (φ x)]
      simp_rw [h₁, h₂] at h1
      rw [integral_add ?_ (hEI j)] at h1
      · exact h1
      · exact (hQ.mono ((hχ j).continuous.aestronglyMeasurable.smul hQ.aestronglyMeasurable)
          (.of_forall fun x => by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχn j x)))
    · intro x hx
      have hz := image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (ψ j) y v)
        (fun hy => hx ((hψ j).2.2 (tsupport_fderiv_apply_subset ℝ v hy)).1)
      rw [hz, zero_smul]
    · intro x hx
      have hz := image_eq_zero_of_notMem_tsupport (f := ψ j) (fun hy => hx ((hψ j).2.2 hy).1)
      rw [hz, zero_smul]
  have heq : (∫ x, P x ∂μ) = -(∫ x, Q x ∂μ) := by
    have hlim := ((hdom hQ).add hE).neg
    rw [add_zero] at hlim
    exact tendsto_nhds_unique (hdom hP) (hlim.congr' (.of_forall fun j => (hi j).symm))
  change (∫ x, P x) = -(∫ x, Q x)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := P),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := Q)]
  · exact heq
  · intro x hx
    have hz := image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v)
      (fun hy => hx (hφ.2.2 (tsupport_fderiv_apply_subset ℝ v hy)))
    change fderiv ℝ φ x v • u x = 0
    rw [hz, zero_smul]
  · intro x hx
    change φ x • G x v = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hφ.2.2 hy)), zero_smul]

/-- Every finite ball centered at the origin has square-integrable second
weak derivatives of the model when `γ < 1/2`. -/
theorem model_memW22_of_lt_half (l : ℕ) {γ R : ℝ} (hγ : γ < 1 / 2) (hR : 0 < R) :
    MemW2p 2 (ball (0 : Vec3) R) (g l (1 - γ)) := by
  let β := 1 - γ
  have hβ : 0 < β := by dsimp [β]; linarith only [hγ]
  let U := ball (0 : Vec3) R
  let V : Set Vec3 := {0}ᶜ
  let u := g l β
  let G := fderiv ℝ u
  let H := fderiv ℝ G
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have huc : ContDiffOn ℝ 1 u V := contDiffOn_g l β
  have hGc : ContDiffOn ℝ 1 G V := contDiffOn_fderiv_g l β
  have hHc : ContinuousOn H V := hGc.continuousOn_fderiv_of_isOpen hV le_rfl
  have hnorm (x : Vec3) (_hx : x ≠ 0) : ‖u x‖ ≤ 1 * ‖x‖ ^ β := by rw [one_mul]; exact (norm_g l hβ x).le
  obtain ⟨B₁, _, B₂, _, hnormD⟩ := model_derivative_power_bounds l hβ
  have hu : MemLp u 2 (volume.restrict U) := memLp_two_of_power_bound hR (by linarith only [hβ])
    huc.continuousOn hnorm
  have hG : MemLp G 2 (volume.restrict U) := memLp_two_of_power_bound hR (by linarith only [hβ])
    hGc.continuousOn (fun x hx => (hnormD x hx).1)
  have hH : MemLp H 2 (volume.restrict U) := memLp_two_of_power_bound hR
    (by dsimp [β]; linarith only [hγ]) hHc (fun x hx => (hnormD x hx).2)
  have hUV : IsOpen (U ∩ V) := isOpen_ball.inter hV
  have huG := HasWeakFDerivOn.of_contDiffOn hUV (huc.mono inter_subset_right)
  have hGH := HasWeakFDerivOn.of_contDiffOn hUV (hGc.mono inter_subset_right)
  have hu₁ := integrable_inv_norm_mul_norm_of_bound hR (by linarith only [hβ]) huc.continuousOn hnorm
  have hG₁ := integrable_inv_norm_mul_norm_of_bound hR (by linarith only [hβ])
    hGc.continuousOn (fun x hx => (hnormD x hx).1)
  refine ⟨G, H, ⟨hu, hG, ?_⟩, ⟨hG, hH, ?_⟩⟩
  · exact hasWeakFDerivOn_ball_of_punctured (hu.integrable (by norm_num)) (hG.integrable (by norm_num)) hu₁ huG
  · exact hasWeakFDerivOn_ball_of_punctured (hG.integrable (by norm_num)) (hH.integrable (by norm_num)) hG₁ hGH

/-- The quadratic Sobolev threshold for the model map, on any ball centered at
the singularity. The positive homogeneity degree `1 − γ` lies in `(0, 1)`. -/
theorem model_memW22_iff (l : ℕ) {γ R : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (hR : 0 < R) :
    MemW2p 2 (ball (0 : Vec3) R) (g l (1 - γ)) ↔ γ < 1 / 2 :=
  ⟨gamma_lt_half_of_memW22_model l hγ hγ₁ hR, fun h => model_memW22_of_lt_half l h hR⟩

/-- Local `W²²` membership on `ℝ³`, expressed on all balls centered at zero,
is equivalent to `γ < 1/2` for the model. -/
theorem model_locally_memW22_iff (l : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    (∀ R : ℝ, 0 < R → MemW2p 2 (ball (0 : Vec3) R) (g l (1 - γ))) ↔ γ < 1 / 2 :=
  ⟨fun h => (model_memW22_iff l hγ hγ₁ zero_lt_one).mp (h 1 zero_lt_one),
    fun h _ hR => model_memW22_of_lt_half l h hR⟩

end FatSingularSets.ModelMap
