module

public import FatSingularSets.LocalStationarity
public import FatSingularSets.SobolevClosure
public import FatSingularSets.SobolevMollification

@[expose] public section

/-!
# Difference quotients for the Euler–Lagrange equation

The squared-cutoff test in the translated equation gives a local
Caccioppoli estimate for the gradient differences. The main estimate is
stated first in terms of the two matrix fields so its integration uses
exactly the Frobenius norm.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

/-- Translation difference without division by the step length. -/
def translationDifference {X Y : Type*} [Add X] [Sub Y] (h : X) (f : X → Y) (x : X) : Y :=
  f (x + h) - f x

/-- The derivative prescribed by the product rule for the squared-cutoff test. -/
noncomputable def cutoffDifferenceGradient {n N : ℕ} (η : Euclidean n → ℝ)
    (v : Euclidean n → Euclidean N) (K : Euclidean n → Euclidean n →L[ℝ] Euclidean N)
    (x : Euclidean n) : Euclidean n →L[ℝ] Euclidean N :=
  η x ^ 2 • K x + (2 * η x) • (fderiv ℝ η x).smulRight (v x)

/-- Pointwise Caccioppoli inequality obtained from the two flux inequalities,
with the derivative of the squared cutoff grouped into the test gradient. -/
private theorem flux_difference_young {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (Z Z' W : GradientMatrix N n) (η : ℝ) :
    (ν / 2) * ‖η • (Z' - Z)‖ ^ 2 ≤
      (fderiv ℝ F Z' - fderiv ℝ F Z) (η ^ 2 • (Z' - Z) + (2 * η) • W) +
        (2 * L ^ 2 / ν) * ‖W‖ ^ 2 := by
  let Q := fderiv ℝ F Z' - fderiv ℝ F Z
  let D := Z' - Z
  let a := ‖η • D‖
  let b := ‖W‖
  have hν := hF.1
  have hL : 0 ≤ L := hν.le.trans hF.2.1
  have hco := mul_le_mul_of_nonneg_left (hF.fderiv_sub_coercive Z Z') (sq_nonneg η)
  have hQ : ‖Q‖ ≤ L * ‖D‖ := hF.norm_fderiv_sub_le Z Z'
  have hbound : ‖Q W‖ ≤ L * ‖D‖ * b :=
    (Q.le_opNorm W).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hs : a = |η| * ‖D‖ := by dsimp only [a]; rw [norm_smul, Real.norm_eq_abs]
  have hcalc : ν * a ^ 2 ≤ η ^ 2 * Q D := by
    rw [hs, mul_pow, sq_abs]
    dsimp only [Q, D]
    nlinarith only [hco]
  have hcross : -((2 * η) * Q W) ≤ 2 * L * a * b := by
    calc
      _ ≤ |(2 * η) * Q W| := neg_le_abs _
      _ = 2 * |η| * ‖Q W‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
      _ ≤ 2 * |η| * (L * ‖D‖ * b) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 2 * L * a * b := by rw [hs]; ring
  have hyoung : 2 * L * a * b ≤ (ν / 2) * a ^ 2 + (2 * L ^ 2 / ν) * b ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * ν by positivity)).mp
    field_simp [hν.ne']
    nlinarith only [sq_nonneg (ν * a - 2 * L * b)]
  change (ν / 2) * a ^ 2 ≤ Q (η ^ 2 • D + (2 * η) • W) + (2 * L ^ 2 / ν) * b ^ 2
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [hcalc, hcross, hyoung]

/-- The integrated Caccioppoli inequality, whenever the translated equation
has been tested against the squared cutoff times the difference. -/
theorem caccioppoli_of_flux_difference_test {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Z Z' W : X → GradientMatrix N n} {η : X → ℝ}
    (hηD : MemLp (fun x => η x • (Z' x - Z x)) 2 μ) (hW : MemLp W 2 μ)
    (hQ : MemLp (fun x => fderiv ℝ F (Z' x) - fderiv ℝ F (Z x)) 2 μ)
    (hH : MemLp (fun x => η x ^ 2 • (Z' x - Z x) + (2 * η x) • W x) 2 μ)
    (hstat : (∫ x, (fderiv ℝ F (Z' x) - fderiv ℝ F (Z x))
      (η x ^ 2 • (Z' x - Z x) + (2 * η x) • W x) ∂μ) = 0) :
    (ν / 2) * (∫ x, ‖η x • (Z' x - Z x)‖ ^ 2 ∂μ) ≤
      (2 * L ^ 2 / ν) * (∫ x, ‖W x‖ ^ 2 ∂μ) := by
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
      (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
  let B : (GradientMatrix N n →L[ℝ] ℝ) →L[ℝ] GradientMatrix N n →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ _
  let Q (x : X) := fderiv ℝ F (Z' x) - fderiv ℝ F (Z x)
  let H (x : X) := η x ^ 2 • (Z' x - Z x) + (2 * η x) • W x
  let b := 2 * L ^ 2 / ν
  have hI : Integrable (fun x => Q x (H x)) μ :=
    memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hQ hH)
  have hηD₂ := MemLp.integrable_norm_pow (p := 2) hηD (by decide)
  have hW₂ := MemLp.integrable_norm_pow (p := 2) hW (by decide)
  have hpoint (x : X) : (ν / 2) * ‖η x • (Z' x - Z x)‖ ^ 2 ≤
      Q x (H x) + b * ‖W x‖ ^ 2 :=
    flux_difference_young hF (Z x) (Z' x) (W x) (η x)
  have h := integral_mono (hηD₂.const_mul (ν / 2)) (hI.add (hW₂.const_mul b)) hpoint
  change (∫ x, (ν / 2) * ‖η x • (Z' x - Z x)‖ ^ 2 ∂μ) ≤
    ∫ x, Q x (H x) + b * ‖W x‖ ^ 2 ∂μ at h
  rw [integral_const_mul, integral_add hI (hW₂.const_mul b), integral_const_mul] at h
  have hzero : (∫ x, Q x (H x) ∂μ) = 0 := hstat
  rwa [hzero, zero_add] at h

/-- Haar invariance transports local (L^p) data back from a translated
open set. -/
theorem memLp_comp_add_right_of_image {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {U : Set (Euclidean n)} (hU : IsOpen U) (h : Euclidean n) {p : ℝ≥0∞}
    {f : Euclidean n → Y} (hf : MemLp f p (volume.restrict ((· + h) '' U))) :
    MemLp (fun x => f (x + h)) p (volume.restrict U) := by
  let e := Homeomorph.addRight h
  have hUₕ : MeasurableSet (e '' U) := (e.isOpenMap U hU).measurableSet
  have hpres : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
    map_add_right_eq_self volume h⟩
  have hmap : Measure.map e (volume.restrict U) = volume.restrict (e '' U) := by
    ext S hS
    rw [Measure.map_apply e.continuous.measurable hS, Measure.restrict_apply
      (e.continuous.measurable hS), Measure.restrict_apply hS, ← hpres.map_eq,
      Measure.map_apply e.continuous.measurable (hS.inter hUₕ), preimage_inter,
      preimage_image_eq _ e.injective, hpres.map_eq]
  exact (hmap.symm ▸ hf).comp_of_map e.continuous.measurable.aemeasurable

/-- Local Sobolev data have (L^2) translation differences on relatively
compact sets whose translations also stay in the domain. -/
theorem HasLocalW12Gradient.translationDifference_memLp {n N : ℕ}
    {Ω U : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω) (h : Euclidean n) (hshift : (· + h) '' closure U ⊆ Ω) :
    MemLp (translationDifference h u) 2 (volume.restrict U) ∧
      MemLp (translationDifference h G) 2 (volume.restrict U) := by
  obtain ⟨hu₀, hG₀⟩ := hu.2 _ hUc hUΩ
  obtain ⟨hu₁, hG₁⟩ := hu.2 _ (hUc.image (continuous_id.add continuous_const)) hshift
  have hrestrict : volume.restrict U ≤ volume.restrict (closure U) :=
    Measure.restrict_mono subset_closure le_rfl
  have hrestrict' : volume.restrict ((· + h) '' U) ≤ volume.restrict ((· + h) '' closure U) :=
    Measure.restrict_mono (image_mono subset_closure) le_rfl
  exact ⟨(memLp_comp_add_right_of_image hU h (hu₁.mono_measure hrestrict')).sub
      (hu₀.mono_measure hrestrict),
    (memLp_comp_add_right_of_image hU h (hG₁.mono_measure hrestrict')).sub
      (hG₀.mono_measure hrestrict)⟩

private theorem negate_hasW12Gradient {n N : ℕ} {U : Set (Euclidean n)}
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 U u G) : HasW1pGradient 2 U (-u) (-G) := by
  have hw := hu.2.2
  refine ⟨hu.1.neg, hu.2.1.neg, hw.1.neg, hw.2.1.neg, ?_⟩
  intro ψ hψ v
  simp only [Pi.neg_apply, neg_apply, smul_neg, integral_neg]
  exact congrArg Neg.neg (hw.2.2 ψ hψ v)

/-- Weak gradients commute with the interior translation of a map. -/
theorem HasLocalW12Gradient.translate {n N : ℕ}
    {Ω U : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (h : Euclidean n) (hshift : (· + h) '' closure U ⊆ Ω) :
    HasW1pGradient 2 U (fun x => u (x + h)) (fun x => G (x + h)) := by
  let e := Homeomorph.addRight h
  obtain ⟨hu₁, hG₁⟩ := hu.2 _ (hUc.image e.continuous) hshift
  have hrestrict : volume.restrict ((· + h) '' U) ≤ volume.restrict ((· + h) '' closure U) :=
    Measure.restrict_mono (image_mono subset_closure) le_rfl
  have huLp := memLp_comp_add_right_of_image hU h (hu₁.mono_measure hrestrict)
  have hGLp := memLp_comp_add_right_of_image hU h (hG₁.mono_measure hrestrict)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine ⟨huLp, hGLp, locallyIntegrableOn_of_locallyIntegrable_restrict (huLp.locallyIntegrable hp),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hGLp.locallyIntegrable hp), ?_⟩
  intro ψ hψ v
  let ψₕ (x : Euclidean n) := ψ (x - h)
  have hψₕ : SmoothCompactlySupportedIn Ω ψₕ := by
    let e' := Homeomorph.subRight h
    refine ⟨hψ.1.comp (contDiff_id.sub contDiff_const), hψ.2.1.comp_homeomorph e', ?_⟩
    change tsupport (ψ ∘ e') ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro x hx
    exact hshift ⟨x - h, subset_closure (hψ.2.2 hx), sub_add_cancel _ _⟩
  have hpres : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
    map_add_right_eq_self volume h⟩
  have hDL (x : Euclidean n) : fderiv ℝ ψₕ (x + h) v = fderiv ℝ ψ x v := by
    rw [show fderiv ℝ ψₕ (x + h) = fderiv ℝ ψ (x + h - h) from fderiv_comp_sub h,
      add_sub_cancel_right]
  have hL := hpres.integral_comp e.measurableEmbedding (fun x => ψₕ x • G x v)
  have hR := hpres.integral_comp e.measurableEmbedding (fun x => fderiv ℝ ψₕ x v • u x)
  change (∫ x, ψ (x + h - h) • G (x + h) v) = ∫ x, ψₕ x • G x v at hL
  change (∫ x, fderiv ℝ ψₕ (x + h) v • u (x + h)) = ∫ x, fderiv ℝ ψₕ x v • u x at hR
  simp only [add_sub_cancel_right] at hL
  simp only [hDL] at hR
  rw [hL, hR]
  exact hu.1.2.2 _ hψₕ v

/-- The weak gradient of the difference of the minimizer is the difference
of its weak gradients on each interior subdomain supporting that translation. -/
theorem HasLocalW12Gradient.translationDifference {n N : ℕ}
    {Ω U : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUΩ : closure U ⊆ Ω) (h : Euclidean n) (hshift : (· + h) '' closure U ⊆ Ω) :
    HasW1pGradient 2 U (translationDifference h u) (translationDifference h G) := by
  obtain ⟨hu₀, hG₀⟩ := hu.2 _ hUc hUΩ
  have hrestrict : volume.restrict U ≤ volume.restrict (closure U) :=
    Measure.restrict_mono subset_closure le_rfl
  have hbase : HasW1pGradient 2 U u G :=
    ⟨hu₀.mono_measure hrestrict, hG₀.mono_measure hrestrict,
      hu.1.mono (subset_closure.trans hUΩ)⟩
  have htr := hu.translate hU hUc h hshift
  have huDiff : FatSingularSets.translationDifference h u = (fun x => u (x + h)) + -u :=
    funext fun _ => sub_eq_add_neg _ _
  have hGDiff : FatSingularSets.translationDifference h G = (fun x => G (x + h)) + -G :=
    funext fun _ => sub_eq_add_neg _ _
  rw [huDiff, hGDiff]
  exact htr.add (negate_hasW12Gradient hbase)

private theorem memLp_global_of_vanishes_off {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} {U : Set X} (hU : MeasurableSet U)
    {f : X → Y} {p : ℝ≥0∞} (hf : MemLp f p (μ.restrict U))
    (hzero : ∀ x ∉ U, f x = 0) : MemLp f p μ := by
  have he : U.indicator f = f := by
    classical
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, hzero x hx]
  rwa [← he, memLp_indicator_iff_restrict (p := p) (μ := μ) (f := f) hU.nullMeasurableSet]

/-- Weak product rule across the whole ambient space. A cutoff supported
inside the Sobolev domain makes the product and its gradient vanish outside. -/
theorem HasW1pGradient.smooth_cutoff_smul_global {n N : ℕ} {U : Set (Euclidean n)}
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 U u G) (hU : IsOpen U)
    {η : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η) :
    HasW1pGradient 2 univ (fun x => η x • u x)
      (fun x => η x • G x + (fderiv ℝ η x).smulRight (u x)) := by
  let μ : Measure (Euclidean n) := volume.restrict U
  let A : (Euclidean n →L[ℝ] ℝ) →L[ℝ] Euclidean N →L[ℝ] (Euclidean n →L[ℝ] Euclidean N) :=
    ContinuousLinearMap.smulRightL ℝ (Euclidean n) (Euclidean N)
  let H (x : Euclidean n) := η x • G x + (fderiv ℝ η x).smulRight (u x)
  let w (x : Euclidean n) := η x • u x
  have hηC := hη.1.continuous
  have hηD : Continuous (fderiv ℝ η) := hη.1.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hη.2.1.exists_bound_of_continuous hηC
  obtain ⟨C', hC'⟩ := (hη.2.1.fderiv ℝ).exists_bound_of_continuous hηD
  have hwLp : MemLp w 2 μ := hu.1.of_le_mul
    (hηC.aestronglyMeasurable.smul hu.1.aestronglyMeasurable)
    (.of_forall fun x => by
      change ‖η x • u x‖ ≤ C * ‖u x‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hηG : MemLp (fun x => η x • G x) 2 μ := hu.2.1.of_le_mul
    (hηC.aestronglyMeasurable.smul hu.2.1.aestronglyMeasurable)
    (.of_forall fun x => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hηDu : MemLp (fun x => (fderiv ℝ η x).smulRight (u x)) 2 μ := hu.1.of_le_mul
    (A.aestronglyMeasurable_comp₂ hηD.aestronglyMeasurable hu.1.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hC' x) (norm_nonneg _))
  have hHLp : MemLp H 2 μ := MemLp.add (p := 2) (μ := μ)
    (f := fun x => η x • G x) (g := fun x => (fderiv ℝ η x).smulRight (u x)) hηG hηDu
  have hw0 : ∀ x ∉ U, w x = 0 := by
    intro x hx
    have hη0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hη.2.2 h))
    change η x • u x = 0
    rw [hη0, zero_smul]
  have hH0 : ∀ x ∉ U, H x = 0 := by
    intro x hx
    have hη0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hη.2.2 h))
    have hηD0 : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (hη.2.2 (tsupport_fderiv_subset ℝ (f := η) h)))
    ext v
    simp [H, hη0, hηD0]
  have hwv := memLp_global_of_vanishes_off hU.measurableSet hwLp hw0
  have hHv := memLp_global_of_vanishes_off hU.measurableSet hHLp hH0
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine ⟨by simpa only [Measure.restrict_univ] using hwv,
    by simpa only [Measure.restrict_univ] using hHv,
    (hwv.locallyIntegrable hp).locallyIntegrableOn _, (hHv.locallyIntegrable hp).locallyIntegrableOn _, ?_⟩
  intro ψ hψ v
  let L (x : Euclidean n) := (η x * ψ x) • G x v
  let B (x : Euclidean n) := (ψ x * fderiv ℝ η x v) • u x
  let C₁ (x : Euclidean n) := (η x * fderiv ℝ ψ x v) • u x
  have htest : SmoothCompactlySupportedIn U (η * ψ) :=
    ⟨hη.1.mul hψ.1, hη.2.1.mul_right, tsupport_mul_subset_left.trans hη.2.2⟩
  have hηdv : Continuous (fun x => fderiv ℝ η x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hηD
  have hψdv : Continuous (fun x => fderiv ℝ ψ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hψ.1.continuous_fderiv (by simp))
  have hGl : LocallyIntegrableOn (fun x => G x v) U :=
    (ContinuousLinearMap.apply ℝ (Euclidean N) v).locallyIntegrableOn_comp hu.2.2.2.1
  have hL : Integrable L :=
    integrable_test_smul hGl htest.1.continuous htest.2.1 htest.2.2
  have hB : Integrable B := integrable_test_smul hu.2.2.1
    (hψ.1.continuous.mul hηdv) (hη.2.1.fderiv_apply ℝ v).mul_left
    (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ v).trans hη.2.2))
  have hC₁ : Integrable C₁ := integrable_test_smul hu.2.2.1
    (hηC.mul hψdv) hη.2.1.mul_right (tsupport_mul_subset_left.trans hη.2.2)
  have hprod (x : Euclidean n) :
      fderiv ℝ (η * ψ) x v = ψ x * fderiv ℝ η x v + η x * fderiv ℝ ψ x v := by
    rw [fderiv_mul (hη.1.differentiable (by simp)).differentiableAt
      (hψ.1.differentiable (by simp)).differentiableAt]
    simp [smul_eq_mul, add_comm]
  have htestEq := hu.2.2.2.2 (η * ψ) htest v
  simp_rw [hprod, add_smul] at htestEq
  change (∫ x, L x) = -(∫ x, B x + C₁ x) at htestEq
  rw [integral_add hB hC₁] at htestEq
  have hpoint (x : Euclidean n) : ψ x • H x v = L x + B x := by
    simp [H, L, B, smul_add, smul_smul, mul_comm]
  have hpoint' (x : Euclidean n) : fderiv ℝ ψ x v • w x = C₁ x := by
    simp [w, C₁, smul_smul, mul_comm]
  change (∫ x, ψ x • H x v) = -(∫ x, fderiv ℝ ψ x v • w x)
  simp_rw [hpoint, hpoint']
  rw [integral_add hL hB, htestEq]
  abel

/-- The squared-cutoff candidate has the prescribed weak derivative on the
whole ambient space. -/
theorem HasW1pGradient.cutoffDifference_global {n N : ℕ} {U : Set (Euclidean n)}
    {v : Euclidean n → Euclidean N} {K : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hv : HasW1pGradient 2 U v K) (hU : IsOpen U)
    {η : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η) :
    HasW1pGradient 2 univ (fun x => η x ^ 2 • v x) (cutoffDifferenceGradient η v K) := by
  have hη₂ : SmoothCompactlySupportedIn U (η * η) :=
    ⟨hη.1.mul hη.1, hη.2.1.mul_left, tsupport_mul_subset_left.trans hη.2.2⟩
  have hd : Differentiable ℝ η := hη.1.differentiable (by simp)
  have hd₂ (x : Euclidean n) : fderiv ℝ (η * η) x = (2 * η x) • fderiv ℝ η x := by
    rw [fderiv_mul hd.differentiableAt hd.differentiableAt, ← add_smul, two_mul]
  have hK (x : Euclidean n) :
      (η * η) x • K x + (fderiv ℝ (η * η) x).smulRight (v x) = cutoffDifferenceGradient η v K x := by
    ext y
    simp [cutoffDifferenceGradient, hd₂, pow_two, smul_smul, mul_comm, mul_left_comm]
  have hfun : (fun x => (η * η) x • v x) = (fun x => η x ^ 2 • v x) := by
    funext x
    simp [pow_two]
  rw [← hfun, ← funext hK]
  exact hv.smooth_cutoff_smul_global hU hη₂

/-- The compact support of the squared cutoff provides the zero trace
required by the translated stationarity theorem. -/
theorem HasW1pGradient.cutoffDifference_zero {n N : ℕ} {U : Set (Euclidean n)}
    {v : Euclidean n → Euclidean N} {K : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hv : HasW1pGradient 2 U v K) (hU : IsOpen U)
    {η : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η) :
    HasW1pZeroGradient 2 U (fun x => η x ^ 2 • v x) (cutoffDifferenceGradient η v K) := by
  have hs : tsupport (fun x => η x ^ 2 • v x) ⊆ tsupport η := closure_mono (by
    intro x hx
    by_contra hn
    exact hx (by simp [notMem_support.mp hn]))
  exact (hv.cutoffDifference_global hU hη).hasW12ZeroGradient_of_hasCompactSupport hU
    (hη.2.1.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hη.2.2)

/-- The interior Caccioppoli estimate for the translated gradient. Its
admissibility input is the squared cutoff times the difference of the
minimizer, together with the derivative prescribed by the product rule. -/
theorem IsLocalMinimizer.caccioppoli_translationDifference {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (h : Euclidean n) (hshift : (· + h) '' closure U ⊆ Ω)
    {η : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η)
    {B : ℝ} (hB' : ∀ x, ‖fderiv ℝ η x‖ ≤ B)
    (htest : HasW1pZeroGradient 2 U (fun x => η x ^ 2 • translationDifference h u x)
      (cutoffDifferenceGradient η (translationDifference h u) (translationDifference h G))) :
    (ν / 2) * (∫ x in U, ‖η x • gradientMatrix (translationDifference h G x)‖ ^ 2) ≤
      (2 * L ^ 2 / ν) * (‖gradientMatrixCLM n N‖ * B) ^ 2 *
        (∫ x in U, ‖translationDifference h u x‖ ^ 2) := by
  let μ : Measure (Euclidean n) := volume.restrict U
  let M := gradientMatrixCLM n N
  let Z (x : Euclidean n) := M (G x)
  let Z' (x : Euclidean n) := M (G (x + h))
  let v := translationDifference h u
  let W (x : Euclidean n) := M ((fderiv ℝ η x).smulRight (v x))
  let K := cutoffDifferenceGradient η v (translationDifference h G)
  have hG : MemLp G 2 μ := ((hmin.1.2 _ hUc hUΩ).2).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hZ : MemLp Z 2 μ := hG.continuousLinearMap_comp M
  have hZ' : MemLp Z' 2 μ := by
    have hG' := (hmin.1.2 _ (hUc.image (continuous_id.add continuous_const)) hshift).2
    exact (memLp_comp_add_right_of_image hU h
      (hG'.mono_measure (Measure.restrict_mono (image_mono subset_closure) le_rfl))).continuousLinearMap_comp M
  have hdZ (x : Euclidean n) : Z' x - Z x = M (translationDifference h G x) := by
    exact (M.map_sub _ _).symm
  let D (x : Euclidean n) := Z' x - Z x
  have hD : MemLp D 2 μ := hZ'.sub hZ
  obtain ⟨hv, _⟩ := hmin.1.translationDifference_memLp hU hUc hUΩ h hshift
  obtain ⟨C, hC⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
  have hηD : MemLp (fun x => η x • D x) 2 μ :=
    hD.of_le_mul (hη.1.continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_smul]; gcongr; exact hC x)
  have hDη : Continuous (fderiv ℝ η) := hη.1.continuous_fderiv (by simp)
  let E := Euclidean n
  let Y := Euclidean N
  let A : (E →L[ℝ] ℝ) →L[ℝ] Y →L[ℝ] (E →L[ℝ] Y) :=
    ContinuousLinearMap.smulRightL ℝ E Y
  have hmeas : AEStronglyMeasurable W μ := M.continuous.comp_aestronglyMeasurable
    (A.aestronglyMeasurable_comp₂ hDη.aestronglyMeasurable hv.aestronglyMeasurable)
  have hWbound (x : Euclidean n) : ‖W x‖ ≤ (‖M‖ * B) * ‖v x‖ := by
    calc
      _ ≤ ‖M‖ * ‖(fderiv ℝ η x).smulRight (v x)‖ := M.le_opNorm _
      _ = ‖M‖ * (‖fderiv ℝ η x‖ * ‖v x‖) := by rw [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact hB' x
  have hW : MemLp W 2 μ := hv.of_le_mul hmeas (.of_forall hWbound)
  have hdf := hF.2.2.1.continuous_fderiv (by simp)
  have hQ : MemLp (fun x => fderiv ℝ F (Z' x) - fderiv ℝ F (Z x)) 2 μ :=
    hD.of_le_mul ((hdf.comp_aestronglyMeasurable hZ'.aestronglyMeasurable).sub
      (hdf.comp_aestronglyMeasurable hZ.aestronglyMeasurable))
      (.of_forall fun x => hF.norm_fderiv_sub_le (Z x) (Z' x))
  have hK (x : Euclidean n) : M (K x) = η x ^ 2 • D x + (2 * η x) • W x := by
    change M (η x ^ 2 • translationDifference h G x + (2 * η x) • (fderiv ℝ η x).smulRight (v x)) = _
    rw [map_add, map_smul, map_smul, ← hdZ]
  have hH : MemLp (fun x => η x ^ 2 • D x + (2 * η x) • W x) 2 μ := by
    simpa only [← hK] using htest.1.2.1.continuousLinearMap_comp M
  have hstat := hmin.stationary_flux_difference_on_W12Zero hF hΩ hU hUc hUΩ h hshift htest
  change (∫ x, (fderiv ℝ F (Z' x) - fderiv ℝ F (Z x)) (M (K x)) ∂μ) = 0 at hstat
  simp_rw [hK] at hstat
  have hCacc := caccioppoli_of_flux_difference_test hF hηD hW hQ hH hstat
  change (ν / 2) * (∫ x, ‖η x • M (translationDifference h G x)‖ ^ 2 ∂μ) ≤ _
  simp_rw [← hdZ]
  refine hCacc.trans ?_
  have hbound : (∫ x, ‖W x‖ ^ 2 ∂μ) ≤ (‖M‖ * B) ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (MemLp.integrable_norm_pow (p := 2) hW (by decide))
      ((MemLp.integrable_norm_pow (p := 2) hv (by decide)).const_mul _) (fun x => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hWbound x) _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by have := hF.1; positivity)

/-- Interior Caccioppoli for the exact local minimizer predicate. The cutoff
variation is admissible by compact-support Sobolev approximation. -/
theorem IsLocalMinimizer.caccioppoli_difference {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (h : Euclidean n) (hshift : (· + h) '' closure U ⊆ Ω)
    {η : Euclidean n → ℝ} (hη : SmoothCompactlySupportedIn U η)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ η x‖ ≤ B) :
    (ν / 2) * (∫ x in U, ‖η x • gradientMatrix (translationDifference h G x)‖ ^ 2) ≤
      (2 * L ^ 2 / ν) * (‖gradientMatrixCLM n N‖ * B) ^ 2 *
        (∫ x in U, ‖translationDifference h u x‖ ^ 2) :=
  hmin.caccioppoli_translationDifference hF hΩ hU hUc hUΩ h hshift hη hB
    ((hmin.1.translationDifference hU hUc hUΩ h hshift).cutoffDifference_zero hU hη)

end FatSingularSets
