module

public import FatSingularSets.EnergyGap
public import FatSingularSets.StationarityDensity
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# First variation of local minimizers

Smooth compactly supported tests are admissible for the local Dirichlet
class. The energy comparison and the upper quadratic tangent estimate
then give the Euler–Lagrange identity for the exact local minimizer predicate.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

private theorem integrand_upper_tangent {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (Z W : GradientMatrix N n) :
    F (Z + W) ≤ F Z + fderiv ℝ F Z W + (L / 2) * ‖W‖ ^ 2 := by
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have h := quadratic_tangent_le_of_hessian_lower_bound (F := -F) hC2.neg (ν := -L)
    (fun z ξ => by
      change -L * ‖ξ‖ ^ 2 ≤ iteratedFDeriv ℝ 2 (-F) z (fun _ => ξ)
      rw [iteratedFDeriv_neg_apply, neg_apply, neg_mul, neg_le_neg_iff]
      exact (hF.2.2.2 z ξ).2) Z (Z + W)
  simp only [Pi.neg_apply, fderiv_neg, neg_apply, add_sub_cancel_left] at h
  linarith only [h]

private theorem integrable_integrand_of_memLp_finite {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Z : X → GradientMatrix N n} (hZ : MemLp Z 2 μ) : Integrable (fun x => F (Z x)) μ := by
  let ℓ := fderiv ℝ F 0
  let b (x : X) := F 0 + ℓ (Z x)
  have hb : Integrable b μ := (integrable_const _).add
    ((hZ.continuousLinearMap_comp ℓ).integrable (by norm_num))
  have hQ : Integrable (fun x => (L / 2) * ‖Z x‖ ^ 2) μ :=
    (MemLp.integrable_norm_pow (p := 2) hZ (by decide)).const_mul _
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  apply (hb.norm.add hQ).mono' (hF.2.2.1.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  have hlo := quadratic_tangent_le_of_hessian_lower_bound hC2
    (fun z ξ => (hF.2.2.2 z ξ).1) 0 (Z x)
  have hhi := integrand_upper_tangent hF 0 (Z x)
  simp only [sub_zero] at hlo
  simp only [zero_add] at hhi
  have hpos : 0 ≤ ν * ‖Z x‖ ^ 2 / 2 := by have := hF.1; positivity
  have hpos' : 0 ≤ (L / 2) * ‖Z x‖ ^ 2 := by have := hF.1.trans_le hF.2.1; positivity
  simp only [Pi.add_apply, Real.norm_eq_abs]
  change |F (Z x)| ≤ |b x| + (L / 2) * ‖Z x‖ ^ 2
  apply abs_le.mpr
  dsimp only [b, ℓ]
  constructor
  · linarith only [hlo, hpos, hpos', neg_abs_le (F 0 + fderiv ℝ F 0 (Z x))]
  · linarith only [hhi, le_abs_self (F 0 + fderiv ℝ F 0 (Z x))]

/-- Smooth compactly supported functions have zero trace in the precise
Sobolev sense used in the Dirichlet test class. -/
theorem SmoothCompactlySupportedIn.hasW12ZeroGradient {n N : ℕ}
    {U : Set (Euclidean n)} (hU : IsOpen U) {φ : Euclidean n → Euclidean N}
    (hφ : SmoothCompactlySupportedIn U φ) : HasW1pZeroGradient 2 U φ (fderiv ℝ φ) := by
  have h₁ : ContDiff ℝ 1 φ := hφ.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hφLp : MemLp φ 2 (volume.restrict U) :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hDLp : MemLp (fderiv ℝ φ) 2 (volume.restrict U) :=
    (h₁.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hφ.2.1.fderiv ℝ)
  refine ⟨⟨hφLp, hDLp, HasWeakFDerivOn.of_contDiffOn hU h₁.contDiffOn⟩, ?_⟩
  intro ε hε
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [sub_self, eLpNorm_zero (ε := Euclidean N)]
    exact hε
  · rw [sub_self, eLpNorm_zero (ε := Euclidean n →L[ℝ] Euclidean N)
      (μ := (volume : Measure (Euclidean n)).restrict U) (p := 2)]
    exact hε

private theorem smooth_test_smul {n N : ℕ} {U : Set (Euclidean n)}
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn U φ) (t : ℝ) :
    SmoothCompactlySupportedIn U (t • φ) :=
  ⟨hφ.1.const_smul t, hφ.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => t) φ).trans hφ.2.2⟩

private theorem first_variation_zero_of_minimum {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Z W : X → GradientMatrix N n} (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ)
    (hmin : ∀ t : ℝ, (∫ x, F (Z x) ∂μ) ≤ ∫ x, F (Z x + t • W x) ∂μ) :
    Integrable (fun x => fderiv ℝ F (Z x) (W x)) μ ∧
      (∫ x, fderiv ℝ F (Z x) (W x) ∂μ) = 0 := by
  let q (x : X) := fderiv ℝ F (Z x) (W x)
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hFi := integrable_integrand_of_memLp_finite hF hZ
  have hPlus := integrable_integrand_of_memLp_finite hF (hZ.add hW)
  have hMinus := integrable_integrand_of_memLp_finite hF (hZ.sub hW)
  have hW₂ : Integrable (fun x => ‖W x‖ ^ 2) μ :=
    MemLp.integrable_norm_pow (p := 2) hW (by decide)
  have hq : Integrable q μ := by
    apply ((hFi.norm.add hPlus.norm).add hMinus.norm).mono'
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
        ((hC2.continuous_fderiv (by norm_num)).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
        hW.aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
      change |q x| ≤ |F (Z x)| + |F (Z x + W x)| + |F (Z x - W x)|
      have hlo := quadratic_tangent_le_of_hessian_lower_bound hC2
        (fun z ξ => (hF.2.2.2 z ξ).1) (Z x) (Z x + W x)
      have hhi := quadratic_tangent_le_of_hessian_lower_bound hC2
        (fun z ξ => (hF.2.2.2 z ξ).1) (Z x) (Z x - W x)
      rw [add_sub_cancel_left] at hlo
      rw [sub_sub_cancel_left, map_neg, norm_neg] at hhi
      have hp : 0 ≤ ν * ‖W x‖ ^ 2 / 2 := by have := hF.1; positivity
      dsimp only [q]
      apply abs_le.mpr
      constructor
      · linarith only [hhi, hp, neg_abs_le (F (Z x)), le_abs_self (F (Z x - W x)),
          abs_nonneg (F (Z x + W x))]
      · linarith only [hlo, hp, neg_abs_le (F (Z x)), le_abs_self (F (Z x + W x)),
          abs_nonneg (F (Z x - W x))]
  let a := ∫ x, q x ∂μ
  let b := (L / 2) * ∫ x, ‖W x‖ ^ 2 ∂μ
  have hpoly (t : ℝ) : 0 ≤ t * a + b * t ^ 2 := by
    have ht : Integrable (fun x => F (Z x + t • W x)) μ :=
      integrable_integrand_of_memLp_finite hF (hZ.add (hW.const_smul t))
    have hp : ∀ x, F (Z x + t • W x) ≤ F (Z x) + t * q x + ((L / 2) * t ^ 2) * ‖W x‖ ^ 2 := by
      intro x
      have h := integrand_upper_tangent hF (Z x) (t • W x)
      rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
      dsimp only [q]
      linarith only [h]
    have hi := integral_mono ht ((hFi.add (hq.const_mul t)).add (hW₂.const_mul _)) hp
    change (∫ x, F (Z x + t • W x) ∂μ) ≤
      ∫ x, F (Z x) + t * q x + ((L / 2) * t ^ 2) * ‖W x‖ ^ 2 ∂μ at hi
    have hsplit : (∫ x, F (Z x) + t * q x + ((L / 2) * t ^ 2) * ‖W x‖ ^ 2 ∂μ) =
        (∫ x, F (Z x) ∂μ) + t * (∫ x, q x ∂μ) + (L / 2 * t ^ 2) * (∫ x, ‖W x‖ ^ 2 ∂μ) := by
      calc
        _ = (∫ x, F (Z x) + t * q x ∂μ) + (∫ x, (L / 2 * t ^ 2) * ‖W x‖ ^ 2 ∂μ) :=
          integral_add (hFi.add (hq.const_mul t)) (hW₂.const_mul ((L / 2) * t ^ 2))
        _ = _ := by rw [integral_add hFi (hq.const_mul t), integral_const_mul, integral_const_mul]
    rw [hsplit] at hi
    dsimp only [a, b]
    linarith only [hmin t, hi]
  let P (t : ℝ) := t * a + b * t ^ 2
  have hlocal : IsLocalMin P 0 := Eventually.of_forall (fun t => by simpa [P] using hpoly t)
  have hder : HasDerivAt P a 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const a).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul b)) using 1 <;> first | rfl | simp
  exact ⟨hq, hlocal.hasDerivAt_eq_zero hder⟩

/-- The Euler–Lagrange identity on every open relatively compact subdomain,
for the exact predicates defining the class in Corollary 1.2. -/
theorem IsLocalMinimizer.stationary_integrable_on_smooth {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn U φ) :
    IntegrableOn (fun x => fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) U ∧
      (∫ x in U, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  let μ : Measure (Euclidean n) := volume.restrict U
  have hvol : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top hUc.measure_lt_top.ne (measure_mono subset_closure))
  let M := gradientMatrixCLM n N
  let Z (x : Euclidean n) := M (G x)
  let W (x : Euclidean n) := M (fderiv ℝ φ x)
  have hG : MemLp G 2 μ := ((hmin.1.2 (closure U) hUc hUΩ).2).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hZ : MemLp Z 2 μ := hG.continuousLinearMap_comp M
  have hW : MemLp W 2 μ := (hφ.hasW12ZeroGradient hU).1.2.1.continuousLinearMap_comp M
  apply first_variation_zero_of_minimum hF hZ hW
  intro t
  have hvar := (smooth_test_smul hφ t).hasW12ZeroGradient hU
  rw [fderiv_const_smul_field] at hvar
  have hE := hmin.2 U hU hUc hUΩ (t • φ) (t • fderiv ℝ φ) hvar
  have hPoint (x : Euclidean n) : gradientMatrix ((G + t • fderiv ℝ φ) x) = Z x + t • W x := by
    change M (G x + t • fderiv ℝ φ x) = _
    rw [map_add, map_smul]
  change (∫ x, F (Z x) ∂μ) ≤ ∫ x, F (gradientMatrix ((G + t • fderiv ℝ φ) x)) ∂μ at hE
  simpa only [hPoint] using hE

/-- The first variation vanishes for smooth tests on relatively compact
open subdomains. -/
theorem IsLocalMinimizer.stationary_on_smooth {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn U φ) :
    (∫ x in U, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) = 0 :=
  (hmin.stationary_integrable_on_smooth hF hU hUc hUΩ hφ).2

/-- The weak Euler–Lagrange equation for smooth compactly supported tests on
the full open domain, including unbounded domains. -/
theorem IsLocalMinimizer.stationary_integrable {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ) :
    Integrable (fun x => fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) ∧
      (∫ x, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  obtain ⟨W, hW, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hφ.2.1
  obtain ⟨U, hU, hKU, hUc⟩ := hφ.2.1.exists_isOpen_closure_subset
    ((hΩ.inter hW).mem_nhdsSet.2 (subset_inter hφ.2.2 hKW))
  have hUcomp : IsCompact (closure U) := hWc.of_isClosed_subset isClosed_closure
    (hUc.trans (inter_subset_right.trans subset_closure))
  have h := hmin.stationary_integrable_on_smooth hF hU hUcomp (hUc.trans inter_subset_left)
    ⟨hφ.1, hφ.2.1, hKU⟩
  let q (x : Euclidean n) := fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))
  have hz : ∀ x ∉ U, q x = 0 := by
    intro x hx
    have hzero : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hKU (tsupport_fderiv_subset ℝ (f := φ) hx')))
    change (fderiv ℝ F (gradientMatrix (G x))) (gradientMatrixCLM n N (fderiv ℝ φ x)) = 0
    rw [hzero, map_zero, map_zero]
  refine ⟨(integrableOn_iff_integrable_of_support_subset (s := U) (f := q)
    (fun x hx => by by_contra hn; exact hx (hz x hn))).mp h.1, ?_⟩
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans h.2

/-- Local minimality implies stationarity against every smooth compactly
supported test on the domain. -/
theorem IsLocalMinimizer.stationary {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ) :
    (∫ x, fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))) = 0 :=
  (hmin.stationary_integrable hF hΩ hφ).2

/-- Translated tests give the discrete Euler–Lagrange equation for the
difference of the flux at two points. The admissibility condition is that
the test support and its translate both lie in the domain. -/
theorem IsLocalMinimizer.stationary_flux_difference {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ)
    (h : Euclidean n) (hshift : ∀ y ∈ tsupport φ, y + h ∈ Ω) :
    (∫ x, (fderiv ℝ F (gradientMatrix (G (x + h))) - fderiv ℝ F (gradientMatrix (G x)))
      (gradientMatrix (fderiv ℝ φ x))) = 0 := by
  let ψ (x : Euclidean n) := φ (x - h)
  let e := Homeomorph.subRight h
  have hψ : SmoothCompactlySupportedIn Ω ψ := by
    refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const), hφ.2.1.comp_homeomorph e, ?_⟩
    change tsupport (φ ∘ e) ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have hx' := hshift (x - h) hx
    simpa only [sub_add_cancel] using hx'
  let Q (x : Euclidean n) := fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))
  let R (x : Euclidean n) := fderiv ℝ F (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ ψ x))
  let Rₕ (x : Euclidean n) := fderiv ℝ F (gradientMatrix (G (x + h)))
    (gradientMatrix (fderiv ℝ φ x))
  have hQ : Integrable Q ∧ (∫ x, Q x) = 0 := hmin.stationary_integrable hF hΩ hφ
  have hR : Integrable R ∧ (∫ x, R x) = 0 := hmin.stationary_integrable hF hΩ hψ
  have htranslate : R ∘ (· + h) = Rₕ := by
    funext x
    change fderiv ℝ F (gradientMatrix (G (x + h))) (gradientMatrix (fderiv ℝ ψ (x + h))) = _
    rw [show fderiv ℝ ψ (x + h) = fderiv ℝ φ (x + h - h) from fderiv_comp_sub h,
      add_sub_cancel_right]
  have hpres : MeasurePreserving (· + h) volume volume :=
    ⟨measurable_add_const h, map_add_right_eq_self volume h⟩
  have hRₕ : Integrable Rₕ := htranslate ▸ hpres.integrable_comp_of_integrable hR.1
  have hRₕ₀ : (∫ x, Rₕ x) = 0 := by
    rw [← htranslate]
    exact (hpres.integral_comp (Homeomorph.addRight h).measurableEmbedding R).trans hR.2
  simp only [sub_apply]
  change (∫ x, Rₕ x - Q x) = 0
  rw [integral_sub hRₕ hQ.1, hRₕ₀, hQ.2, sub_zero]

/-- Subtracting the tangent plane at a point and translating to the origin
gives the integrand used to compare nearby flux values. -/
noncomputable def recenterIntegrand {n N : ℕ} (F : GradientMatrix N n → ℝ)
    (z : GradientMatrix N n) (w : GradientMatrix N n) : ℝ :=
  F (z + w) - F z - fderiv ℝ F z w

theorem fderiv_recenterIntegrand {n N : ℕ} {F : GradientMatrix N n → ℝ}
    (hF : Differentiable ℝ F) (z w : GradientMatrix N n) :
    fderiv ℝ (recenterIntegrand F z) w = fderiv ℝ F (z + w) - fderiv ℝ F z := by
  have hsh : Differentiable ℝ (fun w => F (z + w)) :=
    hF.comp ((differentiable_const z).add differentiable_id)
  have h := (hsh.differentiableAt (x := w)).hasFDerivAt.sub_const (F z)
  exact (h.sub (fderiv ℝ F z).hasFDerivAt).fderiv.trans (by rw [fderiv_comp_add_left])

/-- Recentered integrands preserve exactly the two Hessian constants and are
normalized at the origin. -/
theorem IsUniformlyConvexIntegrand.recenter {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (z : GradientMatrix N n) :
    IsUniformlyConvexIntegrand ν L (recenterIntegrand F z) ∧
      recenterIntegrand F z 0 = 0 ∧ fderiv ℝ (recenterIntegrand F z) 0 = 0 := by
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hd := hC2.differentiable (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ F) :=
    (hC2.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)
  have hsh : Differentiable ℝ (fun w => fderiv ℝ F (z + w)) :=
    hdiff.comp ((differentiable_const z).add differentiable_id)
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (recenterIntegrand F z) :=
    ((hF.2.2.1.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
      (fderiv ℝ F z).contDiff
  have hfd : fderiv ℝ (recenterIntegrand F z) =
      fun w => fderiv ℝ F (z + w) - fderiv ℝ F z :=
    funext (fderiv_recenterIntegrand hd z)
  have hessian (w : GradientMatrix N n) :
      fderiv ℝ (fderiv ℝ (recenterIntegrand F z)) w = fderiv ℝ (fderiv ℝ F) (z + w) := by
    rw [hfd, fderiv_fun_sub hsh.differentiableAt (differentiableAt_const (fderiv ℝ F z)), fderiv_fun_const,
      Pi.zero_apply, sub_zero, fderiv_comp_add_left]
  refine ⟨⟨hF.1, hF.2.1, hsmooth, ?_⟩, by simp [recenterIntegrand], ?_⟩
  · intro w ξ
    simpa only [iteratedFDeriv_two_apply, hessian] using hF.2.2.2 (z + w) ξ
  · simp [hfd]

/-- The derivative of the integrand is globally Lipschitz with its upper
Hessian constant. -/
theorem IsUniformlyConvexIntegrand.norm_fderiv_sub_le {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (z w : GradientMatrix N n) :
    ‖fderiv ℝ F w - fderiv ℝ F z‖ ≤ L * ‖w - z‖ := by
  obtain ⟨hRec, hzero, hder⟩ := hF.recenter z
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have h := normalized_integrand_derivative_norm_le hRec hzero hder (w - z)
  rwa [fderiv_recenterIntegrand (hC2.differentiable (by norm_num)), add_comm z,
    sub_add_cancel] at h

/-- The flux difference in the direction of the gradient increment controls
its squared norm with the lower Hessian constant. -/
theorem IsUniformlyConvexIntegrand.fderiv_sub_coercive {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    (z w : GradientMatrix N n) :
    ν * ‖w - z‖ ^ 2 ≤ (fderiv ℝ F w - fderiv ℝ F z) (w - z) := by
  have hC2 : ContDiff ℝ 2 F := hF.2.2.1.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hlo := quadratic_tangent_le_of_hessian_lower_bound hC2 (fun z ξ => (hF.2.2.2 z ξ).1) z w
  have hhi := quadratic_tangent_le_of_hessian_lower_bound hC2 (fun z ξ => (hF.2.2.2 z ξ).1) w z
  rw [← neg_sub w z, map_neg, norm_neg] at hhi
  rw [sub_apply]
  linarith only [hlo, hhi]

/-- On an interior subdomain whose translate also stays in the domain, the
discrete flux identity extends to zero-trace Sobolev tests. -/
theorem IsLocalMinimizer.stationary_flux_difference_on_W12Zero {n N : ℕ} {ν L : ℝ}
    {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω U : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (h : Euclidean n) (hshift : (· + h) '' closure U ⊆ Ω)
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasW1pZeroGradient 2 U φ H) :
    (∫ x in U, (fderiv ℝ F (gradientMatrix (G (x + h))) - fderiv ℝ F (gradientMatrix (G x)))
      (gradientMatrix (H x))) = 0 := by
  let e := Homeomorph.addRight h
  let μ : Measure (Euclidean n) := volume.restrict U
  let M := gradientMatrixCLM n N
  let Z (x : Euclidean n) := M (G x)
  let Zₕ (x : Euclidean n) := M (G (x + h))
  let Q (x : Euclidean n) := fderiv ℝ F (Zₕ x) - fderiv ℝ F (Z x)
  have hG : MemLp G 2 μ := ((hmin.1.2 (closure U) hUc hUΩ).2).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  have hZ : MemLp Z 2 μ := hG.continuousLinearMap_comp M
  have hUₕ : MeasurableSet (e '' U) := (e.isOpenMap U hU).measurableSet
  have hpres : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
    map_add_right_eq_self volume h⟩
  have hmap : Measure.map e μ = volume.restrict (e '' U) := by
    ext S hS
    rw [Measure.map_apply e.continuous.measurable hS, Measure.restrict_apply
      (e.continuous.measurable hS), Measure.restrict_apply hS, ← hpres.map_eq,
      Measure.map_apply e.continuous.measurable (hS.inter hUₕ), preimage_inter,
      preimage_image_eq _ e.injective, hpres.map_eq]
  have hG' : MemLp G 2 (volume.restrict (e '' U)) :=
    ((hmin.1.2 _ (hUc.image e.continuous) hshift).2).mono_measure
      (Measure.restrict_mono (image_mono subset_closure) le_rfl)
  have hGₕ : MemLp (G ∘ e) 2 μ :=
    ((hmap.symm ▸ hG').comp_of_map e.continuous.measurable.aemeasurable)
  have hZₕ : MemLp Zₕ 2 μ := hGₕ.continuousLinearMap_comp M
  have hcf := hF.2.2.1.continuous_fderiv (by simp)
  have hQ : MemLp Q 2 μ := (hZₕ.sub hZ).of_le_mul
    ((hcf.comp_aestronglyMeasurable hZₕ.aestronglyMeasurable).sub
      (hcf.comp_aestronglyMeasurable hZ.aestronglyMeasurable))
    (.of_forall fun x => hF.norm_fderiv_sub_le (Z x) (Zₕ x))
  apply stationary_on_W12Zero_of_smooth hQ ?_ hφ
  intro ψ hψ
  have hψΩ : SmoothCompactlySupportedIn Ω ψ :=
    ⟨hψ.1, hψ.2.1, hψ.2.2.trans (subset_closure.trans hUΩ)⟩
  have hshiftψ (x : Euclidean n) (hx : x ∈ tsupport ψ) : x + h ∈ Ω :=
    hshift ⟨x, subset_closure (hψ.2.2 hx), rfl⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hmin.stationary_flux_difference hF hΩ hψΩ h hshiftψ
  · intro x hx
    have hzero : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (hψ.2.2 (tsupport_fderiv_subset ℝ (f := ψ) hx')))
    change Q x (M (fderiv ℝ ψ x)) = 0
    rw [hzero, map_zero, map_zero]

end FatSingularSets
