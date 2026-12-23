module

public import FatSingularSets.TranslationBound
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Weak differentiation from bounded difference quotients

The weak-star compactness of the dual ball of an L² Hilbert space, and
Riesz representation, give an L² representative of a directional
derivative. Its test identity comes from translating the test function.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

namespace FatSingularSets

private theorem exists_limit_of_bounded_pairings {I E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : Filter I) [l.NeBot] (u : I → E) (C : ℝ)
    (hu : ∀ᶠ i in l, ‖u i‖ ≤ C) :
    ∃ w : E, ∀ b : E, ∀ a : ℝ,
      Tendsto (fun i => ⟪u i, b⟫_ℝ) l (𝓝 a) → ⟪w, b⟫_ℝ = a := by
  let q (i : I) := (InnerProductSpace.toDual ℝ E (u i)).toWeakDual
  have hq : ∀ᶠ i in l, q i ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) C := by
    filter_upwards [hu] with i hi
    simpa [q, mem_closedBall_zero_iff] using hi
  have hcomp := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) C
  obtain ⟨z, _, hz⟩ := hcomp.exists_mapClusterPt_of_frequently hq.frequently
  let w := (InnerProductSpace.toDual ℝ E).symm z.toStrongDual
  refine ⟨w, ?_⟩
  intro b a ht
  have hf : Tendsto (fun f : WeakDual ℝ E => f b) (Filter.map q l) (𝓝 a) := by
    rw [tendsto_map'_iff]
    change Tendsto (fun i => ⟪u i, b⟫_ℝ) l (𝓝 a)
    exact ht
  have hp := hz.clusterPt.map (WeakDual.eval_continuous b).continuousAt hf
  simpa only [w, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply] using eq_of_nhds_neBot hp

section Directions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ X] [CompleteSpace Y] in
private theorem tendsto_integral_differencePairing {f : X → Y} (hf : Integrable f)
    {ψ : X → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
    (v : X) (a : Y) :
    Tendsto (fun t : ℝ => ∫ x, ⟪t⁻¹ • translationDifference (t • v) f x, ψ x • a⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(∫ x, fderiv ℝ ψ x v * ⟪f x, a⟫_ℝ))) := by
  let L : Y →L[ℝ] ℝ := (innerSL ℝ).flip a
  let b (y : X) := L (f y)
  let P (t : ℝ) (y : X) := ψ (y - t • v) * b y
  let P' (t : ℝ) (y : X) := -fderiv ℝ ψ (y - t • v) v * b y
  have hb : Integrable b := L.integrable_comp hf
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hdC := hψ₁.continuous_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous hdC
  obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hPI (t : ℝ) : Integrable (P t) := hb.bdd_mul
    ((hψ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (.of_forall fun _ => hC _)
  have hdP (t : ℝ) (y : X) : HasDerivAt (P · y) (P' t y) t := by
    have hl : HasDerivAt (fun s : ℝ => y - s • v) (-v) t := by
      convert (hasDerivAt_const t y).sub ((hasDerivAt_id t).smul_const v) using 1 <;>
        first | rfl | simp
    convert (((hψ₁.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hl).mul_const (b y))
      using 1 <;> first | rfl | simp [P']
  have hbound (y : X) (t : ℝ) : ‖P' t y‖ ≤ (B * ‖v‖) * ‖b y‖ := by
    dsimp only [P']
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ ψ (y - t • v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))) (norm_nonneg _)
  have hP'm : AEStronglyMeasurable (P' 0) volume :=
    (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hdC.comp (continuous_id.sub continuous_const))).neg.aestronglyMeasurable).mul hb.aestronglyMeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := 0)
    (F := P) (F' := P') univ_mem (.of_forall fun t => (hPI t).aestronglyMeasurable) (hPI 0)
    hP'm (.of_forall fun y t _ => hbound y t) (hb.norm.const_mul (B * ‖v‖))
    (.of_forall fun y t _ => hdP t y)).2.tendsto_slope_zero_right
  have htarget : (∫ y, P' 0 y) = -(∫ y, fderiv ℝ ψ y v * ⟪f y, a⟫_ℝ) := by
    simp only [P', zero_smul, sub_zero, neg_mul, integral_neg]
    rfl
  rw [htarget] at hd
  convert hd using 1
  funext t
  let e := Homeomorph.addRight (t • v)
  have hpres : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
    map_add_right_eq_self volume _⟩
  have hshift : (∫ x, ψ x * b (x + t • v)) = ∫ y, P t y := by
    have h := hpres.integral_comp e.measurableEmbedding (P t)
    change (∫ x, ψ (x + t • v - t • v) * b (x + t • v)) = _ at h
    simpa only [add_sub_cancel_right] using h
  have hI₀ : Integrable (fun x => ψ x * b x) := by
    simpa only [P, zero_smul, sub_zero] using hPI 0
  have hI₁ : Integrable (fun x => ψ x * b (x + t • v)) := by
    have h := hpres.integrable_comp_of_integrable (hPI t)
    change Integrable (fun x => ψ (x + t • v - t • v) * b (x + t • v)) at h
    simpa only [add_sub_cancel_right] using h
  calc
    _ = ∫ x, t⁻¹ * (ψ x * b (x + t • v) - ψ x * b x) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp only [translationDifference, real_inner_smul_left, real_inner_smul_right,
        inner_sub_left]
      change _ = t⁻¹ * (ψ x * ⟪f (x + t • v), a⟫_ℝ - ψ x * ⟪f x, a⟫_ℝ)
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub hI₁ hI₀, hshift, zero_add, smul_eq_mul]
      simp only [P, zero_smul, sub_zero]

/-- Uniform L² bounds on the directional quotients yield an L² directional
weak derivative on the test domain. The test identity determines the weak
limit selected by compactness. -/
theorem exists_directionalWeakDerivative_of_eLpNorm_difference {f : X → Y}
    (hf : MemLp f 2 volume) (hfi : Integrable f) {U : Set X}
    (v : X) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hquot : ∀ᶠ t : ℝ in 𝓝[>] 0,
      eLpNorm (fun x => t⁻¹ • translationDifference (t • v) f x) 2 (volume.restrict U) ≤ C) :
    ∃ g : X → Y, MemLp g 2 (volume.restrict U) ∧
      ∀ ψ : X → ℝ, SmoothCompactlySupportedIn U ψ →
        (∫ x, ψ x • g x) = -(∫ x, fderiv ℝ ψ x v • f x) := by
  let μ : Measure X := volume.restrict U
  let q (t : ℝ) (x : X) := t⁻¹ • translationDifference (t • v) f x
  have hqLp (t : ℝ) : MemLp (q t) 2 μ := by
    let e := Homeomorph.addRight (t • v)
    have hp : MeasurePreserving e volume volume := ⟨e.continuous.measurable,
      map_add_right_eq_self volume _⟩
    exact (((hf.comp_measurePreserving hp).sub hf).const_smul t⁻¹).mono_measure
      Measure.restrict_le_self
  let Q (t : ℝ) := (hqLp t).toLp (q t)
  have hnorm : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖Q t‖ ≤ C.toReal := by
    filter_upwards [hquot] with t ht
    change ‖(hqLp t).toLp (q t)‖ ≤ C.toReal
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hC ht
  obtain ⟨w, hw⟩ := exists_limit_of_bounded_pairings (𝓝[>] (0 : ℝ)) Q C.toReal hnorm
  refine ⟨w, Lp.memLp w, ?_⟩
  intro ψ hψ
  apply ext_inner_right ℝ
  intro a
  let L : Y →L[ℝ] ℝ := (innerSL ℝ).flip a
  let ψa (x : X) := ψ x • a
  have hψc : HasCompactSupport ψa :=
    hψ.2.1.smul_right
  have hψLp : MemLp ψa 2 μ :=
    (hψ.1.continuous.smul continuous_const).memLp_of_hasCompactSupport hψc
  let test := hψLp.toLp ψa
  have hqtest (t : ℝ) : ⟪Q t, test⟫_ℝ = ∫ x, ⟪q t x, ψa x⟫_ℝ := by
    calc
      _ = ∫ x in U, ⟪q t x, ψa x⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(hqLp t).coeFn_toLp, hψLp.coeFn_toLp] with x hx hy
        rw [hx, hy]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h))
        simp [ψa, hzero]
  have hlim : Tendsto (fun t => ⟪Q t, test⟫_ℝ) (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ x, fderiv ℝ ψ x v * ⟪f x, a⟫_ℝ))) := by
    simp_rw [hqtest]
    exact tendsto_integral_differencePairing hfi hψ.1 hψ.2.1 v a
  have hid := hw test _ hlim
  have htest : ⟪w, test⟫_ℝ = ∫ x, ψ x * ⟪(w : X → Y) x, a⟫_ℝ := by
    calc
      _ = ∫ x in U, ψ x * ⟪(w : X → Y) x, a⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hψLp.coeFn_toLp] with x hx
        rw [hx]
        exact real_inner_smul_right _ _ _
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h))
        rw [hzero, zero_mul]
  rw [htest] at hid
  have hgl : LocallyIntegrableOn (w : X → Y) U :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp w).locallyIntegrable (by norm_num))
  have hgI := integrable_test_smul hgl hψ.1.continuous hψ.2.1 hψ.2.2
  have hDψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hψ.1.continuous_fderiv (by simp))
  have hfiI := integrable_test_smul (hfi.locallyIntegrable.locallyIntegrableOn U)
    hDψ (hψ.2.1.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hψ.2.2)
  change L (∫ x, ψ x • (w : X → Y) x) = L (-(∫ x, fderiv ℝ ψ x v • f x))
  rw [map_neg, ← L.integral_comp_comm hgI, ← L.integral_comp_comm hfiI]
  simpa only [map_smul, smul_eq_mul, L, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using hid

set_option maxHeartbeats 1000000 in
/-- Directional L² difference-quotient bounds yield a continuous-linear-map-valued
weak gradient in L². -/
theorem exists_hasW12Gradient_of_eLpNorm_differences {f : X → Y}
    (hf : MemLp f 2 volume) (hfi : Integrable f) {U : Set X}
    (hquot : ∀ v : X, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      eLpNorm (fun x => t⁻¹ • translationDifference (t • v) f x) 2 (volume.restrict U) ≤ C) :
    ∃ G : X → X →L[ℝ] Y, HasW1pGradient 2 U f G := by
  let b := Module.finBasis ℝ X
  have hex (j : Fin (Module.finrank ℝ X)) :
      ∃ g : X → Y, MemLp g 2 (volume.restrict U) ∧
        ∀ ψ : X → ℝ, SmoothCompactlySupportedIn U ψ →
          (∫ x, ψ x • g x) = -(∫ x, fderiv ℝ ψ x (b j) • f x) := by
    obtain ⟨C, hC, h⟩ := hquot (b j)
    exact exists_directionalWeakDerivative_of_eLpNorm_difference hf hfi (b j) hC h
  choose g hgp hge using hex
  let P (j : Fin (Module.finrank ℝ X)) :=
    ContinuousLinearMap.smulRightL ℝ X Y (b.coord j).toContinuousLinearMap
  let G (x : X) := ∑ j, P j (g j x)
  have hGp : MemLp G 2 (volume.restrict U) := by
    exact memLp_finsetSum (p := 2) (μ := volume.restrict U)
      (f := fun j x => P j (g j x)) Finset.univ fun j _ => (P j).comp_memLp' (hgp j)
  refine ⟨G, hf.mono_measure Measure.restrict_le_self, hGp,
    hfi.locallyIntegrable.locallyIntegrableOn U,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hGp.locallyIntegrable (by norm_num)), ?_⟩
  intro ψ hψ v
  have hgI (j : Fin (Module.finrank ℝ X)) : Integrable (fun x => ψ x • g j x) :=
    integrable_test_smul (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hgp j).locallyIntegrable (by norm_num))) hψ.1.continuous hψ.2.1 hψ.2.2
  have hdI (j : Fin (Module.finrank ℝ X)) :
      Integrable (fun x => fderiv ℝ ψ x (b j) • f x) :=
    integrable_test_smul (hfi.locallyIntegrable.locallyIntegrableOn U)
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp (hψ.1.continuous_fderiv (by simp)))
      (hψ.2.1.fderiv_apply ℝ (b j)) ((tsupport_fderiv_apply_subset ℝ (b j)).trans hψ.2.2)
  have hleft (x : X) : ψ x • G x v = ∑ j, (b.coord j v) • (ψ x • g j x) := by
    simp only [G, sum_apply, Finset.smul_sum, P,
      ContinuousLinearMap.smulRightL_apply_apply]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hright (x : X) : fderiv ℝ ψ x v • f x =
      ∑ j, (b.coord j v) • (fderiv ℝ ψ x (b j) • f x) := by
    have hv : fderiv ℝ ψ x v = ∑ j, (b.coord j v) * fderiv ℝ ψ x (b j) := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul]
    simp only [hv, Finset.sum_smul, mul_smul]
  simp_rw [hleft, hright]
  let fL (j : Fin (Module.finrank ℝ X)) (x : X) := (b.coord j v) • (ψ x • g j x)
  let fR (j : Fin (Module.finrank ℝ X)) (x : X) := (b.coord j v) • (fderiv ℝ ψ x (b j) • f x)
  change (∫ x, ∑ j, fL j x) = -(∫ x, ∑ j, fR j x)
  have hL := integral_finsetSum (f := fL) Finset.univ (fun j _ => (hgI j).smul (b.coord j v))
  have hR := integral_finsetSum (f := fR) Finset.univ (fun j _ => (hdI j).smul (b.coord j v))
  rw [hL, hR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    change (∫ x, (b.coord j v) • (ψ x • g j x)) =
      -(∫ x, (b.coord j v) • (fderiv ℝ ψ x (b j) • f x))
    rw [integral_smul, integral_smul, hge j ψ hψ, smul_neg]

end Directions

private theorem gradientMatrixCLM_injective (n N : ℕ) :
    Injective (gradientMatrixCLM n N) := by
  intro A B he
  apply ContinuousLinearMap.coe_injective
  apply (PiLp.basisFun 2 ℝ (Fin n)).ext
  intro j
  apply PiLp.ext
  intro i
  simp only [PiLp.basisFun_apply]
  exact congrArg (fun z : GradientMatrix N n => z (i, j)) he

set_option maxHeartbeats 1000000 in
/-- A local `L²` bound on all short translations of a gradient matrix,
linear in the step length, yields an `L²` weak derivative of the gradient. -/
theorem exists_hasW12Gradient_of_eLpNorm_matrix_translationDifference {n N : ℕ}
    {Ω : Set (Euclidean n)} {x₀ : Euclidean n} {R : ℝ}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hGloc : LocallyIntegrableOn G Ω volume)
    (hGcmp : ∀ K : Set (Euclidean n), IsCompact K → K ⊆ Ω → MemLp G 2 (volume.restrict K))
    (hR : 0 < R) (hRΩ : ball x₀ R ⊆ Ω) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ h : Euclidean n, ‖h‖ < R →
      eLpNorm (fun x => gradientMatrix (translationDifference h G x)) 2
        (volume.restrict (ball x₀ R)) ≤ C * ‖h‖ₑ) :
    ∃ H, HasW1pGradient 2 (ball x₀ (R / 4)) G H := by
  let U := ball x₀ (R / 4)
  let K := closedBall x₀ (R / 2)
  have hUK : U ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hKΩ : K ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hRΩ
  let M := gradientMatrixCLM n N
  let f := K.indicator (M ∘ G)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hGK := hGcmp K hKc hKΩ
  have hMK := M.comp_memLp' hGK
  have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 hMK
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
  have hfi : Integrable f := (integrable_indicator_iff measurableSet_closedBall).2
    (hMK.integrable (by norm_num))
  have hsame (x : Euclidean n) (hx : x ∈ U) : f x = M (G x) :=
    indicator_of_mem (hUK hx) _
  have htrans (h : Euclidean n) (hh : ‖h‖ < R / 4) :
      eLpNorm (translationDifference h f) 2 (volume.restrict U) ≤ C * ‖h‖ₑ := by
    have heq : translationDifference h f =ᵐ[volume.restrict U]
        (fun x => gradientMatrix (translationDifference h G x)) := by
      apply (ae_restrict_iff' measurableSet_ball).2
      exact .of_forall fun x hx => by
        have hdist := dist_triangle (x + h) x x₀
        have hd : dist (x + h) x = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
        rw [hd] at hdist
        have hx' : x + h ∈ K := mem_closedBall.mpr (by linarith [mem_ball.mp hx])
        rw [translationDifference, hsame x hx, show f (x + h) = M (G (x + h)) from
          indicator_of_mem hx' _, ← map_sub]
        rfl
    rw [eLpNorm_congr_ae heq]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (by linarith))
      le_rfl)).trans (hbound h (by linarith))
  have hquot (v : Euclidean n) : ∃ Cv : ℝ≥0∞, Cv ≠ ⊤ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      eLpNorm (fun x => t⁻¹ • translationDifference (t • v) f x) 2 (volume.restrict U) ≤ Cv := by
    refine ⟨C * ‖v‖ₑ, ENNReal.mul_ne_top hC enorm_ne_top, ?_⟩
    have htsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < R / 4 := by
      have hcont : Continuous fun t : ℝ => ‖t • v‖ := (continuous_id.smul continuous_const).norm
      have ht : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
        have h := hcont.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
        change Tendsto _ _ (𝓝 ‖(0 : ℝ) • v‖) at h
        simpa only [zero_smul, norm_zero] using h
      exact ht.eventually (gt_mem_nhds (by positivity))
    filter_upwards [htsmall, self_mem_nhdsWithin] with t ht htpos
    have ht0 : t ≠ 0 := (show 0 < t from htpos).ne'
    rw [show (fun x => t⁻¹ • translationDifference (t • v) f x) =
        t⁻¹ • translationDifference (t • v) f from rfl, eLpNorm_const_smul]
    calc
      _ ≤ ‖t⁻¹‖ₑ * (C * ‖t • v‖ₑ) := by gcongr; exact htrans (t • v) ht
      _ = C * ‖v‖ₑ := by
        rw [enorm_inv ht0, enorm_smul, show ‖t‖ₑ⁻¹ * (C * (‖t‖ₑ * ‖v‖ₑ)) =
          (‖t‖ₑ⁻¹ * ‖t‖ₑ) * (C * ‖v‖ₑ) by ac_rfl,
          ENNReal.inv_mul_cancel (by simpa using ht0) enorm_ne_top, one_mul]
  obtain ⟨D, hD⟩ := exists_hasW12Gradient_of_eLpNorm_differences hf hfi hquot
  have hWeakM : HasWeakFDerivOn U (M ∘ G) D := by
    refine ⟨M.locallyIntegrableOn_comp (hGloc.mono_set (hUK.trans hKΩ)), hD.2.2.2.1, ?_⟩
    intro ψ hψ v
    rw [hD.2.2.2.2 ψ hψ v]
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change fderiv ℝ ψ x v • f x = fderiv ℝ ψ x v • M (G x)
    by_cases hx : x ∈ U
    · rw [hsame x hx]
    · have hzero := image_eq_zero_of_notMem_tsupport
          (f := fun x => fderiv ℝ ψ x v)
          (fun h => hx (hψ.2.2 (tsupport_fderiv_apply_subset ℝ v h)))
      rw [hzero, zero_smul, zero_smul]
  obtain ⟨A, hA⟩ := M.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (gradientMatrixCLM_injective n N))
  let B := A.toContinuousLinearMap
  have hleft (x : Euclidean n) : B (M (G x)) = G x :=
    LinearMap.congr_fun hA (G x)
  let H (x : Euclidean n) := B.comp (D x)
  let B₂ : (Euclidean n →L[ℝ] GradientMatrix N n) →L[ℝ]
      (Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)) :=
    ContinuousLinearMap.compL ℝ (Euclidean n) (GradientMatrix N n) (Euclidean n →L[ℝ] Euclidean N) B
  have hH : MemLp H 2 (volume.restrict U) := by
    have hm : AEStronglyMeasurable H (volume.restrict U) :=
      B₂.continuous.comp_aestronglyMeasurable hD.2.1.aestronglyMeasurable
    have hnorm (x : Euclidean n) : ‖H x‖ ≤ ‖B‖ * ‖D x‖ :=
      B.opNorm_comp_le (D x)
    exact MemLp.of_le_mul (f := H) (g := D) (c := ‖B‖) hD.2.1 hm (.of_forall hnorm)
  have hWeakG : HasWeakFDerivOn U G H := by
    convert hWeakM.clm_comp B using 2
    exact (funext hleft).symm
  exact ⟨H, hGK.mono_measure (Measure.restrict_mono hUK le_rfl), hH, hWeakG⟩

/-- Local minimizers of the smooth uniformly convex energies in the paper
have a second weak derivative in L² on a neighborhood of each interior point. -/
theorem IsLocalMinimizer.exists_ball_hasW22Gradient {n N : ℕ}
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {x₀ : Euclidean n} (hx₀ : x₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ Ω ∧
      ∃ H, HasW1pGradient 2 (ball x₀ r) u G ∧ HasW1pGradient 2 (ball x₀ r) G H := by
  obtain ⟨R, hR, hRΩ, C, hC, hbound⟩ :=
    hmin.exists_ball_eLpNorm_gradient_translationDifference_le hF hΩ hx₀
  obtain ⟨H, hH⟩ := exists_hasW12Gradient_of_eLpNorm_matrix_translationDifference
    hmin.1.1.2.1 (fun K hK hKΩ => (hmin.1.2 K hK hKΩ).2) hR hRΩ hC hbound
  let U := ball x₀ (R / 4)
  let K := closedBall x₀ (R / 4)
  have hKΩ : K ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hRΩ
  have hUΩ : U ⊆ Ω := ball_subset_closedBall.trans hKΩ
  have hu := (hmin.1.2 K (isCompact_closedBall _ _) hKΩ).1
  exact ⟨R / 4, by positivity, hUΩ, H,
    ⟨hu.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl), hH.1,
      hmin.1.1.mono hUΩ⟩, hH⟩

/-- Interior `W^{2,2}` regularity for the paper's class of local minimizers. -/
theorem IsLocalMinimizer.exists_ball_memW22 {n N : ℕ}
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    {x₀ : Euclidean n} (hx₀ : x₀ ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ Ω ∧ MemW2p 2 (ball x₀ r) u := by
  obtain ⟨r, hr, hUΩ, H, hG, hH⟩ := hmin.exists_ball_hasW22Gradient hF hΩ hx₀
  exact ⟨r, hr, hUΩ, G, H, hG, hH⟩

end FatSingularSets
