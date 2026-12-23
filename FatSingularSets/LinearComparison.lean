module

public import FatSingularSets.DirichletMinimality
public import FatSingularSets.LocalStationarity
public import FatSingularSets.PlanarDirichletPoincare
public import FatSingularSets.SobolevClosure
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Constant-coefficient comparison with zero boundary variation

The closure of smooth Sobolev graphs is a Hilbert space when gradients are
represented by their Euclidean matrices. The zero-trace Poincaré inequality
makes ellipticity of the gradient form coercive on this space.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace FatSingularSets

noncomputable section

private def matrixDerivativeEquiv (n N : ℕ) :
    (Euclidean n →L[ℝ] Euclidean N) ≃L[ℝ] GradientMatrix N n := by
  let M := gradientMatrixCLM n N
  apply LinearEquiv.toContinuousLinearEquiv
  refine LinearEquiv.ofBijective M.toLinearMap ⟨gradientMatrix_injective, ?_⟩
  intro Z
  let b := PiLp.basisFun 2 ℝ (Fin n)
  let A := b.constr ℝ (fun j => WithLp.toLp 2 (fun i => Z (i, j)))
  refine ⟨A.toContinuousLinearMap, ?_⟩
  ext ⟨i, j⟩
  change A (PiLp.single 2 j 1) i = Z (i, j)
  rw [← PiLp.basisFun_apply (p := 2) (𝕜 := ℝ) (Fin n) j]
  change A (b j) i = Z (i, j)
  rw [Module.Basis.constr_basis]

private theorem matrixDerivativeEquiv_apply {n N : ℕ}
    (T : Euclidean n →L[ℝ] Euclidean N) :
    matrixDerivativeEquiv n N T = gradientMatrix T := rfl

private theorem smooth_test_add {n N : ℕ} {Ω : Set (Euclidean n)}
    {φ ψ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ)
    (hψ : SmoothCompactlySupportedIn Ω ψ) : SmoothCompactlySupportedIn Ω (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

private theorem smooth_test_scale {n N : ℕ} {Ω : Set (Euclidean n)}
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ)
    (t : ℝ) : SmoothCompactlySupportedIn Ω (t • φ) :=
  ⟨hφ.1.const_smul t, hφ.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => t) φ).trans hφ.2.2⟩

private theorem smooth_test_fderiv_memLp {n N : ℕ} {Ω : Set (Euclidean n)}
    {φ : Euclidean n → Euclidean N} (hφ : SmoothCompactlySupportedIn Ω φ) :
    MemLp (fderiv ℝ φ) 2 (volume.restrict Ω) :=
  (hφ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (hφ.2.1.fderiv (𝕜 := ℝ))

private abbrev SobolevProduct (n N : ℕ) (μ : Measure (Euclidean n)) :=
  WithLp 2 (Lp (Euclidean N) 2 μ × Lp (GradientMatrix N n) 2 μ)

set_option maxHeartbeats 1500000 in
private def smoothGraphSet {n N : ℕ} (Ω : Set (Euclidean n)) :
    Submodule ℝ (SobolevProduct n N (volume.restrict Ω)) where
  carrier := {z | ∃ φ : Euclidean n → Euclidean N, ∃ hφ : SmoothCompactlySupportedIn Ω φ,
    z.fst = (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).toLp φ ∧
    z.snd = ((smooth_test_fderiv_memLp hφ).continuousLinearMap_comp
      (gradientMatrixCLM n N)).toLp (fun x => gradientMatrixCLM n N (fderiv ℝ φ x))}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, ?_⟩
    · exact (MemLp.toLp_zero _).symm
    · change (0 : Lp (GradientMatrix N n) 2 (volume.restrict Ω)) = _
      let hzero : MemLp (0 : Euclidean n → GradientMatrix N n) 2 (volume.restrict Ω) := MemLp.zero
      refine (hzero.toLp_zero).symm.trans (hzero.toLp_congr _ ?_)
      filter_upwards with x
      change 0 = gradientMatrixCLM n N (fderiv ℝ (fun _ : Euclidean n => (0 : Euclidean N)) x)
      simp only [fderiv_fun_const, Pi.zero_apply, map_zero]
  add_mem' := by
    rintro a b ⟨φ, hφ, ha, hda⟩ ⟨ψ, hψ, hb, hdb⟩
    refine ⟨φ + ψ, smooth_test_add hφ hψ, ?_, ?_⟩
    · change a.fst + b.fst = _
      rw [ha, hb]
      exact (MemLp.toLp_add _ _).symm
    · change a.snd + b.snd = _
      rw [hda, hdb]
      have hsum (x : Euclidean n) : fderiv ℝ (φ + ψ) x = fderiv ℝ φ x + fderiv ℝ ψ x :=
        fderiv_add (hφ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x)
      have heq : (fun x => gradientMatrixCLM n N (fderiv ℝ (φ + ψ) x)) =
          (fun x => gradientMatrixCLM n N (fderiv ℝ φ x)) + (fun x => gradientMatrixCLM n N (fderiv ℝ ψ x)) :=
        funext fun x => (congrArg (gradientMatrixCLM n N) (hsum x)).trans (map_add _ _ _)
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall (congr_fun heq.symm))
  smul_mem' := by
    rintro t a ⟨φ, hφ, ha, hda⟩
    refine ⟨t • φ, smooth_test_scale hφ t, ?_, ?_⟩
    · change t • a.fst = _
      rw [ha]
      exact (MemLp.toLp_const_smul _ _).symm
    · change t • a.snd = _
      rw [hda]
      have hscale (x : Euclidean n) : fderiv ℝ (t • φ) x = t • fderiv ℝ φ x :=
        fderiv_const_smul (hφ.1.differentiable (by simp) x) t
      have heq : (fun x => gradientMatrixCLM n N (fderiv ℝ (t • φ) x)) =
          t • (fun x => gradientMatrixCLM n N (fderiv ℝ φ x)) :=
        funext fun x => (congrArg (gradientMatrixCLM n N) (hscale x)).trans (map_smul _ _ _)
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall (congr_fun heq.symm))

private def matrixToDerivative (n N : ℕ) :
    GradientMatrix N n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N) :=
  (matrixDerivativeEquiv n N).symm.toContinuousLinearMap

private theorem matrixToDerivative_left {n N : ℕ}
    (T : Euclidean n →L[ℝ] Euclidean N) :
    matrixToDerivative n N (gradientMatrixCLM n N T) = T :=
  (matrixDerivativeEquiv n N).symm_apply_apply T

private theorem matrixToDerivative_right {n N : ℕ} (Z : GradientMatrix N n) :
    gradientMatrix (matrixToDerivative n N Z) = Z :=
  (matrixDerivativeEquiv n N).apply_symm_apply Z

set_option maxHeartbeats 1500000 in
private theorem smoothGraphClosure_hasZeroGradient {n N : ℕ}
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {z : SobolevProduct n N (volume.restrict Ω)} (hz : z ∈ (smoothGraphSet Ω).topologicalClosure) :
    HasW1pZeroGradient 2 Ω z.fst (fun x => matrixToDerivative n N (z.snd x)) := by
  let μ := volume.restrict Ω
  let B := matrixToDerivative n N
  let H := fun x => B (z.snd x)
  have hu : MemLp (⇑z.fst) 2 μ := Lp.memLp z.fst
  have hH : MemLp H 2 μ := B.comp_memLp z.snd
  have happ (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ ∧
        eLpNorm (φ - ⇑z.fst) 2 μ < ε ∧ eLpNorm (fderiv ℝ φ - H) 2 μ < ε := by
    let C : ℝ≥0∞ := (1 + ‖B‖ₑ)
    have hCpos : C ≠ 0 := (zero_lt_one.trans_le (le_self_add (a := 1))).ne'
    have hCfin : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, enorm_ne_top⟩
    change z ∈ ((smoothGraphSet (N := N) Ω).topologicalClosure : Set _) at hz
    rw [Submodule.topologicalClosure_coe] at hz
    obtain ⟨w, hw, hdist⟩ := EMetric.mem_closure_iff.mp hz (ε / C)
      (ENNReal.div_pos hε.ne' hCfin)
    have hw' : edist w z < ε / C := by simpa only [edist_comm] using hdist
    obtain ⟨φ, hφ, hφeq, hDeq⟩ := hw
    have hfst := (WithLp.edist_fst_le w z).trans_lt hw'
    have hsnd := (WithLp.edist_snd_le w z).trans_lt hw'
    rw [hφeq, ← Lp.toLp_coeFn z.fst hu, Lp.edist_toLp_toLp] at hfst
    rw [hDeq, ← Lp.toLp_coeFn z.snd (Lp.memLp z.snd), Lp.edist_toLp_toLp] at hsnd
    have hεle : ε / C ≤ ε := (ENNReal.div_le_iff hCpos hCfin).mpr (by
      calc
        ε = ε * 1 := (mul_one ε).symm
        _ ≤ ε * C := mul_le_mul' le_rfl (le_self_add (a := (1 : ℝ≥0∞))))
    refine ⟨φ, hφ, hfst.trans_le hεle, ?_⟩
    let mat := fun x => gradientMatrixCLM n N (fderiv ℝ φ x)
    have hcomp (x : Euclidean n) :
        (fderiv ℝ φ - H) x = B ((mat - ⇑z.snd) x) := by
      simp only [Pi.sub_apply, map_sub, H, mat, B, matrixToDerivative_left]
    calc
      eLpNorm (fderiv ℝ φ - H) 2 μ ≤ ‖B‖ₑ * eLpNorm (mat - ⇑z.snd) 2 μ := by
        have hbnd : ∀ᵐ x ∂μ, ‖(fderiv ℝ φ - H) x‖ₑ ≤
            (‖B‖₊ : ℝ≥0∞) * ‖(mat - ⇑z.snd) x‖ₑ := .of_forall fun x => by
          rw [hcomp, ← enorm_eq_nnnorm]
          exact B.le_opENorm _
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
          ((smooth_test_fderiv_memLp hφ).aestronglyMeasurable.sub hH.aestronglyMeasurable) hbnd 2
      _ < ε := by
        calc
          _ ≤ C * eLpNorm (mat - ⇑z.snd) 2 μ := mul_le_mul' (le_add_self (a := ‖B‖ₑ)) le_rfl
          _ < C * (ε / C) := ENNReal.mul_lt_mul_right hCpos hCfin hsnd
          _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel hCpos hCfin]
  refine ⟨⟨hu, hH, hasWeakFDerivOn_of_eLpNorm_approximation (by norm_num) hu hH ?_⟩, happ⟩
  intro ε hε
  obtain ⟨φ, hφ, hd, hD⟩ := happ ε hε
  exact ⟨φ, fderiv ℝ φ, (hφ.hasW12ZeroGradient hΩ).1, hd, hD⟩

private theorem exists_smoothGraphClosure_norm_fst_le {n N : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω) :
    ∃ C : ℝ, ∀ {z : SobolevProduct n N (volume.restrict Ω)},
      z ∈ (smoothGraphSet Ω).topologicalClosure → ‖z.fst‖ ≤ C * ‖z.snd‖ := by
  have hP : ∃ C : ℝ≥0, ∀ {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
      HasW1pZeroGradient 2 Ω u G →
        eLpNorm u 2 (volume.restrict Ω) ≤ (C : ℝ≥0∞) * eLpNorm G 2 (volume.restrict Ω) := by
    by_cases hn' : 3 ≤ n
    · exact ⟨_, fun hu => hu.eLpNorm_le hn' hbounded⟩
    have hn₂ : n = 2 := by omega
    subst n
    exact exists_planar_dirichlet_poincare_constant N hbounded
  obtain ⟨C, hC⟩ := hP
  let d := matrixToDerivative n N
  refine ⟨(C : ℝ) * ‖d‖, ?_⟩
  intro z hz
  let H := fun x => d (z.snd x)
  have hφ : HasW1pZeroGradient 2 Ω z.fst H := smoothGraphClosure_hasZeroGradient hΩ hz
  have hnorm := hC hφ
  have hd : eLpNorm H 2 (volume.restrict Ω) = ‖d.compLp z.snd‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (d.coeFn_compLp' z.snd).symm
  rw [hd, ← Lp.enorm_def z.fst] at hnorm
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) hnorm
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm, toReal_enorm] at hreal
  exact hreal.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (d.norm_compLp_le z.snd) C.coe_nonneg)

private theorem norm_sq_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

set_option maxHeartbeats 1500000 in
/-- Lax–Milgram for matrix-coercive systems in the zero-trace Dirichlet class,
including on planar domains. -/
theorem exists_zeroTrace_linearSystem_of_two_le {n N : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {ν : ℝ} (hν : 0 < ν) (hell : ∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z)
    {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (hQ : MemLp Q 2 (volume.restrict Ω)) :
    ∃ (w : Euclidean n → Euclidean N) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      HasW1pZeroGradient 2 Ω w H ∧
      (∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
        (∫ x in Ω, A (gradientMatrix (H x)) (gradientMatrix (fderiv ℝ φ x))) =
          ∫ x in Ω, Q x (gradientMatrix (fderiv ℝ φ x))) ∧
      (∫ x in Ω, A (gradientMatrix (H x)) (gradientMatrix (H x))) =
        ∫ x in Ω, Q x (gradientMatrix (H x)) := by
  let μ := volume.restrict Ω
  let S := (smoothGraphSet (N := N) Ω).topologicalClosure
  let E := GradientMatrix N n
  let proj : S →L[ℝ] Lp E 2 μ :=
    (WithLp.sndL 2 ℝ (Lp (Euclidean N) 2 μ) (Lp E 2 μ)).comp S.subtypeL
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
      (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let preLinear : (Lp E 2 μ →L[ℝ] ℝ) →ₗ[ℝ] (S →L[ℝ] ℝ) :=
    { toFun := fun (f : Lp E 2 μ →L[ℝ] ℝ) => f.comp proj
      map_add' := fun f g => ContinuousLinearMap.add_comp f g proj
      map_smul' := fun t f => ContinuousLinearMap.smul_comp t f proj }
  have hpreBound (f : Lp E 2 μ →L[ℝ] ℝ) : ‖preLinear f‖ ≤ ‖proj‖ * ‖f‖ := by
    change ‖f.comp proj‖ ≤ ‖proj‖ * ‖f‖
    rw [mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  let pre : (Lp E 2 μ →L[ℝ] ℝ) →L[ℝ] (S →L[ℝ] ℝ) :=
    ⟨preLinear, AddMonoidHomClass.continuous_of_bound preLinear ‖proj‖ hpreBound⟩
  let B : S →L[ℝ] S →L[ℝ] ℝ := pre.comp ((A.lpPairing μ 2 2).comp proj)
  have hB (z y : S) : B z y = ∫ x, A (proj z x) (proj y x) ∂μ :=
    ContinuousLinearMap.lpPairing_eq_integral A _ _
  obtain ⟨C, hC⟩ := exists_smoothGraphClosure_norm_fst_le (N := N) hn hΩ hbounded
  have hdiv : 0 < 1 + C ^ 2 := by positivity
  have hcoe : IsCoercive B := by
    refine ⟨ν / (1 + C ^ 2), div_pos hν hdiv, ?_⟩
    intro z
    have hfst : ‖z.val.fst‖ ≤ C * ‖z.val.snd‖ :=
      hC z.property
    have hnorm : ‖z‖ ^ 2 ≤ (1 + C ^ 2) * ‖proj z‖ ^ 2 := by
      change ‖z.val‖ ^ 2 ≤ (1 + C ^ 2) * ‖z.val.snd‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsq := pow_le_pow_left₀ (norm_nonneg z.val.fst) hfst 2
      nlinarith only [hsq]
    have hAint : Integrable (fun x => A (proj z x) (proj z x)) μ :=
      memLp_one_iff_integrable.mp (A.memLp_of_bilin 1 (Lp.memLp (proj z)) (Lp.memLp (proj z)))
    have hnormint : Integrable (fun x => ‖proj z x‖ ^ 2) μ :=
      (Lp.memLp (proj z)).integrable_norm_pow (by decide)
    calc
      ν / (1 + C ^ 2) * ‖z‖ * ‖z‖ = (ν / (1 + C ^ 2)) * ‖z‖ ^ 2 := by ring
      _ ≤ (ν / (1 + C ^ 2)) * ((1 + C ^ 2) * ‖proj z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (div_nonneg hν.le hdiv.le)
      _ = ν * ‖proj z‖ ^ 2 := by field_simp
      _ = ∫ x, ν * ‖proj z x‖ ^ 2 ∂μ := by rw [norm_sq_eq_integral, integral_const_mul]
      _ ≤ B z z := by
        rw [hB]
        exact integral_mono (hnormint.const_mul ν) hAint (fun x => hell (proj z x))
  let eval : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _
  let rhs : S →L[ℝ] ℝ := (eval.lpPairing μ 2 2 (hQ.toLp Q)).comp proj
  have hrhs (y : S) : rhs y = ∫ x, Q x (proj y x) ∂μ := by
    change eval.lpPairing μ 2 2 (hQ.toLp Q) (proj y) = _
    rw [eval.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hQ.coeFn_toLp] with x hx
    rw [hx]
    rfl
  let z : S := hcoe.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ S).symm rhs)
  have heq (y : S) : B z y = rhs y := by
    rw [← hcoe.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
      InnerProductSpace.toDual_symm_apply]
  have hid (y : S) (x : Euclidean n) :
      gradientMatrix (matrixToDerivative n N (y.val.snd x)) = proj y x :=
    matrixToDerivative_right _
  refine ⟨z.val.fst, fun x => matrixToDerivative n N (z.val.snd x),
    smoothGraphClosure_hasZeroGradient hΩ z.property, ?_, ?_⟩
  · intro φ hφ
    have hφLp : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
    let Dφ := fun x => gradientMatrixCLM n N (fderiv ℝ φ x)
    have hDLp : MemLp Dφ 2 μ :=
      (smooth_test_fderiv_memLp hφ).continuousLinearMap_comp (gradientMatrixCLM n N)
    let w : SobolevProduct n N μ := WithLp.toLp 2 (hφLp.toLp φ, hDLp.toLp Dφ)
    have hw : w ∈ smoothGraphSet Ω := ⟨φ, hφ, rfl, rfl⟩
    let y : S := ⟨w, Submodule.le_topologicalClosure _ hw⟩
    have hyeq : proj y = hDLp.toLp Dφ := rfl
    have h_eq := heq y
    rw [hB, hrhs] at h_eq
    rw [← integral_congr_ae (f := fun x => A (proj z x) (Dφ x))
          (g := fun x => A (proj z x) (proj y x)) (by
            filter_upwards [hDLp.coeFn_toLp] with x hx
            rw [hyeq, hx]),
        ← integral_congr_ae (f := fun x => Q x (Dφ x))
          (g := fun x => Q x (proj y x)) (by
            filter_upwards [hDLp.coeFn_toLp] with x hx
            rw [hyeq, hx])] at h_eq
    change (∫ x, A (gradientMatrix (matrixToDerivative n N (z.val.snd x))) (Dφ x) ∂μ) =
      ∫ x, Q x (Dφ x) ∂μ
    simpa only [hid] using h_eq
  · simpa only [hid] using (hB z z).symm.trans ((heq z).trans (hrhs z))

/-- Lax–Milgram for matrix-coercive systems in the zero-trace Dirichlet class. -/
theorem exists_zeroTrace_linearSystem {n N : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {ν : ℝ} (hν : 0 < ν) (hell : ∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z)
    {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (hQ : MemLp Q 2 (volume.restrict Ω)) :
    ∃ (w : Euclidean n → Euclidean N) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      HasW1pZeroGradient 2 Ω w H ∧
      (∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
        (∫ x in Ω, A (gradientMatrix (H x)) (gradientMatrix (fderiv ℝ φ x))) =
          ∫ x in Ω, Q x (gradientMatrix (fderiv ℝ φ x))) ∧
      (∫ x in Ω, A (gradientMatrix (H x)) (gradientMatrix (H x))) =
        ∫ x in Ω, Q x (gradientMatrix (H x)) :=
  exists_zeroTrace_linearSystem_of_two_le (by omega) hΩ hbounded hν hell hQ

end

end FatSingularSets
