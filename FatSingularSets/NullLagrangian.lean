module

public import FatSingularSets.Variational
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Weak cancellation for matrix minors

The integration-by-parts cancellation of a two-by-two minor
against a smooth compactly supported variation.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace FatSingularSets

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  {Ω : Set E}

omit [MeasureSpace E] in
/-- One more directional derivative of a smooth compactly supported test
is again a smooth test supported in the same domain. -/
theorem SmoothCompactlySupportedIn.fderiv_apply {φ : E → ℝ}
    (hφ : SmoothCompactlySupportedIn Ω φ) (v : E) :
    SmoothCompactlySupportedIn Ω (fun x => fderiv ℝ φ x v) := by
  refine ⟨?_, hφ.2.1.fderiv_apply ℝ v, (tsupport_fderiv_apply_subset ℝ v).trans hφ.2.2⟩
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ φ) := contDiff_infty_iff_fderiv.mp hφ.1 |>.2
  exact hd.clm_apply contDiff_const

/-- Distributional mixed derivatives commute. This form uses a classical
derivative of the test on each side and requires only one weak derivative of `u`. -/
theorem HasWeakFDerivOn.integral_mul_test_derivatives_comm {u : E → ℝ}
    {G : E → E →L[ℝ] ℝ} (h : HasWeakFDerivOn Ω u G)
    {φ : E → ℝ} (hφ : SmoothCompactlySupportedIn Ω φ) (v w : E) :
    (∫ x, G x v * fderiv ℝ φ x w) = ∫ x, G x w * fderiv ℝ φ x v := by
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.mp hφ.1 2
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have heval (a b x : E) : fderiv ℝ (fun y => fderiv ℝ φ y b) x a =
      fderiv ℝ (fderiv ℝ φ) x a b := by
    let L := ContinuousLinearMap.apply ℝ ℝ b
    have hc := (L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
    exact congrArg (fun A : E →L[ℝ] ℝ => A a) hc
  have hsym (x : E) :
      fderiv ℝ (fun y => fderiv ℝ φ y w) x v =
        fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
    rw [heval, heval]
    exact (hφ2.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have hv := h.2.2 _ (hφ.fderiv_apply w) v
  have hw := h.2.2 _ (hφ.fderiv_apply v) w
  simp only [smul_eq_mul] at hv hw
  simp_rw [hsym] at hv
  simpa only [mul_comm] using hv.trans hw.symm

variable [BorelSpace E]

/-- A weak gradient paired with the directional derivative of a
test function gives an integrable scalar product. -/
theorem HasWeakFDerivOn.integrable_mul_test_derivative {u : E → ℝ}
    {G : E → E →L[ℝ] ℝ} (h : HasWeakFDerivOn Ω u G)
    {φ : E → ℝ} (hφ : SmoothCompactlySupportedIn Ω φ) (v w : E) :
    Integrable (fun x => G x v * fderiv ℝ φ x w) := by
  have hv : LocallyIntegrableOn (fun x => G x v) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1
  obtain ⟨h₁, h₂, h₃⟩ := hφ.fderiv_apply w
  simpa only [smul_eq_mul, mul_comm] using integrable_test_smul hv h₁.continuous h₂ h₃

end Scalar

/-- Composition with a continuous linear map preserves the class of tests. -/
theorem SmoothCompactlySupportedIn.clm_comp {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Ω : Set E} {φ : E → F}
    (hφ : SmoothCompactlySupportedIn Ω φ) (A : F →L[ℝ] W) :
    SmoothCompactlySupportedIn Ω (A ∘ φ) := by
  have hsub := tsupport_comp_subset (map_zero A) φ
  exact ⟨A.contDiff.comp hφ.1, hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hφ.2.2⟩

/-- The determinant of the submatrix with ordered rows `a,b` and columns `i,j`. -/
def twoByTwoMinor {n N : ℕ} (a b : Fin N) (i j : Fin n)
    (Z : GradientMatrix N n) : ℝ :=
  Z (a, i) * Z (b, j) - Z (a, j) * Z (b, i)

/-- The first variation of a minor in terms of its four products. -/
theorem fderiv_twoByTwoMinor_apply {n N : ℕ} (a b : Fin N) (i j : Fin n)
    (Z H : GradientMatrix N n) :
    fderiv ℝ (twoByTwoMinor a b i j) Z H =
      (Z (a, i) * H (b, j) - Z (a, j) * H (b, i)) +
      (Z (b, j) * H (a, i) - Z (b, i) * H (a, j)) := by
  let e (ij : Fin N × Fin n) : GradientMatrix N n →L[ℝ] ℝ := PiLp.proj _ _ ij
  have h := ((e (a, i)).hasFDerivAt (x := Z)).mul ((e (b, j)).hasFDerivAt (x := Z))
  have h' := ((e (a, j)).hasFDerivAt (x := Z)).mul ((e (b, i)).hasFDerivAt (x := Z))
  have hd := (h.sub h').fderiv
  change fderiv ℝ (twoByTwoMinor a b i j) Z = _ at hd
  rw [hd]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  change Z (a, i) * H (b, j) + Z (b, j) * H (a, i) -
    (Z (a, j) * H (b, i) + Z (b, i) * H (a, j)) = _
  ring

/-- For a two-by-two minor of a weak gradient, the first variation against a
smooth compactly supported map is integrable and has zero integral. -/
theorem integral_fderiv_minor_eq_zero {n N : ℕ} (a b : Fin N) (i j : Fin n)
    {Ω : Set (Euclidean n)} {u φ : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasWeakFDerivOn Ω u G) (hφ : SmoothCompactlySupportedIn Ω φ) :
    let dQ := fun x => fderiv ℝ (twoByTwoMinor a b i j) (gradientMatrix (G x))
      (gradientMatrix (fderiv ℝ φ x))
    Integrable dQ ∧ (∫ x, dQ x) = 0 := by
  let e (k : Fin N) : Euclidean N →L[ℝ] ℝ := PiLp.proj _ _ k
  let vi : Euclidean n := PiLp.single 2 i 1
  let vj : Euclidean n := PiLp.single 2 j 1
  have hdφ : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hd (k : Fin N) (x : Euclidean n) :
      fderiv ℝ (e k ∘ φ) x = (e k).comp (fderiv ℝ φ x) :=
    ((e k).hasFDerivAt.comp x (hdφ x).hasFDerivAt).fderiv
  have hcase (a b : Fin N) :
      (∫ x, (G x vi) a * (fderiv ℝ φ x vj) b) =
      ∫ x, (G x vj) a * (fderiv ℝ φ x vi) b := by
    have H := (hu.clm_comp (e a)).integral_mul_test_derivatives_comm
      (hφ.clm_comp (e b)) vi vj
    simp_rw [hd] at H
    exact H
  have hint (a b : Fin N) (v w : Euclidean n) :
      Integrable (fun x => (G x v) a * (fderiv ℝ φ x w) b) := by
    have H := (hu.clm_comp (e a)).integrable_mul_test_derivative
      (hφ.clm_comp (e b)) v w
    simp_rw [hd] at H
    exact H
  dsimp only
  simp_rw [fderiv_twoByTwoMinor_apply, gradientMatrix_apply]
  let p := fun x => (G x vi) a * (fderiv ℝ φ x vj) b
  let q := fun x => (G x vj) a * (fderiv ℝ φ x vi) b
  let r := fun x => (G x vj) b * (fderiv ℝ φ x vi) a
  let s := fun x => (G x vi) b * (fderiv ℝ φ x vj) a
  change Integrable (fun x => (p x - q x) + (r x - s x)) ∧
    (∫ x, (p x - q x) + (r x - s x)) = 0
  have hp : Integrable p := hint a b vi vj
  have hq : Integrable q := hint a b vj vi
  have hr : Integrable r := hint b a vj vi
  have hs : Integrable s := hint b a vi vj
  refine ⟨(hp.sub hq).add (hr.sub hs), ?_⟩
  change (∫ x, (p - q) x + (r - s) x) = 0
  rw [integral_add (hp.sub hq) (hr.sub hs)]
  change (∫ x, p x - q x) + (∫ x, r x - s x) = 0
  rw [integral_sub hp hq, integral_sub hr hs]
  rw [show (∫ x, p x) = ∫ x, q x from hcase a b,
    show (∫ x, s x) = ∫ x, r x from hcase b a]
  abel

/-- A two-by-two minor is differentiable everywhere. -/
theorem differentiable_twoByTwoMinor {n N : ℕ} (a b : Fin N) (i j : Fin n) :
    Differentiable ℝ (twoByTwoMinor a b i j) := by
  let e (ij : Fin N × Fin n) : GradientMatrix N n →L[ℝ] ℝ := PiLp.proj _ _ ij
  exact ((e (a, i)).differentiable.mul (e (b, j)).differentiable).sub
    ((e (a, j)).differentiable.mul (e (b, i)).differentiable)

/-- For finite linear combinations of minors the first variation vanishes
against smooth compactly supported tests, the smooth-test case of Lemma 2.3. -/
theorem integral_fderiv_minor_sum_eq_zero {n N : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Fin N) (i j : ι → Fin n) (c : ι → ℝ)
    {Ω : Set (Euclidean n)} {u φ : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasWeakFDerivOn Ω u G) (hφ : SmoothCompactlySupportedIn Ω φ) :
    let dQ := fun x => fderiv ℝ (fun Y => ∑ t, c t * twoByTwoMinor (a t) (b t) (i t) (j t) Y)
      (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ φ x))
    IntegrableOn dQ Ω ∧ (∫ x in Ω, dQ x) = 0 := by
  let P (t : ι) := twoByTwoMinor (a t) (b t) (i t) (j t)
  let Z (x : Euclidean n) := gradientMatrix (G x)
  let H (x : Euclidean n) := gradientMatrix (fderiv ℝ φ x)
  let f (t : ι) (x : Euclidean n) := c t * fderiv ℝ (P t) (Z x) (H x)
  have heq (x : Euclidean n) :
      fderiv ℝ (fun Y => ∑ t, c t * P t Y) (Z x) (H x) = ∑ t, f t x := by
    have hd (t : ι) := (differentiable_twoByTwoMinor (a t) (b t) (i t) (j t) (Z x))
    rw [fderiv_fun_sum (fun t _ => (hd t).const_mul (c t))]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [fderiv_const_mul (hd t), smul_apply, smul_eq_mul]
  have hminor (t : ι) := integral_fderiv_minor_eq_zero (a t) (b t) (i t) (j t) hu hφ
  have hf (t : ι) : Integrable (f t) := (hminor t).1.const_mul (c t)
  change IntegrableOn (fun x => fderiv ℝ (fun Y => ∑ t, c t * P t Y) (Z x) (H x)) Ω ∧
    (∫ x in Ω, fderiv ℝ (fun Y => ∑ t, c t * P t Y) (Z x) (H x)) = 0
  simp_rw [heq]
  refine ⟨(integrable_finsetSum _ (fun t _ => hf t)).integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
  · rw [integral_finsetSum _ (fun t _ => hf t)]
    exact Finset.sum_eq_zero fun t _ => by
      change ∫ x, c t * fderiv ℝ (P t) (Z x) (H x) = _
      rw [integral_const_mul, (hminor t).2, mul_zero]
  · intro x hx
    have hd : fderiv ℝ φ x = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h => hx (hφ.2.2 h)
    have hZ : H x = 0 := by
      ext t
      simp only [H, hd, gradientMatrix, zero_apply]
      rfl
    simp only [f, hZ, map_zero, mul_zero, Finset.sum_const_zero]

end FatSingularSets
