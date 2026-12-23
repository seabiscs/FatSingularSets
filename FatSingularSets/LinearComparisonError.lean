module

public import FatSingularSets.LinearComparison
public import FatSingularSets.LinearSystem

@[expose] public section

/-!
# Energy of the frozen-coefficient comparison error
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace FatSingularSets

/-- An (L^2) error in the flux gives a zero-boundary correction to a linear
solution, with an (L^2) estimate on the correction gradient. -/
theorem exists_linearComparison_of_flux_error_of_two_le {n N : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {ν : ℝ} (hν : 0 < ν) (hell : ∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 Ω u G)
    {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (hQ : MemLp Q 2 (volume.restrict Ω))
    (hstat : ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
      (∫ x in Ω, (A (gradientMatrix (G x)) + Q x) (gradientMatrix (fderiv ℝ φ x))) = 0) :
    ∃ (w : Euclidean n → Euclidean N) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      HasW1pZeroGradient 2 Ω w H ∧ HasW1pGradient 2 Ω (u + w) (G + H) ∧
      SolvesLinearSystem A Ω (G + H) ∧
      (∫ x in Ω, ‖gradientMatrix (H x)‖ ^ 2) ≤ ν⁻¹ ^ 2 * ∫ x in Ω, ‖Q x‖ ^ 2 := by
  obtain ⟨w, H, hw, hstatw, htest⟩ := exists_zeroTrace_linearSystem_of_two_le hn hΩ hbounded hν hell hQ
  let μ := volume.restrict Ω
  let Z := fun x => gradientMatrixCLM n N (H x)
  let Y := fun x => gradientMatrixCLM n N (G x)
  have hZ : MemLp Z 2 μ := hw.1.2.1.continuousLinearMap_comp (gradientMatrixCLM n N)
  have hY : MemLp Y 2 μ := hu.2.1.continuousLinearMap_comp (gradientMatrixCLM n N)
  have : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
    ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
      (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
  let ev : (GradientMatrix N n →L[ℝ] ℝ) →L[ℝ] GradientMatrix N n →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ _
  have hI {W : Euclidean n → GradientMatrix N n} (hW : MemLp W 2 μ) :
      Integrable (fun x => Q x (W x)) μ :=
    memLp_one_iff_integrable.mp (ev.memLp_of_bilin 1 hQ hW)
  have hA {V W : Euclidean n → GradientMatrix N n} (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
      Integrable (fun x => A (V x) (W x)) μ :=
    memLp_one_iff_integrable.mp (A.memLp_of_bilin 1 hV hW)
  refine ⟨w, H, hw, hu.add hw.1, ?_, ?_⟩
  · intro φ hφ
    let V := fun x => gradientMatrixCLM n N (fderiv ℝ φ x)
    have hV : MemLp V 2 μ :=
      (hφ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        (hφ.2.1.fderiv (𝕜 := ℝ)) |>.continuousLinearMap_comp (gradientMatrixCLM n N)
    have heq : (fun x => A (gradientMatrix ((G + H) x)) (V x)) =
        (fun x => A (Y x) (V x)) + (fun x => A (Z x) (V x)) := by
      funext x
      change A (gradientMatrixCLM n N (G x + H x)) (V x) = _
      rw [map_add, map_add, add_apply]
      rfl
    change (∫ x, A (gradientMatrix ((G + H) x)) (V x) ∂μ) = 0
    rw [heq]
    change (∫ x, A (Y x) (V x) + A (Z x) (V x) ∂μ) = 0
    rw [integral_add (hA hY hV) (hA hZ hV)]
    have hs := hstat φ hφ
    change (∫ x, (A (Y x) + Q x) (V x) ∂μ) = 0 at hs
    simp only [add_apply] at hs
    rw [integral_add (hA hY hV) (hI hV)] at hs
    have hwstat := hstatw φ hφ
    change (∫ x, A (Z x) (V x) ∂μ) = ∫ x, Q x (V x) ∂μ at hwstat
    rw [hwstat]
    exact hs
  · let J := ∫ x, ‖Z x‖ ^ 2 ∂μ
    let S := ∫ x, ‖Q x‖ ^ 2 ∂μ
    have hJ : Integrable (fun x => ‖Z x‖ ^ 2) μ := hZ.integrable_norm_pow (by decide)
    have hS : Integrable (fun x => ‖Q x‖ ^ 2) μ := hQ.integrable_norm_pow (by decide)
    have ht : ν * J ≤ ∫ x, Q x (Z x) ∂μ := by
      change (∫ x, A (Z x) (Z x) ∂μ) = ∫ x, Q x (Z x) ∂μ at htest
      rw [← htest, ← integral_const_mul]
      exact integral_mono (hJ.const_mul _) (hA hZ hZ) (fun x => hell (Z x))
    have hupper : (∫ x, Q x (Z x) ∂μ) ≤ ν / 2 * J + (2 * ν)⁻¹ * S := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hJ.const_mul _) (hS.const_mul _)]
      refine integral_mono (hI hZ) ((hJ.const_mul _).add (hS.const_mul _)) (fun x => ?_)
      calc
        Q x (Z x) ≤ ‖Q x‖ * ‖Z x‖ := (le_abs_self _).trans ((Q x).le_opNorm _)
        _ ≤ ν / 2 * ‖Z x‖ ^ 2 + (2 * ν)⁻¹ * ‖Q x‖ ^ 2 := by
          have hd : 0 < 2 * ν := by positivity
          have he : ν / 2 * ‖Z x‖ ^ 2 + (2 * ν)⁻¹ * ‖Q x‖ ^ 2 =
              (ν ^ 2 * ‖Z x‖ ^ 2 + ‖Q x‖ ^ 2) / (2 * ν) := by
            field_simp
          rw [he]
          exact (le_div_iff₀ hd).mpr (by nlinarith only [sq_nonneg (ν * ‖Z x‖ - ‖Q x‖)])
    change J ≤ ν⁻¹ ^ 2 * S
    rw [inv_pow, inv_mul_eq_div]
    apply (le_div_iff₀ (show 0 < ν ^ 2 by positivity)).mpr
    have hs := ht.trans hupper
    rw [inv_mul_eq_div] at hs
    have hh := (le_div_iff₀ (show 0 < 2 * ν by positivity)).mp
      (show ν * J - ν / 2 * J ≤ S / (2 * ν) by linarith)
    nlinarith only [hh]

/-- Linear comparison and its correction estimate in source dimension at least three. -/
theorem exists_linearComparison_of_flux_error {n N : ℕ} (hn : 3 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {ν : ℝ} (hν : 0 < ν) (hell : ∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z)
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasW1pGradient 2 Ω u G)
    {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (hQ : MemLp Q 2 (volume.restrict Ω))
    (hstat : ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
      (∫ x in Ω, (A (gradientMatrix (G x)) + Q x) (gradientMatrix (fderiv ℝ φ x))) = 0) :
    ∃ (w : Euclidean n → Euclidean N) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      HasW1pZeroGradient 2 Ω w H ∧ HasW1pGradient 2 Ω (u + w) (G + H) ∧
      SolvesLinearSystem A Ω (G + H) ∧
      (∫ x in Ω, ‖gradientMatrix (H x)‖ ^ 2) ≤ ν⁻¹ ^ 2 * ∫ x in Ω, ‖Q x‖ ^ 2 :=
  exists_linearComparison_of_flux_error_of_two_le (by omega) hΩ hbounded hν hell hu hQ hstat

end FatSingularSets
