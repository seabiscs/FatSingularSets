module

public import FatSingularSets.LinearSystemDerivatives
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/-!
# Interior derivative energy bounds for the smooth system

These estimates iterate the weak energy inequality after differentiation
of the smooth equation.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

/-- A continuous map is in L² on a bounded ball. -/
theorem _root_.Continuous.memLp_two_ball {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {u : Euclidean n → Y} (hu : Continuous u) (x₀ : Euclidean n) (R : ℝ) :
    MemLp u 2 (volume.restrict (ball x₀ R)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (isCompact_closedBall x₀ R).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable B ((ae_restrict_iff' measurableSet_ball).mpr
    (.of_forall fun x hx => hB x (ball_subset_closedBall hx)))

private theorem integral_norm_sq_ball_mono {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] {u : Euclidean n → Y} (hu : Continuous u)
    {x₀ : Euclidean n} {r R : ℝ} (hr : r ≤ R) :
    (∫ x in ball x₀ r, ‖u x‖ ^ 2) ≤ ∫ x in ball x₀ R, ‖u x‖ ^ 2 :=
  setIntegral_mono_set ((hu.memLp_two_ball x₀ R).integrable_norm_pow (p := 2) (by decide))
    (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (ball_subset_ball hr))

/-- The Frobenius norm controls the operator norm in Euclidean coordinates. -/
theorem exists_norm_le_norm_gradientMatrix (n N : ℕ) :
    ∃ B > (0 : ℝ), ∀ F : Euclidean n →L[ℝ] Euclidean N, ‖F‖ ≤ B * ‖gradientMatrix F‖ := by
  let M := gradientMatrixCLM n N
  have hi : Injective M := by
    intro F G he
    apply ContinuousLinearMap.coe_injective
    apply (PiLp.basisFun 2 ℝ (Fin n)).ext
    intro j
    apply PiLp.ext
    intro i
    simp only [PiLp.basisFun_apply]
    exact congrArg (fun z : GradientMatrix N n => z (i, j)) he
  have hc : IsClosed (range M) := M.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi) |>.isClosed_range
  obtain ⟨B, hB⟩ := M.antilipschitz_of_injective_of_isClosed_range hi hc
  refine ⟨(B : ℝ) + 1, by positivity, fun F => ?_⟩
  exact (hB.le_mul_norm M.map_zero F).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The nested-ball energy bound for a smooth linear solution. Its constant
is independent of the particular coefficient form and the solution. -/
theorem exists_caccioppoli_ball {n N : ℕ} (x₀ : Euclidean n) {r R ν L : ℝ}
    (hr : 0 < r) (hrR : r < R) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
      {u : Euclidean n → Euclidean N},
      ‖A‖ ≤ L → (∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z) →
      ContDiff ℝ (↑(⊤ : ℕ∞)) u → SolvesLinearSystem A (ball x₀ R) (fderiv ℝ u) →
      (∫ x in ball x₀ r, ‖fderiv ℝ u x‖ ^ 2) ≤ C * ∫ x in ball x₀ R, ‖u x‖ ^ 2 := by
  let η : ContDiffBump x₀ := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hη : SmoothCompactlySupportedIn (ball x₀ R) (η : Euclidean n → ℝ) := ⟨
    η.contDiff, η.hasCompactSupport, η.tsupport_eq.subset.trans (closedBall_subset_ball (by dsimp [η]; linarith))⟩
  obtain ⟨B, hB⟩ := (hη.2.1.fderiv ℝ).exists_bound_of_continuous (hη.1.continuous_fderiv (by simp))
  obtain ⟨K, hK, hKm⟩ := exists_norm_le_norm_gradientMatrix n N
  let C₀ := (2 * L ^ 2 / ν) * (‖gradientMatrixCLM n N‖ * B) ^ 2 / (ν / 2)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨K ^ 2 * C₀ + 1, by positivity, ?_⟩
  intro A u hL hco hu h
  have hdu := hu.continuous_fderiv (by simp)
  have huW : HasW1pGradient 2 (ball x₀ R) u (fderiv ℝ u) :=
    ⟨hu.continuous.memLp_two_ball x₀ R, hdu.memLp_two_ball x₀ R,
      HasWeakFDerivOn.of_contDiffOn isOpen_ball (hu.of_le (by simp)).contDiffOn⟩
  have henergy := h.caccioppoli hν hL hco huW isOpen_ball hη hB
  have hdiv : (∫ x in ball x₀ R, ‖η x • gradientMatrix (fderiv ℝ u x)‖ ^ 2) ≤
      C₀ * (∫ x in ball x₀ R, ‖u x‖ ^ 2) := by
    dsimp only [C₀]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < ν / 2), mul_comm _ (ν / 2)]
    exact henergy
  let g (x : Euclidean n) := η x • gradientMatrix (fderiv ℝ u x)
  have hg : Continuous g := hη.1.continuous.smul ((gradientMatrixCLM n N).continuous.comp hdu)
  have hcomp (x : Euclidean n) (hx : x ∈ ball x₀ r) : ‖fderiv ℝ u x‖ ^ 2 ≤ K ^ 2 * ‖g x‖ ^ 2 := by
    have hηx := η.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp only [g, hηx, one_smul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hKm _) 2
  calc
    _ ≤ ∫ x in ball x₀ r, K ^ 2 * ‖g x‖ ^ 2 :=
      setIntegral_mono_on ((hdu.memLp_two_ball x₀ r).integrable_norm_pow (p := 2) (by decide))
        (((hg.memLp_two_ball x₀ r).integrable_norm_pow (p := 2) (by decide)).const_mul _) measurableSet_ball hcomp
    _ = K ^ 2 * ∫ x in ball x₀ r, ‖g x‖ ^ 2 := integral_const_mul _ _
    _ ≤ K ^ 2 * ∫ x in ball x₀ R, ‖g x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (integral_norm_sq_ball_mono hg hrR.le) (by positivity)
    _ ≤ K ^ 2 * (C₀ * ∫ x in ball x₀ R, ‖u x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (integral_nonneg (fun _ => sq_nonneg _))

/-- Bound the operator norm by the sum of its values on the standard basis. -/
theorem norm_clm_le_sum_basis {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Euclidean n →L[ℝ] Y) :
    ‖F‖ ≤ ∑ j : Fin n, ‖F (PiLp.single 2 j 1)‖ := by
  let e := PiLp.basisFun 2 ℝ (Fin n)
  apply F.opNorm_le_bound (by positivity)
  intro x
  have hre : x = ∑ j : Fin n, x j • (PiLp.single 2 j 1 : Euclidean n) := by
    simpa only [e, PiLp.basisFun_repr, PiLp.basisFun_apply] using (e.sum_repr x).symm
  calc
    ‖F x‖ = ‖∑ j : Fin n, x j • F (PiLp.single 2 j 1)‖ := by
      nth_rw 1 [hre]
      simp only [map_sum, map_smul]
    _ ≤ ∑ j : Fin n, ‖x j • F (PiLp.single 2 j 1)‖ := norm_sum_le _ _
    _ ≤ (∑ j : Fin n, ‖F (PiLp.single 2 j 1)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => by
        rw [norm_smul, mul_comm ‖F _‖]
        gcongr
        exact PiLp.norm_apply_le x j)

private theorem norm_iteratedFDeriv_succ_le_sum_directional {n N : ℕ} {u : Euclidean n → Euclidean N}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (k : ℕ) (x : Euclidean n) :
    ‖iteratedFDeriv ℝ (k + 1) u x‖ ≤ ∑ j : Fin n,
      ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ u y (PiLp.single 2 j 1)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hu' := hu.fderiv_right (m := (↑(⊤ : ℕ∞) : ℕ∞ω)) (by simp)
  have heq (j : Fin n) :
      iteratedFDeriv ℝ k (fderiv ℝ u) x m (PiLp.single 2 j 1) =
        iteratedFDeriv ℝ k (fun y => fderiv ℝ u y (PiLp.single 2 j 1)) x m :=
    (iteratedFDeriv_clm_apply_const_apply hu' (WithTop.coe_le_coe.mpr le_top)).symm
  apply (norm_clm_le_sum_basis _).trans
  simp_rw [heq, Finset.sum_mul]
  exact Finset.sum_le_sum (fun _ _ => ContinuousMultilinearMap.le_opNorm _ _)

/-- All positive derivative orders of a smooth linear solution have an
interior L² bound by the L² norm of its gradient on a larger ball. -/
theorem exists_integral_sq_iteratedFDeriv_succ_le {n N : ℕ} (k : ℕ)
    (x₀ : Euclidean n) {r R ν L : ℝ} (hr : 0 < r) (hrR : r < R) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
      {u : Euclidean n → Euclidean N},
      ‖A‖ ≤ L → (∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z) →
      ContDiff ℝ (↑(⊤ : ℕ∞)) u → SolvesLinearSystem A (ball x₀ R) (fderiv ℝ u) →
      (∫ x in ball x₀ r, ‖iteratedFDeriv ℝ (k + 1) u x‖ ^ 2) ≤
        C * ∫ x in ball x₀ R, ‖fderiv ℝ u x‖ ^ 2 := by
  induction k generalizing r R with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro A u hL hco hu h
    change (∫ x in ball x₀ r, ‖iteratedFDeriv ℝ 1 u x‖ ^ 2) ≤ 1 * _
    simp_rw [norm_iteratedFDeriv_one, one_mul]
    exact integral_norm_sq_ball_mono (hu.continuous_fderiv (by simp)) hrR.le
  | succ k ih =>
    let R₁ := (r + R) / 2
    have hr₁ : r < R₁ := by dsimp [R₁]; linarith
    have hR₁ : R₁ < R := by dsimp [R₁]; linarith
    have hR₁₀ := hr.trans hr₁
    obtain ⟨C, hC, hi⟩ := ih hr hr₁
    obtain ⟨D, hD, hCacc⟩ := exists_caccioppoli_ball (N := N) (L := L) x₀ hR₁₀ hR₁ hν
    refine ⟨n ^ 2 * (C * D) + 1, by positivity, ?_⟩
    intro A u hL hco hu h
    let u' (j : Fin n) (x : Euclidean n) := fderiv ℝ u x (PiLp.single 2 j 1)
    have hu' (j : Fin n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (u' j) :=
      (ContinuousLinearMap.apply ℝ _ (PiLp.single 2 j 1)).contDiff.comp (hu.fderiv_right (by simp))
    have hsol (j : Fin n) : SolvesLinearSystem A (ball x₀ R) (fderiv ℝ (u' j)) :=
      h.directionalDerivative hu _
    have hE (j : Fin n) : (∫ x in ball x₀ r, ‖iteratedFDeriv ℝ (k + 1) (u' j) x‖ ^ 2) ≤
        (C * D) * ∫ x in ball x₀ R, ‖fderiv ℝ u x‖ ^ 2 := by
      rw [mul_assoc]
      refine (hi hL hco (hu' j) ((hsol j).mono (ball_subset_ball hR₁.le))).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC.le
      refine (hCacc hL hco (hu' j) (hsol j)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact setIntegral_mono_on (((hu' j).continuous.memLp_two_ball x₀ R).integrable_norm_pow (p := 2) (by decide))
        (((hu.continuous_fderiv (by simp)).memLp_two_ball x₀ R).integrable_norm_pow (p := 2) (by decide))
        measurableSet_ball (fun x _ => by
          apply pow_le_pow_left₀ (norm_nonneg _)
          have hh := (fderiv ℝ u x).le_opNorm (PiLp.single 2 j 1)
          simpa [u', PiLp.norm_single] using hh)
    let g (j : Fin n) (x : Euclidean n) := ‖iteratedFDeriv ℝ (k + 1) (u' j) x‖
    have hg (j : Fin n) : IntegrableOn (fun x => g j x ^ 2) (ball x₀ r) :=
      MemLp.integrable_norm_pow (p := 2)
        (((hu' j).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).memLp_two_ball x₀ r) (by decide)
    have hsum : IntegrableOn (fun x => ∑ j : Fin n, g j x ^ 2) (ball x₀ r) :=
      integrable_finsetSum _ (fun j _ => hg j)
    have hpow (x : Euclidean n) :
        ‖iteratedFDeriv ℝ (k + 2) u x‖ ^ 2 ≤ n * ∑ j : Fin n, g j x ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedFDeriv_succ_le_sum_directional hu (k + 1) x) 2).trans ?_
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n => g j x))
    calc
      _ ≤ ∫ x in ball x₀ r, (n : ℝ) * ∑ j : Fin n, g j x ^ 2 :=
        setIntegral_mono_on
          (MemLp.integrable_norm_pow (p := 2)
            ((hu.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).memLp_two_ball x₀ r) (by decide))
          (hsum.const_mul _) measurableSet_ball (fun x _ => hpow x)
      _ = (n : ℝ) * ∑ j : Fin n, ∫ x in ball x₀ r, g j x ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ (fun j _ => hg j)]
      _ ≤ (n : ℝ) * ∑ _ : Fin n, (C * D) * (∫ x in ball x₀ R, ‖fderiv ℝ u x‖ ^ 2) := by
        gcongr with j
        exact hE j
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (n : ℝ) * ((n : ℝ) * ((C * D) * (∫ x in ball x₀ R, ‖fderiv ℝ u x‖ ^ 2))) =
          n ^ 2 * (C * D) * (∫ x in ball x₀ R, ‖fderiv ℝ u x‖ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg (fun _ => sq_nonneg _))

end FatSingularSets
