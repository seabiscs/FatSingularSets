module

public import FatSingularSets.GehringApplication
public import FatSingularSets.HigherIntegrability
public import FatSingularSets.WeakDifferentiability
public import FatSingularSets.SingularDimension

@[expose] public section

/-!
# Local higher differentiability of uniformly convex minimizers
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FatSingularSets

set_option synthInstance.maxHeartbeats 100000 in
/-- The higher Sobolev exponent depends only on the dimensions and the
ellipticity constants. It applies to each local minimizer on its open domain. -/
theorem exists_uniform_localHasW1pGradient (n N : ℕ) (hn : 2 < n)
    {ν L : ℝ} (hν : 0 < ν) (hνL : ν ≤ L) :
    ∃ p : ℝ, 2 < p ∧ p ≤ n ∧
      ∀ {F : GradientMatrix N n → ℝ}, IsUniformlyConvexIntegrand ν L F →
      ∀ {Ω : Set (Euclidean n)}, IsOpen Ω →
      ∀ {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
      IsLocalMinimizer F Ω u G →
      ∀ x ∈ Ω, ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧
        ∃ D, HasW1pGradient (ENNReal.ofReal p) U G D := by
  let : NeZero n := ⟨by omega⟩
  let q := reverseHolderExponent n
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < q := by unfold q reverseHolderExponent; positivity
  have hq₂ : q < 2 := by
    unfold q reverseHolderExponent
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨C, hC, hnorm⟩ := exists_uniform_reverseHolder_hessian n N hn hν hνL
  obtain ⟨A, _, havg⟩ := exists_average_reverseHolder_power_of_norm_bound hn C hC
  let K := max 1 A
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨p, hp, hpn, hup⟩ := exists_hasW1pGradient_of_reverseHolder_norm_power hn hq hq₂ hK
  refine ⟨p, hp, hpn, ?_⟩
  intro F hF Ω hΩ u G hmin x hx
  obtain ⟨R, hR, hRΩ, D, hu, hG⟩ := hmin.exists_ball_hasW22Gradient hF hΩ hx
  have hRH : HasNormalizedReverseHolderOnBall (fun y => ‖D y‖ ^ q) x R (2 / q) K := by
    intro y r hr hsub
    have hu' : HasW1pGradient 2 (ball y (2 * r)) u G :=
      ⟨hu.1.mono_measure (Measure.restrict_mono hsub le_rfl),
        hu.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), hu.2.2.mono hsub⟩
    have hG' : HasW1pGradient 2 (ball y (2 * r)) G D :=
      ⟨hG.1.mono_measure (Measure.restrict_mono hsub le_rfl),
        hG.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), hG.2.2.mono hsub⟩
    have h := havg y hr hG'.2.1 (hnorm hF hΩ hmin y hr (hsub.trans hRΩ) hu' hG')
    have hqp : 1 / (2 / q) = q / 2 := by field_simp [hq.ne']
    have hpow (z : Euclidean n) : (‖D z‖ ^ q) ^ (2 / q) = ‖D z‖ ^ (2 : ℕ) := by
      rw [← Real.rpow_mul (norm_nonneg _), show q * (2 / q) = 2 by field_simp [hq.ne'],
        Real.rpow_two]
    have hnAvg : 0 ≤ ballAverage volume (fun z => ‖D z‖ ^ q) y (2 * r) := by
      rw [ballAverage, setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    change (ballAverage volume (fun z => (‖D z‖ ^ q) ^ (2 / q)) y r) ^ (1 / (2 / q)) ≤
      K * ballAverage volume (fun z => ‖D z‖ ^ q) y (2 * r)
    simp_rw [hpow, hqp]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 A) hnAvg)
  exact ⟨ball x (R / 2), isOpen_ball, mem_ball_self (by positivity), D, hup hR hG hRH⟩

/-- Every weak gradient of a local minimizer has a local Sobolev exponent
strictly above two, with one exponent valid on its open domain. -/
theorem IsLocalMinimizer.exists_uniform_localHasW1pGradient {n N : ℕ} (hn : 2 < n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G) :
    ∃ p : ℝ, 2 < p ∧ p ≤ n ∧
      ∀ x ∈ Ω, ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧
        ∃ D, HasW1pGradient (ENNReal.ofReal p) U G D := by
  obtain ⟨p, hp, hpn, h⟩ := FatSingularSets.exists_uniform_localHasW1pGradient n N hn hF.1 hF.2.1
  exact ⟨p, hp, hpn, h hF hΩ hmin⟩

/-- The strict upper bound for a local minimizer follows once the dyadic
regularity criterion is available for its gradient. -/
theorem IsLocalMinimizer.dimH_singularSet_lt_of_dyadic_criterion {n N : ℕ} (hn : 2 < n)
    {ν L : ℝ} {F : GradientMatrix N n → ℝ} (hF : IsUniformlyConvexIntegrand ν L F)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N} (hmin : IsLocalMinimizer F Ω u G)
    (hregular : ∀ x ∈ Ω, (∃ a, Tendsto (dyadicBallAverage volume G x) atTop (nhds a)) →
      Tendsto (dyadicBallExcess volume G x) atTop (nhds 0) → x ∈ regularSet Ω G) :
    dimH (singularSet Ω G) < ENNReal.ofReal ((n : ℝ) - 2) := by
  obtain ⟨p, hp, hpn, hgrad⟩ := hmin.exists_uniform_localHasW1pGradient hn hF hΩ
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  exact (dimH_singularSet_le_of_locally_hasW1pGradient (by omega) hp.le hpn hgrad hregular).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hn')).mpr (sub_lt_sub_left hp _))

/-- The gap below the ambient dimension minus two depends only on the
dimensions and ellipticity constants, given the dyadic regularity criterion. -/
theorem exists_uniform_dimH_singularSet_le_of_dyadic_criterion (n N : ℕ) (hn : 2 < n)
    {ν L : ℝ} (hν : 0 < ν) (hνL : ν ≤ L) :
    ∃ δ > 0, ∀ {F : GradientMatrix N n → ℝ}, IsUniformlyConvexIntegrand ν L F →
      ∀ {Ω : Set (Euclidean n)}, IsOpen Ω →
      ∀ {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
      IsLocalMinimizer F Ω u G →
      (∀ x ∈ Ω, (∃ a, Tendsto (dyadicBallAverage volume G x) atTop (nhds a)) →
        Tendsto (dyadicBallExcess volume G x) atTop (nhds 0) → x ∈ regularSet Ω G) →
      dimH (singularSet Ω G) ≤ ENNReal.ofReal ((n : ℝ) - 2 - δ) := by
  obtain ⟨p, hp, hpn, hgrad⟩ := exists_uniform_localHasW1pGradient n N hn hν hνL
  refine ⟨p - 2, sub_pos.mpr hp, ?_⟩
  intro F hF Ω hΩ u G hmin hregular
  rw [show (n : ℝ) - 2 - (p - 2) = (n : ℝ) - p by ring]
  exact dimH_singularSet_le_of_locally_hasW1pGradient (by omega) hp.le hpn
    (hgrad hF hΩ hmin) hregular

end FatSingularSets
