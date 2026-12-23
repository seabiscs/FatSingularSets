module

public import FatSingularSets.CantorMeasure
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Center directions and cutoff clocks

The cutoff (chi) and the auxiliary clocks of Section 4 in
*Fat singular sets of minima of uniformly convex integrals*.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace FatSingularSets.CellCutoff

/-- The nonincreasing smooth cutoff fixed in (chi). -/
noncomputable def chi (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (r - 1)

@[fun_prop]
theorem contDiff_chi : ContDiff ℝ (↑(⊤ : ℕ∞)) chi :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem chi_antitone : Antitone chi := fun _ _ hab =>
  sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hab 1)) 1

theorem chi_mem_Icc (r : ℝ) : chi r ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem chi_eq_one {r : ℝ} (hr : r ≤ 1) : chi r = 1 := by
  rw [chi, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr), sub_zero]

theorem chi_eq_zero {r : ℝ} (hr : 2 ≤ r) : chi r = 0 := by
  rw [chi, Real.smoothTransition.one_of_one_le (by linarith only [hr]), sub_self]

/-- The standard basis vector in the space of copy indices. -/
noncomputable def branchBasis {m : ℕ} (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  PiLp.single 2 i 1

/-- The unit common direction (f_0) in (centres). -/
noncomputable def branchMean (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (Real.sqrt m)⁻¹ • ∑ i : Fin m, branchBasis i

theorem branchBasis_apply {m : ℕ} (i j : Fin m) :
    branchBasis i j = if j = i then 1 else 0 := by
  classical
  by_cases h : j = i <;> simp [branchBasis, PiLp.single_apply, h]

theorem branchMean_apply {m : ℕ} (j : Fin m) : branchMean m j = (Real.sqrt m)⁻¹ := by
  classical
  rw [branchMean, PiLp.smul_apply, smul_eq_mul]
  change (Real.sqrt m)⁻¹ * (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) j (∑ i : Fin m, branchBasis i)) = _
  rw [map_sum]
  simp [PiLp.proj_apply, branchBasis_apply]

@[simp]
theorem norm_branchBasis {m : ℕ} (i : Fin m) : ‖branchBasis i‖ = 1 := by
  simp [branchBasis, PiLp.norm_single]

theorem norm_branchMean {m : ℕ} (hm : 0 < m) : ‖branchMean m‖ = 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsq : ‖branchMean m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [branchMean_apply, inv_pow, Real.sq_sqrt hm'.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm'.ne']
  nlinarith only [norm_nonneg (branchMean m), hsq]

theorem inner_branchBasis_branchMean {m : ℕ} (i : Fin m) :
    ⟪branchBasis i, branchMean m⟫_ℝ = (Real.sqrt m)⁻¹ := by
  rw [branchBasis, EuclideanSpace.inner_single_left, branchMean_apply]
  simp


/-- The centers on the third coordinate axis in (centres). -/
noncomputable abbrev center (m : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin 3) :=
  iterationCenter (PiLp.single 2 (2 : Fin 3) (1 : ℝ)) m i

theorem norm_center_le {m : ℕ} (i : Fin m) : ‖center m i‖ ≤ 1 / 2 :=
  norm_iterationCenter_le _ (by simp [PiLp.norm_single]) i

theorem dist_center_eq {m : ℕ} (i j : Fin m) :
    dist (center m i) (center m j) =
      |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / (2 * m : ℝ) := by
  simp only [dist_eq_norm, center, iterationCenter]
  rw [← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, ← sub_div,
    add_sub_add_right_eq_sub, abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 * m : ℝ))]

/-- The upper transition scale in (defTe). -/
noncomputable def transitionScale (T ε : ℝ) : ℝ :=
  T * Real.exp (1 / ε)

theorem le_transitionScale {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    T ≤ transitionScale T ε := by
  have hex : 1 ≤ Real.exp (1 / ε) := Real.one_le_exp_iff.mpr (by positivity)
  simpa only [transitionScale, mul_one] using mul_le_mul_of_nonneg_left hex hT

theorem transitionScale_pos {T ε : ℝ} (hT : 0 < T) : 0 < transitionScale T ε :=
  mul_pos hT (Real.exp_pos _)

/-- The initial switch in (clocks). -/
noncomputable def zeta (r : ℝ) : ℝ := 1 - chi (2 * r)

@[fun_prop]
theorem contDiff_zeta : ContDiff ℝ (↑(⊤ : ℕ∞)) zeta :=
  contDiff_const.sub (contDiff_chi.comp (by fun_prop))

theorem zeta_mem_Icc (r : ℝ) : zeta r ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (chi_mem_Icc (2 * r)).2, sub_le_self _ (chi_mem_Icc (2 * r)).1⟩

theorem zeta_eq_zero {r : ℝ} (hr : r ≤ 1 / 2) : zeta r = 0 := by
  rw [zeta, chi_eq_one (by linarith only [hr]), sub_self]

theorem zeta_eq_one {r : ℝ} (hr : 1 ≤ r) : zeta r = 1 := by
  rw [zeta, chi_eq_zero (by linarith only [hr]), sub_zero]

/-- The logarithmic rotation clock in (clocks). -/
noncomputable def theta (T ε r : ℝ) : ℝ :=
  if T < r then 1 - chi (1 + ε * Real.log (r / T)) else 0

theorem theta_mem_Icc (T ε r : ℝ) : theta T ε r ∈ Icc (0 : ℝ) 1 := by
  unfold theta
  split_ifs
  · exact ⟨sub_nonneg.mpr (chi_mem_Icc _).2, sub_le_self _ (chi_mem_Icc _).1⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem theta_eq_zero {T ε r : ℝ} (hr : r ≤ T) : theta T ε r = 0 := by
  rw [theta, ite_eq_right hr.not_gt]

/-- On the positive axis the two branches agree with one smooth formula. -/
theorem theta_eq_formula {T ε r : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) (hr : 0 < r) :
    theta T ε r = 1 - chi (1 + ε * Real.log (r / T)) := by
  by_cases h : T < r
  · exact ite_eq_left h
  · have hlog : Real.log (r / T) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_iff₀ hT).mpr (by simpa using le_of_not_gt h))
    rw [theta, ite_eq_right h, chi_eq_one (by linarith only [mul_nonpos_of_nonneg_of_nonpos hε hlog]),
      sub_self]

theorem theta_eq_one {T ε r : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hr : transitionScale T ε ≤ r) : theta T ε r = 1 := by
  have hr' : 0 < r := (transitionScale_pos hT).trans_le hr
  have hdiv : Real.exp (1 / ε) ≤ r / T := (le_div_iff₀ hT).mpr (by
    simpa only [transitionScale, mul_comm T] using hr)
  have he : 1 / ε ≤ Real.log (r / T) := (Real.le_log_iff_exp_le (by positivity)).mpr hdiv
  rw [theta_eq_formula hT hε.le hr', chi_eq_zero, sub_zero]
  have hmul := (div_le_iff₀ hε).mp he
  linarith only [hmul]

theorem contDiffOn_theta {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (theta T ε) (Ioi 0) := by
  have hcomp : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun r : ℝ => Real.log (r / T)) (Ioi 0) :=
    (Real.contDiffOn_log.comp (by fun_prop) fun r hr => (div_pos (mem_Ioi.mp hr) hT).ne')
  have hFormula : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun r : ℝ => 1 - chi (1 + ε * Real.log (r / T))) (Ioi 0) :=
    contDiff_const.contDiffOn.sub
      (contDiff_chi.comp_contDiffOn (contDiff_const.contDiffOn.add
        (contDiff_const.contDiffOn.mul hcomp)))
  exact hFormula.congr (fun r hr => theta_eq_formula hT hε (mem_Ioi.mp hr))

/-- The vector before normalization in (clocks). -/
noncomputable def directionBlend {m : ℕ} (i : Fin m) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  (1 - t) • branchBasis i + t • branchMean m

theorem directionBlend_nonneg {m : ℕ} (i j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ directionBlend i t j := by
  have h : 0 ≤ branchBasis i j := by rw [branchBasis_apply]; split_ifs <;> norm_num
  have h' : 0 ≤ branchMean m j := by rw [branchMean_apply]; positivity
  change 0 ≤ (1 - t) * branchBasis i j + t * branchMean m j
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h) (mul_nonneg ht.1 h')

theorem directionBlend_norm_sq {m : ℕ} (i : Fin m) (t : ℝ) :
    ‖directionBlend i t‖ ^ 2 =
      (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * (Real.sqrt m)⁻¹ := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  rw [directionBlend, norm_add_sq_real, norm_smul, norm_smul, norm_branchBasis,
    norm_branchMean hm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_branchBasis_branchMean]
  ring

theorem directionBlend_norm_sq_ge {m : ℕ} (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ ‖directionBlend i t‖ ^ 2 := by
  rw [directionBlend_norm_sq]
  have hprod : 0 ≤ 2 * t * (1 - t) * (Real.sqrt m)⁻¹ := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  nlinarith only [hprod, sq_nonneg (t - 1 / 2)]

theorem directionBlend_norm_pos {m : ℕ} (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < ‖directionBlend i t‖ := by
  have hn := directionBlend_norm_sq_ge i ht
  rcases (norm_nonneg (directionBlend i t)).eq_or_lt with h | h
  · rw [← h] at hn
    norm_num at hn
  · exact h

/-- The normalized branch direction in (clocks). -/
noncomputable def directionClock {m : ℕ} (i : Fin m) (T ε r : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  ‖directionBlend i (theta T ε r)‖⁻¹ • directionBlend i (theta T ε r)

theorem directionClock_norm {m : ℕ} (i : Fin m) (T ε r : ℝ) :
    ‖directionClock i T ε r‖ = 1 := by
  have hn := directionBlend_norm_pos i (theta_mem_Icc T ε r)
  rw [directionClock, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne']

theorem directionClock_nonneg {m : ℕ} (i j : Fin m) (T ε r : ℝ) :
    0 ≤ directionClock i T ε r j := by
  change 0 ≤ ‖directionBlend i (theta T ε r)‖⁻¹ * directionBlend i (theta T ε r) j
  exact mul_nonneg (by positivity) (directionBlend_nonneg i j (theta_mem_Icc T ε r))

theorem directionClock_eq_basis {m : ℕ} (i : Fin m) {T ε r : ℝ} (hr : r ≤ T) :
    directionClock i T ε r = branchBasis i := by
  simp [directionClock, directionBlend, theta_eq_zero hr]

theorem directionClock_eq_mean {m : ℕ} (i : Fin m) {T ε r : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hr : transitionScale T ε ≤ r) :
    directionClock i T ε r = branchMean m := by
  simp [directionClock, directionBlend, theta_eq_one hT hε hr,
    norm_branchMean (Nat.zero_lt_of_lt i.isLt)]

theorem contDiffOn_directionClock {m : ℕ} (i : Fin m) {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (directionClock i T ε) (Ioi 0) := by
  have hB : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun r => directionBlend i (theta T ε r)) (Ioi 0) :=
    ((contDiff_const.contDiffOn.sub (contDiffOn_theta hT hε)).smul contDiff_const.contDiffOn).add
      ((contDiffOn_theta hT hε).smul contDiff_const.contDiffOn)
  have hBn (r : ℝ) : directionBlend i (theta T ε r) ≠ 0 :=
    norm_pos_iff.mp (directionBlend_norm_pos i (theta_mem_Icc T ε r))
  have hnorm := hB.norm ℝ (fun r _ => hBn r)
  exact (hnorm.inv (fun r _ => norm_ne_zero_iff.mpr (hBn r))).smul hB

/-- The integral part of the marker clock, with endpoint `r`. -/
noncomputable def etaPrimitive (S r : ℝ) : ℝ := ∫ t in 0..r, chi (t / S)

/-- The marker clock (clocks), with `S = Tε`. -/
noncomputable def eta (S r : ℝ) : ℝ := zeta r * etaPrimitive S r

/-- The frozen marker value on the final plateau. -/
noncomputable def etaFrozen (S : ℝ) : ℝ := S * ∫ t in 0..2, chi t

private theorem contDiff_integrand (S : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => chi (t / S)) :=
  contDiff_chi.comp (by fun_prop)

theorem etaPrimitive_hasDerivAt (S r : ℝ) :
    HasDerivAt (etaPrimitive S) (chi (r / S)) r := by
  have h := (contDiff_integrand S).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

@[fun_prop]
theorem contDiff_etaPrimitive (S : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (etaPrimitive S) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun r => (etaPrimitive_hasDerivAt S r).differentiableAt, ?_⟩
  rw [show deriv (etaPrimitive S) = (fun r => chi (r / S)) from
    funext fun r => (etaPrimitive_hasDerivAt S r).deriv]
  exact contDiff_integrand S

@[fun_prop]
theorem contDiff_eta (S : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (eta S) :=
  contDiff_zeta.mul (contDiff_etaPrimitive S)

theorem eta_eq_zero {S r : ℝ} (hr : r ≤ 1 / 2) : eta S r = 0 := by
  rw [eta, zeta_eq_zero hr, zero_mul]

theorem etaPrimitive_eq_self {S r : ℝ} (hS : 0 < S) (hr : r ≤ S) : etaPrimitive S r = r := by
  unfold etaPrimitive
  rw [intervalIntegral.integral_congr (g := fun _ => 1)]
  · simp
  · intro t ht
    apply chi_eq_one
    apply (div_le_iff₀ hS).mpr
    rw [one_mul]
    exact ht.2.trans (max_le hS.le hr)

theorem eta_eq_self {S r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ S) : eta S r = r := by
  rw [eta, zeta_eq_one hr, one_mul, etaPrimitive_eq_self (by linarith only [hr, hr']) hr']

theorem eta_eq_frozen {S r : ℝ} (hS : 1 ≤ S) (hr : 2 * S ≤ r) : eta S r = etaFrozen S := by
  have hS0 : 0 < S := by linarith only [hS]
  rw [eta, zeta_eq_one (by linarith only [hr, hS]), one_mul, etaPrimitive, etaFrozen,
    intervalIntegral.integral_comp_div chi hS0.ne', zero_div, smul_eq_mul]
  congr 1
  have hq : 2 ≤ r / S := (le_div_iff₀ hS0).mpr hr
  have hf := contDiff_chi.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 2)
    (hf.intervalIntegrable 2 (r / S))]
  rw [intervalIntegral.integral_congr (a := 2) (b := r / S) (g := fun _ => 0) (by
    intro t ht
    rw [uIcc_of_le hq] at ht
    exact chi_eq_zero ht.1)]
  simp


theorem etaPrimitive_nonneg_le {S r : ℝ} (hr : 0 ≤ r) :
    0 ≤ etaPrimitive S r ∧ etaPrimitive S r ≤ r := by
  have hc := (contDiff_integrand S).continuous
  refine ⟨intervalIntegral.integral_nonneg hr (fun t _ => (chi_mem_Icc (t / S)).1), ?_⟩
  have h := intervalIntegral.integral_mono_on (μ := volume) hr (hc.intervalIntegrable 0 r)
    (continuous_const.intervalIntegrable 0 r) (g := fun _ : ℝ => 1)
    (fun t _ => (chi_mem_Icc (t / S)).2)
  simpa only [etaPrimitive, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using h

theorem eta_mem_Icc {S r : ℝ} (hr : 0 ≤ r) : eta S r ∈ Icc (0 : ℝ) r := by
  rcases etaPrimitive_nonneg_le (S := S) hr with ⟨h₁, h₂⟩
  refine ⟨mul_nonneg (zeta_mem_Icc r).1 h₁, ?_⟩
  exact (mul_le_of_le_one_left h₁ (zeta_mem_Icc r).2).trans h₂

theorem etaPrimitive_mono (S : ℝ) : Monotone (etaPrimitive S) := by
  intro r t hrt
  have hc := (contDiff_integrand S).continuous
  have hin := intervalIntegral.integral_nonneg (μ := volume) hrt (fun x _ => (chi_mem_Icc (x / S)).1)
  unfold etaPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r)
    (hc.intervalIntegrable r t)]
  exact le_add_of_nonneg_right hin

theorem etaFrozen_mem_Icc {S : ℝ} (hS : 1 ≤ S) : etaFrozen S ∈ Icc S (2 * S) := by
  rw [← eta_eq_frozen hS le_rfl]
  refine ⟨?_, (eta_mem_Icc (by linarith only [hS] : 0 ≤ 2 * S)).2⟩
  calc
    S = etaPrimitive S S := (etaPrimitive_eq_self (by linarith only [hS]) le_rfl).symm
    _ ≤ etaPrimitive S (2 * S) := etaPrimitive_mono S (by linarith only [hS])
    _ = eta S (2 * S) := by rw [eta, zeta_eq_one (by linarith only [hS]), one_mul]

theorem one_le_eta {S r : ℝ} (hS : 1 ≤ S) (hr : 1 ≤ r) : 1 ≤ eta S r := by
  calc
    1 = etaPrimitive S 1 := (etaPrimitive_eq_self (by linarith only [hS]) hS).symm
    _ ≤ etaPrimitive S r := etaPrimitive_mono S hr
    _ = eta S r := by rw [eta, zeta_eq_one hr, one_mul]

/-- From radius one onward the derivative is the unswitched integrand. -/
theorem deriv_eta_of_one_le {S r : ℝ} (hr : 1 ≤ r) : deriv (eta S) r = chi (r / S) := by
  have hd : UniqueDiffWithinAt ℝ (Ici r) r := uniqueDiffWithinAt_Ici r
  have hEq : EqOn (eta S) (etaPrimitive S) (Ici r) := by
    intro x hx
    rw [eta, zeta_eq_one (hr.trans hx), one_mul]
  rw [← ((contDiff_eta S).differentiable (by simp) r).derivWithin hd,
    derivWithin_congr hEq (hEq (self_mem_Ici : r ∈ Ici r)),
    (etaPrimitive_hasDerivAt S r).differentiableAt.derivWithin hd,
    (etaPrimitive_hasDerivAt S r).deriv]

/-- The nonnegative derivative and logarithmic growth bound in (etabounds). -/
theorem eta_growth {S r : ℝ} (hS : 1 ≤ S) (hr : 1 ≤ r) :
    0 ≤ r * deriv (eta S) r ∧ r * deriv (eta S) r ≤ eta S r ∧ 1 ≤ eta S r := by
  have hr₀ := zero_le_one.trans hr
  rw [deriv_eta_of_one_le hr]
  refine ⟨mul_nonneg hr₀ (chi_mem_Icc _).1, ?_, one_le_eta hS hr⟩
  have hc := (contDiff_integrand S).continuous
  have h := intervalIntegral.integral_mono_on (μ := volume) hr₀ (continuous_const.intervalIntegrable 0 r)
    (hc.intervalIntegrable 0 r) (f := fun _ : ℝ => chi (r / S))
    (fun t ht => chi_antitone (div_le_div_of_nonneg_right ht.2 (zero_le_one.trans hS)))
  rw [eta, zeta_eq_one hr, one_mul]
  simpa only [etaPrimitive, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h


private theorem contDiff_deriv_chi : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv chi) :=
  (contDiff_infty_iff_deriv.mp contDiff_chi).2

private theorem contDiff_deriv_deriv_chi : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv (deriv chi)) :=
  (contDiff_infty_iff_deriv.mp contDiff_deriv_chi).2

private theorem chi_eventually_const_of_lt_one {r : ℝ} (hr : r < 1) :
    chi =ᶠ[𝓝 r] fun _ => 1 := by
  filter_upwards [Iio_mem_nhds hr] with t ht
  exact chi_eq_one (mem_Iio.mp ht).le

private theorem chi_eventually_const_of_two_lt {r : ℝ} (hr : 2 < r) :
    chi =ᶠ[𝓝 r] fun _ => 0 := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact chi_eq_zero (mem_Ioi.mp ht).le

theorem deriv_chi_eq_zero_of_two_lt {r : ℝ} (hr : 2 < r) : deriv chi r = 0 := by
  rw [(chi_eventually_const_of_two_lt hr).deriv_eq, deriv_const]

private theorem exists_abs_bound_of_eq_zero_outside {f : ℝ → ℝ} (hf : Continuous f)
    (hzero : ∀ r ∉ Icc (1 : ℝ) 2, f r = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r, |f r| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf.abs.continuousOn
    (α := ℝ) (K := Icc 1 2)
  refine ⟨max 0 B, le_max_left _ _, fun r => ?_⟩
  by_cases hr : r ∈ Icc (1 : ℝ) 2
  · exact (hB (mem_image_of_mem _ hr)).trans (le_max_right _ _)
  · rw [hzero r hr, abs_zero]
    exact le_max_left _ _

theorem chi_derivatives_bounded :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ r, |deriv chi r| ≤ B₁) ∧ (∀ r, |deriv (deriv chi) r| ≤ B₂) := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_abs_bound_of_eq_zero_outside contDiff_deriv_chi.continuous
    (fun r hr => by
      by_cases hl : r < 1
      · rw [(chi_eventually_const_of_lt_one hl).deriv_eq, deriv_const]
      · exact deriv_chi_eq_zero_of_two_lt (lt_of_not_ge (fun h => hr ⟨le_of_not_gt hl, h⟩)))
  obtain ⟨B₂, hB₂, h₂⟩ := exists_abs_bound_of_eq_zero_outside contDiff_deriv_deriv_chi.continuous
    (fun r hr => by
      have h : ∃ c : ℝ, chi =ᶠ[𝓝 r] fun _ => c := by
        by_cases hl : r < 1
        · exact ⟨1, chi_eventually_const_of_lt_one hl⟩
        · exact ⟨0, chi_eventually_const_of_two_lt
            (lt_of_not_ge (fun h => hr ⟨le_of_not_gt hl, h⟩))⟩
      obtain ⟨c, hc⟩ := h
      rw [hc.deriv.deriv_eq]
      simp)
  exact ⟨B₁, B₂, hB₁, hB₂, h₁, h₂⟩

private theorem eta_eventually_eq_switch_mul {S r : ℝ} (hS : 0 < S) (hr : r < S) :
    eta S =ᶠ[𝓝 r] fun t => zeta t * t := by
  filter_upwards [Iio_mem_nhds hr] with t ht
  rw [eta, etaPrimitive_eq_self hS (mem_Iio.mp ht).le]

private theorem eta_second_deriv_of_one_lt {S r : ℝ} (hr : 1 < r) :
    deriv (deriv (eta S)) r = deriv chi (r / S) / S := by
  have hEq : deriv (eta S) =ᶠ[𝓝 r] fun t => chi (t / S) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact deriv_eta_of_one_le (mem_Ioi.mp ht).le
  rw [hEq.deriv_eq]
  have hc := (contDiff_chi.differentiable (by simp) (r / S)).hasDerivAt
  have hg := (hasDerivAt_id r).div_const S
  simpa only [Function.comp_def, one_div, div_eq_mul_inv, id_eq, one_mul] using (hc.comp r hg).deriv

/-- The uniform first and second derivative bound for the marker clock in
(etabounds), for all transition scales at least four. -/
theorem eta_derivatives_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (S r : ℝ), 4 ≤ S → 0 < r →
      |deriv (eta S) r| + r * |deriv (deriv (eta S)) r| ≤ B := by
  obtain ⟨B₁, B₂, hB₁, hB₂, h₁, h₂⟩ := chi_derivatives_bounded
  let f (r : ℝ) := zeta r * r
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := contDiff_zeta.mul contDiff_id
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hddf := (contDiff_infty_iff_deriv.mp hdf).2
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (f := fun r : ℝ => |deriv f r| + 2 * |deriv (deriv f) r|)
    (hdf.continuous.abs.add (continuous_const.mul hddf.continuous.abs)).continuousOn
    (K := Icc 0 2)
  refine ⟨max K (1 + 2 * B₁), le_max_of_le_right (by linarith only [hB₁]),
    fun S r hS hr => ?_⟩
  have hS0 : 0 < S := by linarith only [hS]
  by_cases hr₂ : r < 2
  · have hEq : eta S =ᶠ[𝓝 r] f :=
      eta_eventually_eq_switch_mul hS0 (by linarith only [hS, hr₂])
    rw [hEq.deriv_eq, hEq.deriv.deriv_eq]
    exact (add_le_add (le_rfl (a := |deriv f r|)) (mul_le_mul_of_nonneg_right hr₂.le (abs_nonneg _))).trans
      ((hK (mem_image_of_mem _ ⟨hr.le, hr₂.le⟩)).trans (le_max_left _ _))
  · have hr₁ : 1 < r := by linarith only [show 2 ≤ r from le_of_not_gt hr₂]
    rw [deriv_eta_of_one_le hr₁.le, eta_second_deriv_of_one_lt hr₁, abs_of_nonneg (chi_mem_Icc _).1]
    have hsec : r * |deriv chi (r / S) / S| ≤ 2 * B₁ := by
      by_cases h : r / S ≤ 2
      · rw [abs_div, abs_of_pos hS0, show r * (|deriv chi (r / S)| / S) =
            (r / S) * |deriv chi (r / S)| by ring]
        exact mul_le_mul h (h₁ _) (abs_nonneg _) (by norm_num)
      · rw [deriv_chi_eq_zero_of_two_lt (lt_of_not_ge h), zero_div, abs_zero, mul_zero]
        positivity
    exact (add_le_add (chi_mem_Icc _).2 hsec).trans (le_max_right _ _)


private noncomputable def logClockArgument (T ε r : ℝ) : ℝ :=
  1 + ε * (Real.log r - Real.log T)

private theorem theta_eventually_eq_log {T ε r : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) (hr : 0 < r) :
    theta T ε =ᶠ[𝓝 r] fun t => 1 - chi (logClockArgument T ε t) := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  rw [theta_eq_formula hT hε (mem_Ioi.mp ht), Real.log_div (mem_Ioi.mp ht).ne' hT.ne',
    logClockArgument]

private theorem hasDerivAt_logClockArgument (T ε : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (logClockArgument T ε) (ε / r) r := by
  unfold logClockArgument
  rw [div_eq_mul_inv]
  exact (((Real.hasDerivAt_log hr.ne').sub_const (Real.log T)).const_mul ε).const_add 1

private theorem theta_hasDerivAt {T ε r : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) (hr : 0 < r) :
    HasDerivAt (theta T ε) (-(deriv chi (logClockArgument T ε r) * (ε / r))) r := by
  have hc := (contDiff_chi.differentiable (by simp) (logClockArgument T ε r)).hasDerivAt
  exact ((hc.comp r (hasDerivAt_logClockArgument T ε hr)).const_sub 1).congr_of_eventuallyEq
    (theta_eventually_eq_log hT hε hr)

private theorem theta_second_deriv {T ε r : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) (hr : 0 < r) :
    deriv (deriv (theta T ε)) r =
      (ε * deriv chi (logClockArgument T ε r) -
        ε ^ 2 * deriv (deriv chi) (logClockArgument T ε r)) / r ^ 2 := by
  have hEq : deriv (theta T ε) =ᶠ[𝓝 r]
      fun t => -(deriv chi (logClockArgument T ε t) * (ε / t)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (theta_hasDerivAt hT hε (mem_Ioi.mp ht)).deriv
  have hc := (contDiff_deriv_chi.differentiable (by simp) (logClockArgument T ε r)).hasDerivAt
  have hdiv : HasDerivAt (fun t : ℝ => ε / t) (ε * -(r ^ 2)⁻¹) r := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hr.ne').const_mul ε
  have hD : HasDerivAt
      (fun t => -(deriv chi (logClockArgument T ε t) * (ε / t)))
      (-(deriv (deriv chi) (logClockArgument T ε r) * (ε / r) * (ε / r) +
        deriv chi (logClockArgument T ε r) * (ε * -(r ^ 2)⁻¹))) r := by
    exact ((hc.comp r (hasDerivAt_logClockArgument T ε hr)).mul hdiv).neg
  rw [hEq.deriv_eq, hD.deriv]
  field_simp
  ring

/-- The uniform slow-rotation estimate for the logarithmic angle itself. -/
theorem theta_derivatives_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T ε r : ℝ), 0 < T → 0 ≤ ε → ε ≤ 1 → 0 < r →
      r * |deriv (theta T ε) r| + r ^ 2 * |deriv (deriv (theta T ε)) r| ≤ B * ε := by
  obtain ⟨B₁, B₂, hB₁, hB₂, h₁, h₂⟩ := chi_derivatives_bounded
  refine ⟨2 * B₁ + B₂, by positivity, fun T ε r hT hε hε₁ hr => ?_⟩
  let t := logClockArgument T ε r
  have hfirst : r * |deriv (theta T ε) r| ≤ B₁ * ε := by
    rw [(theta_hasDerivAt hT hε hr).deriv, abs_neg, abs_mul,
      abs_of_nonneg (div_nonneg hε hr.le)]
    rw [show r * (|deriv chi t| * (ε / r)) = |deriv chi t| * ε by field_simp]
    exact mul_le_mul_of_nonneg_right (h₁ t) hε
  have hsecond : r ^ 2 * |deriv (deriv (theta T ε)) r| ≤ (B₁ + B₂) * ε := by
    rw [theta_second_deriv hT hε hr, abs_div, abs_of_nonneg (sq_nonneg r),
      mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    have heps : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hε (sub_nonneg.mpr hε₁)]
    calc
      |ε * deriv chi t - ε ^ 2 * deriv (deriv chi) t| ≤
          |ε * deriv chi t| + |ε ^ 2 * deriv (deriv chi) t| := abs_sub _ _
      _ = ε * |deriv chi t| + ε ^ 2 * |deriv (deriv chi) t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ ε * B₁ + ε * B₂ := by
        exact add_le_add (mul_le_mul_of_nonneg_left (h₁ t) hε)
          (mul_le_mul heps (h₂ t) (abs_nonneg _) hε)
      _ = (B₁ + B₂) * ε := by ring
  linarith only [hfirst, hsecond]


private noncomputable def verticalDeriv (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (0, 1)

private theorem contDiffOn_verticalDeriv {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f S) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (verticalDeriv f) S :=
  (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hS (by simp))

private theorem hasDerivAt_vertical_comp {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {u r a : ℝ}
    (hf : DifferentiableAt ℝ f (u, g r)) (hg : HasDerivAt g a r) :
    HasDerivAt (fun t => f (u, g t)) (a * verticalDeriv f (u, g r)) r := by
  have hF : HasFDerivAt f (fderiv ℝ f (u, g r)) ((fun t => (u, g t)) r) := hf.hasFDerivAt
  have hp : HasDerivAt (fun t => (u, g t)) ((0, a) : ℝ × ℝ) r :=
    HasDerivAt.prodMk (hasDerivAt_const r u) hg
  have h := HasFDerivAt.comp_hasDerivAt r hF hp
  have heq : (0, a) = a • ((0, 1) : ℝ × ℝ) := by simp
  rw [heq, map_smul] at h
  exact h

private theorem contDiffOn_vertical_comp_theta {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f S) {u T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, (u, t) ∈ S) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun r => f (u, theta T ε r)) (Ioi 0) :=
  hf.comp (contDiff_const.contDiffOn.prodMk (contDiffOn_theta hT hε))
    (fun r _ => hu _ (theta_mem_Icc T ε r))

private theorem derivatives_vertical_comp_theta {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f S)
    {u T ε r : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) (hr : 0 < r)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, (u, t) ∈ S) :
    let g := theta T ε
    let z := (u, g r)
    deriv (fun t => f (u, g t)) r = deriv g r * verticalDeriv f z ∧
    deriv (deriv (fun t => f (u, g t))) r =
      deriv (deriv g) r * verticalDeriv f z +
        deriv g r ^ 2 * verticalDeriv (verticalDeriv f) z := by
  let g := theta T ε
  have hg := contDiffOn_theta hT hε
  have hg₁ (x : ℝ) (hx : 0 < x) : HasDerivAt g (deriv g x) x :=
    ((hg.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hf₁ (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t => f (u, g t)) (deriv g x * verticalDeriv f (u, g x)) x :=
    hasDerivAt_vertical_comp
      ((hf.contDiffAt (hS.mem_nhds (hu _ (theta_mem_Icc T ε x)))).differentiableAt (by simp))
      (hg₁ x hx)
  refine ⟨(hf₁ r hr).deriv, ?_⟩
  have heq : deriv (fun t => f (u, g t)) =ᶠ[𝓝 r] fun x => deriv g x * verticalDeriv f (u, g x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hf₁ x hx).deriv
  have hg₂smooth := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hg |>.2
  have hg₂ := ((hg₂smooth.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hf₂ := hasDerivAt_vertical_comp
    (((contDiffOn_verticalDeriv hS hf).contDiffAt
      (hS.mem_nhds (hu _ (theta_mem_Icc T ε r)))).differentiableAt (by simp)) (hg₁ r hr)
  change deriv (deriv (fun t => f (u, g t))) r =
    deriv (deriv g) r * verticalDeriv f (u, g r) +
      deriv g r ^ 2 * verticalDeriv (verticalDeriv f) (u, g r)
  calc
    _ = deriv (fun x => deriv g x * verticalDeriv f (u, g x)) r := heq.deriv_eq
    _ = _ := by
      have hD := (hg₂.mul hf₂).deriv
      change deriv (fun x => deriv g x * verticalDeriv f (u, g x)) r = _ at hD
      rw [hD]
      change _ = deriv (deriv g) r * verticalDeriv f (u, g r) +
        deriv g r ^ 2 * verticalDeriv (verticalDeriv f) (u, g r)
      ring

private theorem exists_vertical_derivative_bound {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f S)
    (hK : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |verticalDeriv f z| ≤ B ∧ |verticalDeriv (verticalDeriv f) z| ≤ B := by
  let W := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have h₁ := contDiffOn_verticalDeriv hS hf
  have h₂ := contDiffOn_verticalDeriv hS h₁
  have hc : ContinuousOn (fun z => |verticalDeriv f z| + |verticalDeriv (verticalDeriv f) z|) W :=
    (h₁.continuousOn.abs.add h₂.continuousOn.abs).mono hK
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc
  refine ⟨max 0 B, le_max_left _ _, fun z hz => ?_⟩
  have h := (hB (mem_image_of_mem _ hz)).trans (le_max_right 0 B)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩

private theorem vertical_comp_theta_derivatives_bounded {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f S)
    (hK : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u T ε r : ℝ), u ∈ Icc 0 1 → 0 < T → 0 ≤ ε → ε ≤ 1 → 0 < r →
      let h := fun t => f (u, theta T ε t)
      r * |deriv h r| + r ^ 2 * |deriv (deriv h) r| ≤ B * ε := by
  obtain ⟨A, hA, hbound⟩ := exists_vertical_derivative_bound hS hf hK
  obtain ⟨Q, hQ, hslow⟩ := theta_derivatives_bounded
  refine ⟨A * (Q + Q ^ 2), by positivity, fun u T ε r hu hT hε hε₁ hr => ?_⟩
  let g := theta T ε
  let z := (u, g r)
  obtain ⟨h₁, h₂⟩ := derivatives_vertical_comp_theta hS hf hT hε hr
    (fun t ht => hK ⟨hu, ht⟩)
  obtain ⟨hD₁, hD₂⟩ := hbound z ⟨hu, theta_mem_Icc T ε r⟩
  let a := r * |deriv g r|
  let b := r ^ 2 * |deriv (deriv g) r|
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a + b ≤ Q * ε := hslow T ε r hT hε hε₁ hr
  have ha' : a ≤ Q * ε := le_trans (le_add_of_nonneg_right hb) hab
  have ha₂ : a ^ 2 ≤ Q ^ 2 * ε := by
    calc
      _ ≤ (Q * ε) ^ 2 := pow_le_pow_left₀ ha ha' 2
      _ = Q ^ 2 * ε ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hε (sub_nonneg.mpr hε₁)]) (sq_nonneg _)
  dsimp only at h₁ h₂ ⊢
  rw [h₁, h₂, abs_mul]
  have hfirst : r * (|deriv g r| * |verticalDeriv f z|) ≤ A * a := by
    dsimp only [a]
    rw [← mul_assoc, mul_comm A]
    exact mul_le_mul_of_nonneg_left hD₁ ha
  have hsecond :
      r ^ 2 * |deriv (deriv g) r * verticalDeriv f z +
        deriv g r ^ 2 * verticalDeriv (verticalDeriv f) z| ≤ A * b + A * a ^ 2 := by
    calc
      _ ≤ r ^ 2 * (|deriv (deriv g) r| * |verticalDeriv f z| +
          |deriv g r| ^ 2 * |verticalDeriv (verticalDeriv f) z|) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
        calc
          _ ≤ |deriv (deriv g) r * verticalDeriv f z| +
                |deriv g r ^ 2 * verticalDeriv (verticalDeriv f) z| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_pow]
      _ = b * |verticalDeriv f z| + a ^ 2 * |verticalDeriv (verticalDeriv f) z| := by
        dsimp only [a, b]
        ring
      _ ≤ _ := by
        rw [mul_comm A b, mul_comm A (a ^ 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left hD₁ hb)
          (mul_le_mul_of_nonneg_left hD₂ (sq_nonneg a))
  calc
    _ ≤ A * a + (A * b + A * a ^ 2) := add_le_add hfirst hsecond
    _ = A * ((a + b) + a ^ 2) := by ring
    _ ≤ A * (Q * ε + Q ^ 2 * ε) := mul_le_mul_of_nonneg_left (add_le_add hab ha₂) hA
    _ = _ := by ring


private def blendSquare (z : ℝ × ℝ) : ℝ :=
  (1 - z.2) ^ 2 + z.2 ^ 2 + 2 * z.2 * (1 - z.2) * z.1

private noncomputable def blendCoefficient (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  (a + b * z.2) * blendSquare z ^ (-1 / 2 : ℝ)

private theorem blendSquare_pos {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    0 < blendSquare z := by
  have hp : 0 ≤ 2 * z.2 * (1 - z.2) * z.1 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz.2.1) (sub_nonneg.mpr hz.2.2)) hz.1.1
  unfold blendSquare
  nlinarith only [hp, sq_nonneg (z.2 - 1 / 2)]

private theorem isOpen_blendSquare_pos : IsOpen {z : ℝ × ℝ | 0 < blendSquare z} := by
  apply isOpen_lt continuous_const
  unfold blendSquare
  fun_prop

private theorem contDiffOn_blendCoefficient (a b : ℝ) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (blendCoefficient a b) {z : ℝ × ℝ | 0 < blendSquare z} := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) blendSquare := by unfold blendSquare; fun_prop
  unfold blendCoefficient
  exact (by fun_prop : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : ℝ × ℝ => a + b * z.2)).contDiffOn.mul
    (h.contDiffOn.rpow_const_of_ne fun z hz => (show 0 < blendSquare z from hz).ne')

private theorem inv_sqrt_mem_Icc {m : ℕ} (hm : 0 < m) :
    (Real.sqrt m)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : 1 ≤ Real.sqrt m := by
    have := Real.sq_sqrt (zero_le_one.trans hm₁)
    nlinarith only [this, hm₁, Real.sqrt_nonneg (m : ℝ)]
  exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_le_one_of_one_le₀ hsq⟩

private theorem directionClock_eq_blendCoefficients {m : ℕ} (i : Fin m) (T ε r : ℝ) :
    directionClock i T ε r =
      blendCoefficient 1 (-1) ((Real.sqrt m)⁻¹, theta T ε r) • branchBasis i +
      blendCoefficient 0 1 ((Real.sqrt m)⁻¹, theta T ε r) • branchMean m := by
  let t := theta T ε r
  let z := ((Real.sqrt m)⁻¹, t)
  have heq : blendSquare z = ‖directionBlend i t‖ ^ 2 :=
    (directionBlend_norm_sq i t).symm
  have hnorm : blendSquare z ^ (-1 / 2 : ℝ) = ‖directionBlend i t‖⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg (blendSquare_pos ⟨inv_sqrt_mem_Icc (Nat.zero_lt_of_lt i.isLt),
        theta_mem_Icc T ε r⟩).le, ← Real.sqrt_eq_rpow, heq, Real.sqrt_sq (norm_nonneg _)]
  change ‖directionBlend i t‖⁻¹ • directionBlend i t =
    blendCoefficient 1 (-1) z • branchBasis i + blendCoefficient 0 1 z • branchMean m
  rw [directionBlend, smul_add, smul_smul, smul_smul, blendCoefficient, blendCoefficient, hnorm]
  show _ = ((1 + (-1 : ℝ) * t) * ‖directionBlend i t‖⁻¹) • branchBasis i +
    ((0 + 1 * t) * ‖directionBlend i t‖⁻¹) • branchMean m
  simp only [directionBlend, neg_one_mul, zero_add, one_mul, sub_eq_add_neg, mul_comm]

/-- The uniform slow-rotation estimate (wslow) with a constant independent
of the number of copies. -/
theorem directionClock_derivatives_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m : ℕ} (i : Fin m) (T ε r : ℝ),
      0 < T → 0 ≤ ε → ε ≤ 1 → 0 < r →
      r * ‖deriv (directionClock i T ε) r‖ +
        r ^ 2 * ‖deriv (deriv (directionClock i T ε)) r‖ ≤ B * ε := by
  let S := {z : ℝ × ℝ | 0 < blendSquare z}
  have hS : IsOpen S := isOpen_blendSquare_pos
  have hK : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ S := fun _ hz => blendSquare_pos hz
  obtain ⟨B₁, hB₁, h₁⟩ := vertical_comp_theta_derivatives_bounded hS
    (contDiffOn_blendCoefficient 1 (-1)) hK
  obtain ⟨B₂, hB₂, h₂⟩ := vertical_comp_theta_derivatives_bounded hS
    (contDiffOn_blendCoefficient 0 1) hK
  refine ⟨B₁ + B₂, by positivity, fun {m} i T ε r hT hε hε₁ hr => ?_⟩
  let u := (Real.sqrt m)⁻¹
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hu := inv_sqrt_mem_Icc hm
  let f (t : ℝ) := blendCoefficient 1 (-1) (u, theta T ε t)
  let g (t : ℝ) := blendCoefficient 0 1 (u, theta T ε t)
  have hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (Ioi 0) :=
    contDiffOn_vertical_comp_theta (contDiffOn_blendCoefficient 1 (-1)) hT hε
      (fun t ht => hK ⟨hu, ht⟩)
  have hg : ContDiffOn ℝ (↑(⊤ : ℕ∞)) g (Ioi 0) :=
    contDiffOn_vertical_comp_theta (contDiffOn_blendCoefficient 0 1) hT hε
      (fun t ht => hK ⟨hu, ht⟩)
  have hD (x : ℝ) (hx : 0 < x) :
      deriv (directionClock i T ε) x =
        deriv f x • branchBasis i + deriv g x • branchMean m := by
    have hfd := ((hf.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    have hgd := ((hg.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
    have hsum : HasDerivAt
        (fun t => f t • branchBasis i + g t • branchMean m)
        (deriv f x • branchBasis i + deriv g x • branchMean m) x :=
      (hfd.smul_const (branchBasis i)).add (hgd.smul_const (branchMean m))
    exact (hsum.congr_of_eventuallyEq
      (Eventually.of_forall (directionClock_eq_blendCoefficients i T ε))).deriv
  have hD₂ : deriv (deriv (directionClock i T ε)) r =
      deriv (deriv f) r • branchBasis i + deriv (deriv g) r • branchMean m := by
    have heq : deriv (directionClock i T ε) =ᶠ[𝓝 r] fun x =>
        deriv f x • branchBasis i + deriv g x • branchMean m := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact hD x hx
    have hf' := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hf).2
    have hg' := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hg).2
    have hfd := ((hf'.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hgd := ((hg'.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    rw [heq.deriv_eq]
    exact ((hfd.smul_const (branchBasis i)).add (hgd.smul_const (branchMean m))).deriv
  have hnorm (a b : ℝ) :
      ‖a • branchBasis i + b • branchMean m‖ ≤ |a| + |b| := by
    simpa only [norm_smul, Real.norm_eq_abs, norm_branchBasis, norm_branchMean hm, mul_one]
      using norm_add_le (a • branchBasis i) (b • branchMean m)
  have hF := h₁ u T ε r hu hT hε hε₁ hr
  have hG := h₂ u T ε r hu hT hε hε₁ hr
  change r * |deriv f r| + r ^ 2 * |deriv (deriv f) r| ≤ B₁ * ε at hF
  change r * |deriv g r| + r ^ 2 * |deriv (deriv g) r| ≤ B₂ * ε at hG
  rw [hD r hr, hD₂]
  have hspeed := mul_le_mul_of_nonneg_left (hnorm (deriv f r) (deriv g r)) hr.le
  have hacc := mul_le_mul_of_nonneg_left
    (hnorm (deriv (deriv f) r) (deriv (deriv g) r)) (sq_nonneg r)
  linarith only [hspeed, hacc, hF, hG]


/-- Lemma 4.1 (l.6). All the clocks are smooth on the positive axis, with
the specified plateaus and a common constant independent of the scale,
the rotation speed, and the number of copies. -/
theorem clocks_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T ε : ℝ), 4 ≤ T → 0 < ε → ε < 1 →
      let S := transitionScale T ε
      (ContDiffOn ℝ (↑(⊤ : ℕ∞)) zeta (Ioi 0) ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) (theta T ε) (Ioi 0) ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) (eta S) (Ioi 0)) ∧
      (∀ r > (0 : ℝ), zeta r ∈ Icc 0 1 ∧
        (r ≤ 1 / 2 → zeta r = 0) ∧ (1 ≤ r → zeta r = 1)) ∧
      (∀ {m : ℕ}, 2 ≤ m → ∀ i : Fin m,
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) (directionClock i T ε) (Ioi 0) ∧
        ∀ r > (0 : ℝ),
          (r ≤ T → directionClock i T ε r = branchBasis i) ∧
          (S ≤ r → directionClock i T ε r = branchMean m) ∧
          ‖directionClock i T ε r‖ = 1 ∧
          (∀ j : Fin m, 0 ≤ directionClock i T ε r j) ∧
          r * ‖deriv (directionClock i T ε) r‖ +
            r ^ 2 * ‖deriv (deriv (directionClock i T ε)) r‖ ≤ B * ε) ∧
      (etaFrozen S ∈ Icc S (2 * S) ∧
        ∀ r > (0 : ℝ),
          (r ≤ 1 / 2 → eta S r = 0) ∧
          (1 ≤ r → r ≤ S → eta S r = r) ∧
          (2 * S ≤ r → eta S r = etaFrozen S) ∧
          (1 ≤ r → 0 ≤ r * deriv (eta S) r ∧ r * deriv (eta S) r ≤ eta S r ∧ 1 ≤ eta S r) ∧
          eta S r ∈ Icc 0 r ∧ |deriv (eta S) r| + r * |deriv (deriv (eta S)) r| ≤ B) := by
  obtain ⟨B_w, hB_w, hw⟩ := directionClock_derivatives_bounded
  obtain ⟨B_η, hB_η, hη⟩ := eta_derivatives_bounded
  refine ⟨max B_w B_η, hB_w.trans (le_max_left _ _), fun T ε hT hε hε₁ => ?_⟩
  let S := transitionScale T ε
  have hT₀ : 0 < T := by linarith only [hT]
  have hS : 4 ≤ S := hT.trans (le_transitionScale hT₀.le hε.le)
  have hS₁ : 1 ≤ S := by linarith only [hS]
  refine ⟨⟨contDiff_zeta.contDiffOn, contDiffOn_theta hT₀ hε.le, (contDiff_eta S).contDiffOn⟩,
    fun r _ => ⟨zeta_mem_Icc r, zeta_eq_zero, zeta_eq_one⟩, ?_, ?_⟩
  · intro m _ i
    refine ⟨contDiffOn_directionClock i hT₀ hε.le, fun r hr => ?_⟩
    exact ⟨directionClock_eq_basis i, directionClock_eq_mean i hT₀ hε,
      directionClock_norm i T ε r, fun j => directionClock_nonneg i j T ε r,
      (hw i T ε r hT₀ hε.le hε₁.le hr).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)⟩
  · exact ⟨etaFrozen_mem_Icc hS₁, fun r hr => ⟨eta_eq_zero, eta_eq_self, eta_eq_frozen hS₁,
      eta_growth hS₁, eta_mem_Icc hr.le, (hη S r hS hr).trans (le_max_right _ _)⟩⟩

end FatSingularSets.CellCutoff
