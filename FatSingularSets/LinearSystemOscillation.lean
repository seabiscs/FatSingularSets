module

public import FatSingularSets.LinearSystemEnergy
public import FatSingularSets.LinearSystemPointwise
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Gradient oscillation of smooth solutions

The derivative energy bounds and the pointwise estimate for a
compactly supported cutoff give a uniform bound for the derivative
of the smooth gradient in the interior.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace FatSingularSets

private theorem integral_norm_ball_le_sqrt {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {v : Euclidean n → Y} (hv : Continuous v) (r : ℝ) :
    (∫ x in ball 0 r, ‖v x‖) ≤
      Real.sqrt (∫ x in ball 0 r, ‖v x‖ ^ 2) * Real.sqrt ((volume (ball (0 : Euclidean n) r)).toReal) := by
  let μ : Measure (Euclidean n) := volume.restrict (ball 0 r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (isCompact_closedBall (0 : Euclidean n) r).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  have h₁ : MemLp (fun _ : Euclidean n => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have hvLp : MemLp (fun x => ‖v x‖) (ENNReal.ofReal 2) μ := by
    simpa using (hv.memLp_two_ball 0 r).norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall fun x => norm_nonneg (v x)) (.of_forall fun _ => zero_le_one) hvLp h₁
  simpa [Real.sqrt_eq_rpow, Real.rpow_two, μ, measureReal_def] using hh

set_option maxHeartbeats 600000 in
/-- Uniform pointwise bound for the derivative of the gradient of a smooth
solution on the concentric ball of radius one half. -/
theorem exists_linearSystem_gradient_derivative_bound {n N : ℕ} (hn : 0 < n)
    {ν L : ℝ} (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
      {u : Euclidean n → Euclidean N}, ‖A‖ ≤ L → (∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z) →
      ContDiff ℝ (↑(⊤ : ℕ∞)) u → SolvesLinearSystem A (ball 0 (3 / 4)) (fderiv ℝ u) →
      ∀ x ∈ closedBall 0 (1 / 2),
        ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * Real.sqrt (∫ z in ball 0 (3 / 4), ‖fderiv ℝ u z‖ ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let η : ContDiffBump (0 : (Euclidean n)) := ⟨1 / 2, 5 / 8, by norm_num, by norm_num⟩
  let U := ball (0 : (Euclidean n)) (2 / 3)
  let V := Real.sqrt ((volume U).toReal)
  let k := n + 1
  obtain ⟨Q, hQ, hpoint⟩ := exists_norm_le_integral_iteratedFDeriv (X := Euclidean n) (Y := Euclidean N)
  have hE (j : ℕ) := exists_integral_sq_iteratedFDeriv_succ_le
    (N := N) (L := L) (j + 1) (0 : (Euclidean n)) (show (0 : ℝ) < 2 / 3 by norm_num)
    (show (2 / 3 : ℝ) < 3 / 4 by norm_num) hν
  choose C hC hCi using hE
  have hη : ContDiff ℝ (↑(⊤ : ℕ∞)) (η : (Euclidean n) → ℝ) := η.contDiff
  have hB (j : ℕ) : ∃ B, ∀ x : (Euclidean n), ‖iteratedFDeriv ℝ j (η : (Euclidean n) → ℝ) x‖ ≤ B :=
    (η.hasCompactSupport.iteratedFDeriv j).exists_bound_of_continuous
      (hη.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  choose B hBi using hB
  have hB₀ (j : ℕ) := (norm_nonneg _).trans (hBi j 0)
  let a (j : ℕ) := (k.choose j : ℝ) * B j
  let H := ∑ j ∈ Finset.range (k + 1), a j * (Real.sqrt (C (k - j)) * V)
  have ha (j : ℕ) : 0 ≤ a j := mul_nonneg (Nat.cast_nonneg _) (hB₀ j)
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (by positivity)
  refine ⟨n ^ 2 * (Q * H) + 1, by positivity, ?_⟩
  intro A u hL hco hu h x hx
  let b (i : Fin n) : Euclidean n := PiLp.single 2 i 1
  let V₂ := fderiv ℝ (fderiv ℝ u)
  have hV₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) V₂ :=
    (hu.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).fderiv_right (by simp)
  have hpointwise (i j : Fin n) : ‖V₂ x (b i) (b j)‖ ≤ Q * H *
      Real.sqrt (∫ z in ball 0 (3 / 4), ‖fderiv ℝ u z‖ ^ 2) := by
    let V₁ (z : Euclidean n) := V₂ z (b i)
    let v (z : Euclidean n) := V₁ z (b j)
    let w (z : Euclidean n) := η z • v z
    let E := Real.sqrt (∫ z in ball (0 : Euclidean n) (3 / 4), ‖fderiv ℝ u z‖ ^ 2)
    have hV₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) V₁ := hV₂.clm_apply contDiff_const
    have hvs : ContDiff ℝ (↑(⊤ : ℕ∞)) v := hV₁.clm_apply contDiff_const
    have hws : ContDiff ℝ (↑(⊤ : ℕ∞)) w := hη.smul hvs
    have hwK : tsupport w ⊆ tsupport η := by
      apply closure_mono
      intro z hz
      by_contra hn
      exact hz (by simp [w, notMem_support.mp hn])
    have hwU : tsupport w ⊆ U :=
      hwK.trans (η.tsupport_eq.subset.trans (closedBall_subset_ball (by norm_num [η])))
    have hwK' : tsupport w ⊆ closedBall 0 1 :=
      hwK.trans (η.tsupport_eq.subset.trans (closedBall_subset_closedBall (by norm_num [η])))
    have hηx : η x = 1 := η.one_of_mem_closedBall hx
    have hpoint' := hpoint hws hwK' x (closedBall_subset_closedBall (by norm_num) hx)
    have hde (l : ℕ) (z : Euclidean n) :
        ‖iteratedFDeriv ℝ l v z‖ ≤ ‖iteratedFDeriv ℝ (l + 1 + 1) u z‖ := by
      have h₁ := norm_iteratedFDeriv_clm_apply_const (c := b j) (x := z) hV₁.contDiffAt
        (show (↑l : ℕ∞ω) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
      have h₂ := norm_iteratedFDeriv_clm_apply_const (c := b i) (x := z) hV₂.contDiffAt
        (show (↑l : ℕ∞ω) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
      rw [show ‖b j‖ = 1 by simp [b, PiLp.norm_single], one_mul] at h₁
      rw [show ‖b i‖ = 1 by simp [b, PiLp.norm_single], one_mul] at h₂
      rw [show ‖iteratedFDeriv ℝ l V₂ z‖ = ‖iteratedFDeriv ℝ (l + 1 + 1) u z‖ by
        dsimp only [V₂]; rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]] at h₂
      exact h₁.trans h₂
    have hL₁ (l : ℕ) : (∫ z in U, ‖iteratedFDeriv ℝ l v z‖) ≤
        Real.sqrt (C l) * V * E := by
      have hg := hCi l hL hco hu h
      change (∫ z in U, ‖iteratedFDeriv ℝ (l + 1 + 1) u z‖ ^ 2) ≤ _ at hg
      have hi := integral_norm_ball_le_sqrt
        (hvs.continuous_iteratedFDeriv (m := l) (WithTop.coe_le_coe.mpr le_top)) (2 / 3)
      change (∫ z in U, ‖iteratedFDeriv ℝ l v z‖) ≤
        Real.sqrt (∫ z in U, ‖iteratedFDeriv ℝ l v z‖ ^ 2) * V at hi
      have hcompare : (∫ z in U, ‖iteratedFDeriv ℝ l v z‖ ^ 2) ≤
          ∫ z in U, ‖iteratedFDeriv ℝ (l + 1 + 1) u z‖ ^ 2 :=
        integral_mono (MemLp.integrable_norm_pow (p := 2)
          ((hvs.continuous_iteratedFDeriv (m := l) (WithTop.coe_le_coe.mpr le_top)).memLp_two_ball 0 (2 / 3)) (by decide))
          (MemLp.integrable_norm_pow (p := 2)
          ((hu.continuous_iteratedFDeriv (m := l + 1 + 1) (WithTop.coe_le_coe.mpr le_top)).memLp_two_ball 0 (2 / 3)) (by decide))
          (fun z => pow_le_pow_left₀ (norm_nonneg _) (hde l z) 2)
      refine hi.trans ?_
      have hb := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hcompare.trans hg))
        (show 0 ≤ V by positivity)
      dsimp only [E]
      simpa only [Real.sqrt_mul (hC l).le, mul_right_comm] using hb
    have hsi (l : ℕ) : IntegrableOn (fun z => ‖iteratedFDeriv ℝ l v z‖) U := by
      let μ : Measure (Euclidean n) := volume.restrict U
      have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
        (isCompact_closedBall (0 : (Euclidean n)) (2 / 3)).measure_lt_top.ne (measure_mono ball_subset_closedBall))
      exact ((hvs.continuous_iteratedFDeriv (m := l) (WithTop.coe_le_coe.mpr le_top)).memLp_two_ball
        0 (2 / 3)).norm.integrable (by norm_num)
    have hsum : (∫ z, ‖iteratedFDeriv ℝ k w z‖) ≤ H * E := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · calc
          _ ≤ ∫ z in U, ∑ j ∈ Finset.range (k + 1), a j * ‖iteratedFDeriv ℝ (k - j) v z‖ := by
            refine setIntegral_mono_on ?_ (integrable_finsetSum _ (fun j _ => (hsi _).const_mul _))
              measurableSet_ball (fun z _ => ?_)
            · let μ : Measure (Euclidean n) := volume.restrict U
              have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
                (isCompact_closedBall (0 : (Euclidean n)) (2 / 3)).measure_lt_top.ne (measure_mono ball_subset_closedBall))
              exact ((hws.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).memLp_two_ball
                0 (2 / 3)).norm.integrable (by norm_num)
            · refine (norm_iteratedFDeriv_smul_le hη hvs z (WithTop.coe_le_coe.mpr le_top)).trans ?_
              exact Finset.sum_le_sum (fun j _ => by dsimp [a]; gcongr; exact hBi j z)
          _ = ∑ j ∈ Finset.range (k + 1), a j * (∫ z in U, ‖iteratedFDeriv ℝ (k - j) v z‖) := by
            rw [integral_finsetSum _ (fun j _ => (hsi _).const_mul _)]
            exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
          _ ≤ H * E := by
            simp only [H, Finset.sum_mul, mul_assoc]
            exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
              (by simpa only [mul_assoc] using hL₁ (k - j)) (ha j))
      · intro z hz
        have hz' : iteratedFDeriv ℝ k w z = 0 := image_eq_zero_of_notMem_tsupport
          (fun hh => hz (hwU (tsupport_iteratedFDeriv_subset k hh)))
        simp [hz']
    have hdim : Module.finrank ℝ (Euclidean n) = n := by simp
    rw [hdim, show n + 1 = k by rfl, show w x = v x by simp [w, hηx]] at hpoint'
    change ‖v x‖ ≤ Q * H * E
    exact hpoint'.trans ((mul_le_mul_of_nonneg_left hsum hQ.le).trans_eq (mul_assoc _ _ _).symm)
  let E := Real.sqrt (∫ z in ball (0 : Euclidean n) (3 / 4), ‖fderiv ℝ u z‖ ^ 2)
  change ‖V₂ x‖ ≤ _
  calc
    ‖V₂ x‖ ≤ ∑ i : Fin n, ‖V₂ x (b i)‖ := norm_clm_le_sum_basis _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖V₂ x (b i) (b j)‖ :=
      Finset.sum_le_sum (fun i _ => norm_clm_le_sum_basis _)
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, Q * H * E :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpointwise i j))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ((n : ℝ) * ((n : ℝ) * (Q * H * E))) = n ^ 2 * (Q * H) * E by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- The unnormalized squared L² oscillation of a smooth solution's gradient
decays with exponent dimension plus two on smaller concentric balls. -/
theorem exists_linearSystem_gradient_oscillation_smooth {n N : ℕ} (hn : 0 < n)
    {ν L : ℝ} (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {A : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
      {u : Euclidean n → Euclidean N}, ‖A‖ ≤ L → (∀ Z, ν * ‖Z‖ ^ 2 ≤ A Z Z) →
      ContDiff ℝ (↑(⊤ : ℕ∞)) u → SolvesLinearSystem A (ball 0 (3 / 4)) (fderiv ℝ u) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
        (∫ x in ball 0 θ, ‖fderiv ℝ u x - fderiv ℝ u 0‖ ^ 2) ≤
          C * θ ^ (n + 2) * (∫ z in ball 0 (3 / 4), ‖fderiv ℝ u z‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_linearSystem_gradient_derivative_bound (N := N) (L := L) hn hν
  let V := (volume (ball (0 : Euclidean n) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C ^ 2 * V + 1, by positivity, ?_⟩
  intro A u hL hco hu h θ hθ hθ'
  let X := Euclidean n
  let g := fderiv ℝ u
  let E := ∫ z in ball (0 : X) (3 / 4), ‖g z‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hg : ContDiff ℝ 1 g := hu.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have hLip := hbound hL hco hu h
  have hpt (x : X) (hx : x ∈ ball 0 θ) : ‖g x - g 0‖ ^ 2 ≤ (C * Real.sqrt E * θ) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hx' : x ∈ closedBall (0 : X) (1 / 2) := (closedBall_subset_closedBall hθ') (ball_subset_closedBall hx)
    have h₀ : (0 : X) ∈ closedBall 0 (1 / 2) := mem_closedBall_self (by norm_num)
    have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg.differentiable (by norm_num) z)
      hLip (convex_closedBall (0 : X) (1 / 2)) h₀ hx'
    rw [sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (by positivity))
  have hc : Continuous (fun x : X => g x - g 0) := hg.continuous.sub continuous_const
  have hi := (hc.memLp_two_ball 0 θ).integrable_norm_pow (p := 2) (by decide)
  have hθvol : (volume (ball (0 : X) θ)).toReal = θ ^ n * V := by
    rw [Measure.addHaar_ball_of_pos _ _ hθ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [X, V]
  have hfinite : IsFiniteMeasure (volume.restrict (ball (0 : X) θ)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (isCompact_closedBall (0 : X) θ).measure_lt_top.ne (measure_mono ball_subset_closedBall))
  calc
    _ ≤ ∫ _ in ball (0 : X) θ, (C * Real.sqrt E * θ) ^ 2 :=
      setIntegral_mono_on hi (integrable_const _) measurableSet_ball hpt
    _ = (θ ^ n * V) * (C * Real.sqrt E * θ) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hθvol]
    _ = (C ^ 2 * V) * θ ^ (n + 2) * E := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hE, pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ.le _)

end FatSingularSets
