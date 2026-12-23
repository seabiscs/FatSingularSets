module

public import FatSingularSets.BallPoincare
public import FatSingularSets.WeakDifferentiability

@[expose] public section

/-!
# Sobolev–Poincaré estimates for second derivatives

The Sobolev conjugate of `2n/(n+2)` is `2`. On balls, the normalization
factors therefore cancel the radius arising from the derivative.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace FatSingularSets

/-- The subquadratic exponent with Sobolev conjugate two. -/
noncomputable def reverseHolderExponent (n : ℕ) : ℝ := 2 * n / (n + 2)

private theorem reverseHolderExponent_bounds {n : ℕ} (hn : 2 < n) :
    1 < reverseHolderExponent n ∧ reverseHolderExponent n < (n : ℝ) := by
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) + 2 := by linarith
  constructor
  · rw [reverseHolderExponent, lt_div_iff₀ hpos]
    linarith
  · rw [reverseHolderExponent, div_lt_iff₀ hpos]
    nlinarith

private theorem reverseHolderExponent_conjugate {n : ℕ} (hn : 2 < n) :
    (n : ℝ) * reverseHolderExponent n / (n - reverseHolderExponent n) = 2 := by
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  rw [div_eq_iff (sub_ne_zero.mpr (reverseHolderExponent_bounds hn).2.ne')]
  unfold reverseHolderExponent
  field_simp
  ring

private theorem sobolev_conjugate_one_lt {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    1 < (n : ℝ) * p / (n - p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  apply (lt_div_iff₀ (sub_pos.mpr hpn)).mpr
  rw [one_mul]
  exact (sub_lt_self _ hp0).trans_le (le_mul_of_one_le_right hn0 hp.le)

private theorem inverse_scale_sobolev {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {r : ℝ} (hr : 0 < r) :
    r * r⁻¹ ^ ((n : ℝ) / p) = r⁻¹ ^ ((n : ℝ) / ((n : ℝ) * p / (n - p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : 0 < (n : ℝ) := hp0.trans hpn
  have hs : (n : ℝ) / p = (n : ℝ) / ((n : ℝ) * p / (n - p)) + 1 := by
    field_simp
    ring
  rw [Real.inv_rpow hr.le, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_neg hr.le]
  conv_lhs => lhs; rw [← Real.rpow_one r]
  rw [← Real.rpow_add hr]
  congr 1
  linarith

private theorem sobolev_poincare_constant_ne_top (n : ℕ) [NeZero n] {p : ℝ}
    (hp : 1 ≤ p) : DeGiorgi.C_sobolevPoincare n p ≠ ⊤ := by
  change ENNReal.ofReal (DeGiorgi.C_gns n p) *
    (1 + DeGiorgi.C_unitBallExtensionGrad n p *
      (ENNReal.ofReal (DeGiorgi.C_poinc_val n) + 1)) ≠ ⊤
  have hC : DeGiorgi.C_unitBallExtensionGrad n p ≠ ⊤ := by
    unfold DeGiorgi.C_unitBallExtensionGrad
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by simp))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top hC (by simp)⟩)

/-- Scalar Sobolev–Poincaré on an arbitrary Euclidean ball. -/
theorem sobolev_poincare_ball_scalar {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {x₀ : Euclidean n} {r : ℝ} (hr : 0 < r)
    {u : Euclidean n → ℝ} {D : Euclidean n → Euclidean n →L[ℝ] ℝ}
    (hu : HasW1pGradient (ENNReal.ofReal p) (ball x₀ r) u D) :
    ∃ a : ℝ, eLpNorm (fun x => u x - a) (ENNReal.ofReal ((n : ℝ) * p / (n - p))) (volume.restrict (ball x₀ r)) ≤
      DeGiorgi.C_sobolevPoincare n p *
        eLpNorm D (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) := by
  let E := Euclidean n
  let q := ENNReal.ofReal p
  let pstar := (n : ℝ) * p / (n - p)
  let qstar := ENNReal.ofReal pstar
  let C := DeGiorgi.C_sobolevPoincare n p
  let B₁ := ball (0 : E) 1
  let Bᵣ := ball x₀ r
  let T (z : E) := x₀ + r • z
  let a := ⨍ y in B₁, u (T y) ∂volume
  let w := DeGiorgi.MemW1pWitness.ofFatHasW1pGradient hu
  let w₁ := w.rescale_to_unitBall hr
  let k (s : ℝ≥0∞) := ENNReal.ofReal (r⁻¹ ^ ((n : ℝ) / s.toReal))
  have hk : k qstar ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hr) _)).ne'
  have scale (f : E → ℝ) {s : ℝ≥0∞} (h₀ : s ≠ 0) (hfin : s ≠ ⊤) :
      eLpNorm (fun z => f (T z)) s (volume.restrict B₁) =
        k s * eLpNorm f s (volume.restrict Bᵣ) :=
    DeGiorgi.eLpNorm_rescale_to_unitBall hr h₀ hfin
  have hscale : ENNReal.ofReal r * k q = k qstar := by
    change ENNReal.ofReal r * ENNReal.ofReal (r⁻¹ ^ ((n : ℝ) / (ENNReal.ofReal p).toReal)) =
      ENNReal.ofReal (r⁻¹ ^ ((n : ℝ) / (ENNReal.ofReal pstar).toReal))
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hs0 : 0 < pstar := zero_lt_one.trans (sobolev_conjugate_one_lt hp hpn)
    rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hs0.le,
      ← ENNReal.ofReal_mul hr.le, inverse_scale_sobolev hp hpn hr]
  have hg (z : E) : ‖w₁.weakGrad z‖ = r • ‖D (T z)‖ := by
    change ‖r • w.weakGrad (T z)‖ = _
    rw [norm_smul, DeGiorgi.MemW1pWitness.norm_ofFatHasW1pGradient hu,
      Real.norm_of_nonneg hr.le, smul_eq_mul]
  have h := DeGiorgi.sobolev_poincare_unitBall hp hpn w₁
  change eLpNorm (fun z => (fun x => u x - a) (T z)) qstar (volume.restrict B₁) ≤
    C * eLpNorm (fun z => ‖w₁.weakGrad z‖) q (volume.restrict B₁) at h
  simp_rw [hg] at h
  have hp0 : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hp)
  have hs0 : qstar ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (zero_lt_one.trans (sobolev_conjugate_one_lt hp hpn))
  rw [show (fun z => r • ‖D (T z)‖) = r • (fun z => ‖D (T z)‖) from rfl,
    eLpNorm_const_smul, scale (fun x => u x - a) hs0 ENNReal.ofReal_ne_top,
    scale (fun x => ‖D x‖) hp0 ENNReal.ofReal_ne_top,
    eLpNorm_norm D hu.2.1.aestronglyMeasurable,
    Real.enorm_eq_ofReal hr.le] at h
  refine ⟨a, (ENNReal.mul_le_mul_iff_right hk ENNReal.ofReal_ne_top).1 ?_⟩
  exact h.trans_eq (by
    calc
      _ = C * ((ENNReal.ofReal r * k q) * eLpNorm D q (volume.restrict Bᵣ)) := by ac_rfl
      _ = _ := by
        rw [hscale]
        change C * (k qstar * eLpNorm D q (volume.restrict Bᵣ)) =
          k qstar * (C * eLpNorm D q (volume.restrict Bᵣ))
        ac_rfl)

set_option maxHeartbeats 1000000 in
/-- Sobolev–Poincaré on balls for a finite-dimensional target. -/
theorem sobolev_poincare_ball {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {x₀ : Euclidean n} {r : ℝ}, 0 < r →
      ∀ {u : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y},
        HasW1pGradient (ENNReal.ofReal p) (ball x₀ r) u D →
        ∃ a : Y,
          eLpNorm (fun x => u x - a) (ENNReal.ofReal ((n : ℝ) * p / (n - p))) (volume.restrict (ball x₀ r)) ≤
            C * eLpNorm D (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) := by
  let E := Euclidean n
  let qstar := ENNReal.ofReal ((n : ℝ) * p / (n - p))
  let ι := Fin (Module.finrank ℝ Y)
  let b := Module.finBasis ℝ Y
  let L (j : ι) := (b.coord j).toContinuousLinearMap
  let C₀ := DeGiorgi.C_sobolevPoincare n p
  let Cj (j : ι) : ℝ≥0∞ := ‖b j‖ₑ * C₀ * ‖L j‖ₑ
  let C := ∑ j, Cj j
  have hC : C ≠ ⊤ :=
    ((ENNReal.sum_lt_top).2 fun j _ => (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top enorm_ne_top (sobolev_poincare_constant_ne_top n
        hp.le)) enorm_ne_top).lt_top).ne
  refine ⟨C, hC, ?_⟩
  intro x₀ r hr u D hu
  let U := ball x₀ r
  let μ : Measure E := volume.restrict U
  let q := ENNReal.ofReal p
  let u' (j : ι) (x : E) := L j (u x)
  let D' (j : ι) (x : E) := (L j).comp (D x)
  have hu' (j : ι) : FatSingularSets.HasW1pGradient q U (u' j) (D' j) := by
    refine ⟨(L j).comp_memLp' hu.1, ?_, hu.2.2.clm_comp (L j)⟩
    exact (ContinuousLinearMap.compL ℝ E Y ℝ (L j)).comp_memLp' hu.2.1
  have hex (j : ι) :=
    sobolev_poincare_ball_scalar hp hpn hr (hu' j)
  choose a ha using hex
  refine ⟨∑ j, a j • b j, ?_⟩
  let f (j : ι) (x : E) := (u' j x - a j) • b j
  have heq : (fun x => u x - ∑ j, a j • b j) = ∑ j, f j := by
    funext x
    rw [Finset.sum_apply]
    have hx : u x = ∑ j, u' j x • b j := (b.sum_repr (u x)).symm
    rw [hx, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (sub_smul _ _ _).symm
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf (j : ι) : MemLp (f j) q μ := by
    let B : ℝ →L[ℝ] Y := ContinuousLinearMap.toSpanSingleton ℝ (b j)
    exact B.comp_memLp' ((hu' j).1.sub (memLp_const (a j)))
  have hDj (j : ι) : eLpNorm (fun x => ‖D' j x‖) q μ ≤ ‖L j‖ₑ * eLpNorm D q μ := by
    calc
      _ ≤ eLpNorm (‖L j‖ • (fun x => ‖D x‖)) q μ := by
        apply eLpNorm_mono_ae_real (hu' j).2.1.aestronglyMeasurable.norm
        apply Eventually.of_forall
        intro x
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (L j).opNorm_comp_le (D x)
      _ = _ := by rw [eLpNorm_const_smul, enorm_norm, eLpNorm_norm D hu.2.1.aestronglyMeasurable]
  have hfj (j : ι) : eLpNorm (f j) qstar μ ≤ Cj j * eLpNorm D q μ := by
    have hfnorm (x : E) : ‖f j x‖ = ‖b j‖ * ‖u' j x - a j‖ := by
      rw [show f j x = (u' j x - a j) • b j from rfl, norm_smul, mul_comm]
    have hmeas : AEStronglyMeasurable (fun x => u' j x - a j) μ :=
      (hu' j).1.aestronglyMeasurable.sub aestronglyMeasurable_const
    calc
      eLpNorm (f j) qstar μ = ‖b j‖ₑ * eLpNorm (fun x => u' j x - a j) qstar μ := by
        rw [← eLpNorm_norm (f j) (hf j).aestronglyMeasurable, show (fun x => ‖f j x‖) =
          ‖b j‖ • (fun x => ‖u' j x - a j‖) from funext hfnorm,
          eLpNorm_const_smul, enorm_norm, eLpNorm_norm _ hmeas]
      _ ≤ ‖b j‖ₑ * (C₀ * eLpNorm (fun x => ‖D' j x‖) q μ) := by
        gcongr
        rw [eLpNorm_norm _ (hu' j).2.1.aestronglyMeasurable]
        exact ha j
      _ ≤ ‖b j‖ₑ * (C₀ * (‖L j‖ₑ * eLpNorm D q μ)) := by
        gcongr
        exact hDj j
      _ = _ := by dsimp only [Cj]; ac_rfl
  change eLpNorm _ qstar μ ≤ C * eLpNorm D q μ
  rw [heq]
  calc
    _ ≤ ∑ j, eLpNorm (f j) qstar μ :=
      eLpNorm_sum_le (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (sobolev_conjugate_one_lt hp hpn).le)
    _ ≤ ∑ j, Cj j * eLpNorm D q μ :=
      Finset.sum_le_sum fun j _ => hfj j
    _ = _ := by simp only [C, Finset.sum_mul]



/-- The subquadratic specialization used in the reverse Hölder estimate. -/
theorem critical_sobolev_poincare_ball {n : ℕ} [NeZero n] (hn : 2 < n)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {x₀ : Euclidean n} {r : ℝ}, 0 < r →
      ∀ {u : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y},
        HasW1pGradient (ENNReal.ofReal (reverseHolderExponent n)) (ball x₀ r) u D →
        ∃ a : Y,
          eLpNorm (fun x => u x - a) 2 (volume.restrict (ball x₀ r)) ≤
            C * eLpNorm D (ENNReal.ofReal (reverseHolderExponent n)) (volume.restrict (ball x₀ r)) := by
  have h := sobolev_poincare_ball (reverseHolderExponent_bounds hn).1
    (reverseHolderExponent_bounds hn).2 Y
  rwa [reverseHolderExponent_conjugate hn, ENNReal.ofReal_ofNat] at h


/-- A fixed cutoff profile gives a uniform inverse-radius derivative bound. -/
theorem exists_uniform_ball_cutoff_compact (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : Euclidean n) {r : ℝ}, 0 < r →
      ∃ η : Euclidean n → ℝ,
        SmoothCompactlySupportedIn (ball y (7 * r / 4)) η ∧
        (∀ x ∈ ball y r, η x = 1) ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ B / r := by
  let E := Euclidean n
  let β : ContDiffBump (0 : E) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  have hb₁ : ContDiff ℝ 1 β := β.contDiff
  obtain ⟨B, hB⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb₁.continuous_fderiv (by norm_num))
  have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ β 0)).trans (hB 0)
  refine ⟨B, hB0, fun y r hr => ?_⟩
  let T (x : E) := r⁻¹ • (x - y)
  let η := β ∘ T
  have hT : ContDiff ℝ (↑(⊤ : ℕ∞)) T := by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) ((fun _ : E => r⁻¹) • (id - fun _ : E => y))
    exact contDiff_const.smul (contDiff_id.sub contDiff_const)
  have hdist (x : E) : dist (T x) 0 = r⁻¹ * dist x y := by
    rw [dist_zero_right, dist_eq_norm, show T x = r⁻¹ • (x - y) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hs : tsupport η ⊆ closedBall y (3 * r / 2) := by
    intro x hx
    have hx' := tsupport_comp_subset_preimage β hT.continuous hx
    change T x ∈ tsupport β at hx'
    rw [β.tsupport_eq, mem_closedBall, hdist] at hx'
    change r⁻¹ * dist x y ≤ 3 / 2 at hx'
    rw [mem_closedBall]
    have h := (inv_mul_le_iff₀ hr).mp hx'
    linarith
  refine ⟨η, ⟨β.contDiff.comp hT,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport η) hs,
    hs.trans (closedBall_subset_ball (by linarith))⟩, ?_, ?_⟩
  · intro x hx
    apply β.one_of_mem_closedBall
    rw [mem_closedBall, hdist]
    change r⁻¹ * dist x y ≤ 1
    exact (inv_mul_le_iff₀ hr).mpr (by simpa only [mul_one] using (mem_ball.mp hx).le)
  · intro x
    have hdT : HasFDerivAt T (r⁻¹ • ContinuousLinearMap.id ℝ E) x := by
      have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const y x)).const_smul r⁻¹
      rw [sub_zero] at h
      exact h
    have hbD := ((hb₁.differentiable (by norm_num) (T x)).hasFDerivAt.comp x hdT).fderiv
    rw [show fderiv ℝ η x = _ from hbD]
    calc
      _ ≤ ‖fderiv ℝ β (T x)‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * r⁻¹ := by
        apply mul_le_mul (hB _) _ (norm_nonneg _) hB0
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
      _ = _ := (div_eq_mul_inv _ _).symm


/-- A fixed cutoff profile gives a uniform inverse-radius derivative bound. -/
theorem exists_uniform_ball_cutoff (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : Euclidean n) {r : ℝ}, 0 < r →
      ∃ η : Euclidean n → ℝ,
        SmoothCompactlySupportedIn (ball y (2 * r)) η ∧
        (∀ x ∈ ball y r, η x = 1) ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ B / r := by
  obtain ⟨B, hB, h⟩ := exists_uniform_ball_cutoff_compact n
  refine ⟨B, hB, fun y r hr => ?_⟩
  obtain ⟨η, hη, hη₁, hηD⟩ := h y hr
  exact ⟨η, ⟨hη.1, hη.2.1, hη.2.2.trans (ball_subset_ball (by linarith))⟩, hη₁, hηD⟩

/-- A ball Sobolev map belongs to the Lebesgue space at its Sobolev conjugate. -/
theorem HasW1pGradient.memLp_sobolev_conjugate_on_ball {n : ℕ} [NeZero n] {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {x₀ : Euclidean n} {r : ℝ} (hr : 0 < r)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] {u : Euclidean n → Y} {D : Euclidean n → Euclidean n →L[ℝ] Y}
    (hu : HasW1pGradient (ENNReal.ofReal p) (ball x₀ r) u D) :
    MemLp u (ENNReal.ofReal ((n : ℝ) * p / (n - p))) (volume.restrict (ball x₀ r)) := by
  obtain ⟨C, hC, h⟩ := sobolev_poincare_ball hp hpn Y
  obtain ⟨a, ha⟩ := h hr hu
  let μ : Measure (Euclidean n) := volume.restrict (ball x₀ r)
  have : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hsub : MemLp (fun x => u x - a) (ENNReal.ofReal ((n : ℝ) * p / (n - p))) μ :=
    memLp_iff.mpr (ha.trans_lt (ENNReal.mul_lt_top hC.lt_top hu.2.1.eLpNorm_lt_top))
  have hadd := hsub.add (memLp_const (μ := μ) a)
  change MemLp (fun x => u x - a + a) _ _ at hadd
  simpa only [sub_add_cancel] using hadd


set_option synthInstance.maxHeartbeats 100000 in
/-- On a Euclidean ball, higher integrability of the second weak derivative
upgrades the map to the corresponding `W^{2,p}` space up to the Sobolev
conjugate of two. -/
theorem memW2p_of_hessian_memLp_on_ball {n N : ℕ} [NeZero n] (hn : 2 < n)
    {x₀ : Euclidean n} {r : ℝ} (hr : 0 < r)
    {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {H : Euclidean n → Euclidean n →L[ℝ] (Euclidean n →L[ℝ] Euclidean N)}
    (hu : HasW1pGradient 2 (ball x₀ r) u G) (hG : HasW1pGradient 2 (ball x₀ r) G H)
    {p : ℝ≥0∞} (hp : p ≤ ENNReal.ofReal ((n : ℝ) * 2 / (n - 2)))
    (hH : MemLp H p (volume.restrict (ball x₀ r))) :
    MemW2p p (ball x₀ r) u := by
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 1 < (2 : ℝ) := by norm_num
  have hu' : HasW1pGradient (ENNReal.ofReal 2) (ball x₀ r) u G := by simpa using hu
  have hG' : HasW1pGradient (ENNReal.ofReal 2) (ball x₀ r) G H := by simpa using hG
  have hμ : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huLp := (hu'.memLp_sobolev_conjugate_on_ball hp0 hn' hr).mono_exponent hp
  have hGLp := (hG'.memLp_sobolev_conjugate_on_ball hp0 hn' hr).mono_exponent hp
  exact ⟨G, H, ⟨huLp, hGLp, hu.2.2⟩, ⟨hGLp, hH, hG.2.2⟩⟩


private theorem volume_real_ball_mul {n : ℕ} (y : Euclidean n) {r : ℝ} (hr : 0 < r)
    (s : ℝ) :
    (volume : Measure (Euclidean n)).real (ball y (r * s)) =
      r ^ n * (volume : Measure (Euclidean n)).real (ball 0 s) := by
  rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume y hr s, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hr.le _), measureReal_def]

private theorem integral_norm_rpow_from_eLpNorm {X Y : Type*}
    [MeasurableSpace X] [NormedAddCommGroup Y] {μ : Measure X}
    {f : X → Y} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  rw [ENNReal.toReal_rpow, ← DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow hp hf,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) p)
      ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hf.norm)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private theorem volume_revHolder_scale {n : ℕ} (hn : 2 < n) (y : Euclidean n) {r : ℝ}
    (hr : 0 < r) :
    (volume.real (ball y (2 * r))) ^ (2 / reverseHolderExponent n) =
      (volume.real (ball (0 : Euclidean n) 2)) ^ (2 / reverseHolderExponent n) /
        volume.real (ball (0 : Euclidean n) 1) * (r ^ 2 * volume.real (ball y r)) := by
  let V₁ := (volume : Measure (Euclidean n)).real (ball 0 1)
  let V₂ := (volume : Measure (Euclidean n)).real (ball 0 2)
  let s := 2 / reverseHolderExponent n
  have h₁ : 0 < V₁ := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_ne_top
  have hsc : (n : ℝ) * s = n + 2 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    dsimp [s, reverseHolderExponent]
    field_simp
  have hVr : (volume : Measure (Euclidean n)).real (ball y r) = r ^ n * V₁ := by
    simpa only [mul_one] using volume_real_ball_mul y hr 1
  have hV₂r : (volume : Measure (Euclidean n)).real (ball y (2 * r)) = r ^ n * V₂ := by
    simpa only [mul_comm r (2 : ℝ)] using volume_real_ball_mul y hr 2
  change _ ^ s = V₂ ^ s / V₁ * (r ^ 2 * _)
  have h₂ : 0 ≤ V₂ := ENNReal.toReal_nonneg
  rw [hVr, hV₂r, Real.mul_rpow (pow_nonneg hr.le n) h₂,
    ← Real.rpow_natCast_mul hr.le n s, hsc, Real.rpow_add hr, Real.rpow_two,
    Real.rpow_natCast r n]
  field_simp

/-- Conversion from the scale-dependent norm inequality to the scale-free
inequality for averages used in Gehring's lemma. -/
theorem exists_average_reverseHolder_of_norm_bound {n : ℕ} (hn : 2 < n) (C : ℝ≥0∞)
    (hC : C ≠ ⊤) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] (y : Euclidean n) {r : ℝ} (_hr : 0 < r)
        {H : Euclidean n → Y}
        (_hH : MemLp H 2 (volume.restrict (ball y (2 * r)))),
        eLpNorm H 2 (volume.restrict (ball y r)) ≤
          C * ENNReal.ofReal r⁻¹ *
            eLpNorm H (ENNReal.ofReal (reverseHolderExponent n)) (volume.restrict (ball y (2 * r))) →
        (⨍ x in ball y r, (‖H x‖ ^ reverseHolderExponent n) ^ (2 / reverseHolderExponent n)) ≤
          C' * (⨍ x in ball y (2 * r), ‖H x‖ ^ reverseHolderExponent n) ^ (2 / reverseHolderExponent n) := by
  let q := reverseHolderExponent n
  let s := 2 / q
  let V₁ := (volume : Measure (Euclidean n)).real (ball 0 1)
  let V₂ := (volume : Measure (Euclidean n)).real (ball 0 2)
  let C' := C.toReal ^ 2 * (V₂ ^ s / V₁)
  have hV₁ : 0 < V₁ := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_ne_top
  have hV₂ : 0 ≤ V₂ := ENNReal.toReal_nonneg
  have hq : 0 < q := zero_lt_one.trans (reverseHolderExponent_bounds hn).1
  have hs : 0 ≤ s := by positivity
  refine ⟨C', by dsimp [C']; positivity, ?_⟩
  intro Y _ y r hr H hH hraw
  let μ₁ : Measure (Euclidean n) := volume.restrict (ball y r)
  let μ₂ : Measure (Euclidean n) := volume.restrict (ball y (2 * r))
  let m₁ := (volume : Measure (Euclidean n)).real (ball y r)
  let m₂ := (volume : Measure (Euclidean n)).real (ball y (2 * r))
  have hm₁ : 0 < m₁ := ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_ne_top
  have hm₂ : 0 < m₂ := ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne' measure_ball_ne_top
  have hμ : IsFiniteMeasure ((volume : Measure (Euclidean n)).restrict (ball y (2 * r))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hq₂ : ENNReal.ofReal q ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    unfold q reverseHolderExponent
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hH₁ : MemLp H 2 μ₁ := hH.mono_measure (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl)
  have hHq : MemLp H (ENNReal.ofReal q) μ₂ := hH.mono_exponent hq₂
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hHq.eLpNorm_ne_top) hraw
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)] at hreal
  let I₁ := ∫ x, ‖H x‖ ^ (2 : ℝ) ∂μ₁
  let I₂ := ∫ x, ‖H x‖ ^ q ∂μ₂
  have hI₁ : (eLpNorm H 2 μ₁).toReal ^ 2 = I₁ := by
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_two, I₁] using
      integral_norm_rpow_from_eLpNorm (p := 2) (by norm_num) hH₁.aestronglyMeasurable
  have hI₂ : (eLpNorm H (ENNReal.ofReal q) μ₂).toReal ^ 2 = I₂ ^ s := by
    change _ = (∫ x, ‖H x‖ ^ q ∂μ₂) ^ s
    rw [← integral_norm_rpow_from_eLpNorm hq hHq.aestronglyMeasurable,
      ← Real.rpow_mul ENNReal.toReal_nonneg,
      show q * s = 2 by dsimp [s]; field_simp, Real.rpow_two]
  have hI : I₁ ≤ (C.toReal * r⁻¹) ^ 2 * I₂ ^ s := by
    have h := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    change (eLpNorm H 2 μ₁).toReal ^ 2 ≤
      (C.toReal * r⁻¹ * (eLpNorm H (ENNReal.ofReal q) μ₂).toReal) ^ 2 at h
    simpa only [mul_pow, hI₁, hI₂] using h
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hscale : m₂ ^ s = V₂ ^ s / V₁ * (r ^ 2 * m₁) := volume_revHolder_scale hn y hr
  have he (x : Euclidean n) : (‖H x‖ ^ q) ^ s = ‖H x‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg _), show q * s = 2 by dsimp [s]; field_simp]
  change (⨍ x in ball y r, (‖H x‖ ^ q) ^ s) ≤ C' * (⨍ x in ball y (2 * r), ‖H x‖ ^ q) ^ s
  rw [show (fun x => (‖H x‖ ^ q) ^ s) = fun x => ‖H x‖ ^ (2 : ℝ) from funext he]
  simp_rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
  change I₁ / m₁ ≤ C' * (I₂ / m₂) ^ s
  apply (div_le_iff₀ hm₁).mpr
  calc
    I₁ ≤ (C.toReal * r⁻¹) ^ 2 * I₂ ^ s := hI
    _ = (C.toReal * r⁻¹) ^ 2 * ((I₂ / m₂) ^ s * m₂ ^ s) := by
      congr 1
      rw [← Real.mul_rpow (div_nonneg hI₂0 hm₂.le) hm₂.le, div_mul_cancel₀ _ hm₂.ne']
    _ = C' * (I₂ / m₂) ^ s * m₁ := by
      rw [hscale]
      dsimp [C']
      field_simp


/-- The Gehring form of the normalized comparison, with the smaller-ball
quadratic mean raised to `q/2`. -/
theorem exists_average_reverseHolder_power_of_norm_bound {n : ℕ} (hn : 2 < n)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] (y : Euclidean n) {r : ℝ} (_hr : 0 < r)
        {H : Euclidean n → Y}
        (_hH : MemLp H 2 (volume.restrict (ball y (2 * r)))),
        eLpNorm H 2 (volume.restrict (ball y r)) ≤
          C * ENNReal.ofReal r⁻¹ *
            eLpNorm H (ENNReal.ofReal (reverseHolderExponent n)) (volume.restrict (ball y (2 * r))) →
        (⨍ x in ball y r, ‖H x‖ ^ (2 : ℕ)) ^ (reverseHolderExponent n / 2) ≤
          K * (⨍ x in ball y (2 * r), ‖H x‖ ^ reverseHolderExponent n) := by
  let q := reverseHolderExponent n
  have hq : 0 < q := zero_lt_one.trans (reverseHolderExponent_bounds hn).1
  obtain ⟨A, hA, havg⟩ := exists_average_reverseHolder_of_norm_bound hn C hC
  refine ⟨A ^ (q / 2), Real.rpow_nonneg hA _, ?_⟩
  intro Y _ y r hr H hH hraw
  let I₁ := ⨍ x in ball y r, ‖H x‖ ^ (2 : ℕ)
  let I₂ := ⨍ x in ball y (2 * r), ‖H x‖ ^ q
  have hI₁ : 0 ≤ I₁ := by
    change 0 ≤ ⨍ x in ball y r, ‖H x‖ ^ (2 : ℕ)
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg (fun _ => sq_nonneg _))
  have hI₂ : 0 ≤ I₂ := by
    change 0 ≤ ⨍ x in ball y (2 * r), ‖H x‖ ^ q
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
  have h := havg y hr hH hraw
  change (⨍ x in ball y r, (‖H x‖ ^ q) ^ (2 / q)) ≤ A * I₂ ^ (2 / q) at h
  have he (x : Euclidean n) : (‖H x‖ ^ q) ^ (2 / q) = ‖H x‖ ^ (2 : ℕ) := by
    rw [← Real.rpow_mul (norm_nonneg _), show q * (2 / q) = 2 by field_simp, Real.rpow_two]
  simp_rw [he] at h
  change I₁ ^ (q / 2) ≤ A ^ (q / 2) * I₂
  calc
    _ ≤ (A * I₂ ^ (2 / q)) ^ (q / 2) := Real.rpow_le_rpow hI₁ h (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg hI₂ _), ← Real.rpow_mul hI₂,
        show (2 / q) * (q / 2) = 1 by field_simp, Real.rpow_one]

end FatSingularSets
