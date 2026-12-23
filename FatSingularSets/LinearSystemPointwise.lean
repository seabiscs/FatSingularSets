module

public import FatSingularSets.LinearSystem
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Interior pointwise estimate for a smooth compactly supported map

The proof averages Taylor's formula along lines whose endpoints lie
outside the support. The order of differentiation balances the volume
factor from dilation.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology Interval Nat

namespace FatSingularSets

section Pointwise

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [Measure.IsAddHaarMeasure (volume : Measure X)] [FiniteDimensional ℝ X]
    [BorelSpace X] [MeasureSpace X] [CompleteSpace Y] in
private theorem iteratedDeriv_affineLine {w : X → Y}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (x y : X) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => w (x + s • y)) t =
      iteratedFDeriv ℝ k w (x + t • y) (fun _ => y) := by
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  let f (z : X) := w (x + z)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) f := hw.comp (contDiff_const.add contDiff_id)
  have hchange : (fun s : ℝ => w (x + s • y)) = f ∘ L := rfl
  rw [hchange, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hc t (by exact WithTop.coe_le_coe.mpr le_top)]
  change iteratedFDeriv ℝ k f (t • y) (fun _ => (1 : ℝ) • y) = _
  simp only [one_smul, f, ← iteratedFDeriv_comp_add_left]

omit [Measure.IsAddHaarMeasure (volume : Measure X)] [FiniteDimensional ℝ X]
    [BorelSpace X] [MeasureSpace X] in
private theorem norm_le_affineLine_integral {w : X → Y}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) {x y : X} (k : ℕ) {D : ℝ}
    (hyD : ‖y‖ ≤ D) (hz : (fun s : ℝ => w (x + s • y)) =ᶠ[𝓝 1] 0) :
    ‖w x‖ ≤ (D ^ (k + 1) / k !) *
      ∫ t : ℝ in Ioc 0 1, t ^ k * ‖iteratedFDeriv ℝ (k + 1) w (x + t • y)‖ := by
  let f (s : ℝ) := w (x + s • y)
  have hfc : ContDiff ℝ (↑(⊤ : ℕ∞)) f := hw.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hk : (↑(k + 1 : ℕ) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hud : UniqueDiffOn ℝ (uIcc (1 : ℝ) 0) := uniqueDiffOn_uIcc (by norm_num)
  have hOne : (1 : ℝ) ∈ uIcc 1 0 := left_mem_uIcc
  have ht0 : taylorWithinEval f k (uIcc 1 0) 1 0 = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hd : (↑j : ℕ∞ω) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDerivWithin_eq_iteratedDeriv hud (hfc.of_le hd).contDiffAt hOne]
    have hzero := hz.iteratedDeriv_eq j
    change iteratedDeriv j f 1 = iteratedDeriv j (fun _ => (0 : Y)) 1 at hzero
    simp [hzero]
  have hTaylor := taylor_integral_remainder (x₀ := 1) (x := 0) (n := k)
    (hfc.of_le hk).contDiffOn
  rw [ht0, sub_zero, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le zero_le_one] at hTaylor
  have hf0 : f 0 = w x := by simp [f]
  rw [hf0] at hTaylor
  let g (t : ℝ) := (((0 : ℝ) - t) ^ k / k !) • iteratedDeriv (k + 1) f t
  have heq : (∫ t in Ioc (0 : ℝ) 1,
      (((0 : ℝ) - t) ^ k / k !) • iteratedDerivWithin (k + 1) f (uIcc 1 0) t) =
        ∫ t in Ioc (0 : ℝ) 1, g t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht' : t ∈ uIcc (1 : ℝ) 0 := by
      rw [uIcc_comm, uIcc_of_le zero_le_one]
      exact Ioc_subset_Icc_self ht
    change (((0 : ℝ) - t) ^ k / k !) • iteratedDerivWithin (k + 1) f (uIcc 1 0) t = g t
    rw [iteratedDerivWithin_eq_iteratedDeriv hud (hfc.of_le hk).contDiffAt ht']
  rw [heq] at hTaylor
  have hgi : IntegrableOn (fun t => ‖g t‖) (Ioc 0 1) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    exact (by
      unfold g
      apply ContinuousOn.norm
      exact ((continuous_const.sub continuous_id).pow k |>.div_const _).continuousOn.smul
        ((hfc.of_le hk).continuous_iteratedDeriv (k + 1) le_rfl).continuousOn :
      ContinuousOn (fun t => ‖g t‖) (Icc 0 1)).integrableOn_compact isCompact_Icc
  have hDi : Continuous (fun t : ℝ => t ^ k * ‖iteratedFDeriv ℝ (k + 1) w (x + t • y)‖) :=
    (continuous_id.pow k).mul (((hw.of_le hk).continuous_iteratedFDeriv le_rfl).norm.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hDi' : IntegrableOn (fun t : ℝ => (D ^ (k + 1) / k !) *
      (t ^ k * ‖iteratedFDeriv ℝ (k + 1) w (x + t • y)‖)) (Ioc 0 1) :=
    (((continuous_const.mul hDi).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hTaylor, norm_neg]
  refine (norm_integral_le_integral_norm g).trans ?_
  rw [← integral_const_mul]
  apply setIntegral_mono_on hgi hDi' measurableSet_Ioc
  intro t ht
  have hD₀ : 0 ≤ D := (norm_nonneg y).trans hyD
  have hp := pow_le_pow_left₀ (norm_nonneg y) hyD (k + 1)
  have ht₀ := ht.1.le
  have hn : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hder := (iteratedFDeriv ℝ (k + 1) w (x + t • y)).le_opNorm (fun _ => y)
  have hder' : ‖iteratedDeriv (k + 1) f t‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) w (x + t • y)‖ * D ^ (k + 1) := by
    rw [show iteratedDeriv (k + 1) f t = _ from iteratedDeriv_affineLine hw x y (k + 1) t]
    exact hder.trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr)
  change ‖(((0 : ℝ) - t) ^ k / k !) • iteratedDeriv (k + 1) f t‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, zero_sub, abs_neg, abs_of_nonneg ht₀,
    abs_of_nonneg hn.le]
  calc
    _ ≤ (t ^ k / ↑k !) * (‖iteratedFDeriv ℝ (k + 1) w (x + t • y)‖ * D ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hder' (by positivity)
    _ = _ := by ring

omit [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [CompleteSpace Y] in
/-- A compactly supported smooth map on the unit ball has a pointwise
bound by the integral of the derivative of order one above the dimension. -/
theorem exists_norm_le_integral_iteratedFDeriv [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [CompleteSpace Y] [Nontrivial X] :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : X → Y},
      ContDiff ℝ (↑(⊤ : ℕ∞)) w → tsupport w ⊆ closedBall 0 1 →
      ∀ x ∈ closedBall (0 : X) 1,
        ‖w x‖ ≤ C * ∫ z, ‖iteratedFDeriv ℝ (Module.finrank ℝ X + 1) w z‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  let a := (4 / ‖y‖ : ℝ) • y
  have ha : ‖a‖ = 4 := by
    have hy' := norm_pos_iff.mpr hy
    rw [show a = (4 / ‖y‖ : ℝ) • y from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hy'.ne'
  let k := Module.finrank ℝ X
  let D := ball a 1
  let V := (volume D).toReal
  have hDₜ : volume D ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall a 1).measure_lt_top.ne (measure_mono ball_subset_closedBall)
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDₜ
  have hDₘ : MeasurableSet D := measurableSet_ball
  have hVₚ : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    hDₜ
  let C₀ := 5 ^ (k + 1) / (k ! : ℝ)
  have hC₀ : 0 < C₀ :=
    div_pos (by positivity) (by exact_mod_cast Nat.factorial_pos k)
  refine ⟨C₀ / V, div_pos hC₀ hVₚ, ?_⟩
  intro w hw hws x hx
  let h (z : X) := ‖iteratedFDeriv ℝ (k + 1) w z‖
  have hh : Continuous h := (hw.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  have hhc : HasCompactSupport h := by
    have hwc : HasCompactSupport w :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hws
    apply (hwc.iteratedFDeriv (𝕜 := ℝ) (k + 1)).mono
    intro z hz
    exact fun hn => hz (by simp [h, hn])
  let J := Ioc (0 : ℝ) 1
  let F (z : X) (t : ℝ) := t ^ k * h (x + t • z)
  have hbound (z : X) (hz : z ∈ D) :
      ‖w x‖ ≤ C₀ * ∫ t in J, F z t := by
    have hz' := mem_ball_iff_norm.mp hz
    have hx' := mem_closedBall_zero_iff.mp hx
    have hz₅ : ‖z‖ ≤ 5 := by
      have hh := norm_add_le (z - a) a
      rw [sub_add_cancel, ha] at hh
      linarith
    have hz₃ : 3 < ‖z‖ := by
      have hh := norm_sub_le a z
      rw [norm_sub_rev a z, ha] at hh
      have hb : 4 ≤ ‖a - z‖ + ‖z‖ := by
        simpa [ha] using norm_add_le (a - z) z
      rw [norm_sub_rev a z] at hb
      linarith
    have hzx : 1 < ‖x + z‖ := by
      have hh := norm_sub_le (x + z) x
      rw [add_sub_cancel_left] at hh
      linarith
    have hc : Continuous (fun t : ℝ => ‖x + t • z‖) :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm
    have hnb : ∀ᶠ t : ℝ in 𝓝 1, 1 < ‖x + t • z‖ :=
      (isOpen_lt continuous_const hc).mem_nhds (by simpa using hzx)
    have hzero : (fun t : ℝ => w (x + t • z)) =ᶠ[𝓝 1] 0 := by
      filter_upwards [hnb] with t ht
      exact image_eq_zero_of_notMem_tsupport (fun h => ht.not_ge (mem_closedBall_zero_iff.mp (hws h)))
    exact norm_le_affineLine_integral hw k hz₅ hzero
  have hF : Continuous (uncurry F) := by
    change Continuous (fun p : X × ℝ => p.2 ^ k * h (x + p.2 • p.1))
    exact (continuous_snd.pow k).mul (hh.comp (continuous_const.add
      (continuous_snd.smul continuous_fst)))
  have hFint : Integrable (uncurry F) ((volume.restrict D).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    refine (hF.continuousOn.integrableOn_compact
      ((isCompact_closedBall a 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set ?_
    exact prod_mono ball_subset_closedBall Ioc_subset_Icc_self
  have houter : V * ‖w x‖ ≤ C₀ * (∫ t in J, ∫ z in D, F z t) := by
    rw [← integral_integral_swap hFint, ← integral_const_mul]
    have hi : IntegrableOn (fun z => ∫ t in J, F z t) D := hFint.integral_prod_left
    calc
      _ = ∫ z in D, ‖w x‖ := by rw [setIntegral_const]; simp [V, measureReal_def]
      _ ≤ _ := setIntegral_mono_on (integrable_const _) (hi.const_mul _) hDₘ hbound
  have hinner (t : ℝ) (ht : t ∈ J) : (∫ z in D, F z t) ≤ ∫ z, h z := by
    let e : X ≃ₜ X :=
      (Homeomorph.smul (isUnit_iff_ne_zero.mpr ht.1.ne').unit).trans (Homeomorph.addLeft x)
    have hcomp : Continuous (fun z : X => h (x + t • z)) :=
      hh.comp (continuous_const.add (continuous_const.smul continuous_id))
    have hcompC : HasCompactSupport (fun z : X => h (x + t • z)) := hhc.comp_homeomorph e
    have hi : Integrable (fun z : X => F z t) :=
      (hcomp.integrable_of_hasCompactSupport hcompC).const_mul (t ^ k)
    calc
      _ ≤ ∫ z, F z t :=
        setIntegral_le_integral hi (.of_forall fun z => mul_nonneg (pow_nonneg ht.1.le _) (norm_nonneg _))
      _ = _ := by
        simp_rw [F, integral_const_mul]
        have heq : (∫ z : X, h (x + t • z)) = (t ^ k)⁻¹ * ∫ z, h z := by
          rw [Measure.integral_comp_smul_of_nonneg (volume : Measure X) (fun z => h (x + z)) t (hR := ht.1.le)]
          rw [integral_add_left_eq_self]
          rfl
        rw [heq, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.1.ne'), one_mul]
  have hi : IntegrableOn (fun t => ∫ z in D, F z t) J := hFint.integral_prod_right
  have hupper : (∫ t in J, ∫ z in D, F z t) ≤ ∫ z, h z := by
    calc
      _ ≤ ∫ _ in J, ∫ z, h z := setIntegral_mono_on hi (integrable_const _) measurableSet_Ioc hinner
      _ = _ := by simp [J, measureReal_def, Real.volume_Ioc]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hVₚ).mpr
    ((mul_comm V _ ▸ houter).trans (mul_le_mul_of_nonneg_left hupper hC₀.le))

end Pointwise

end FatSingularSets
