module

public import FatSingularSets.LiftedGradient

@[expose] public section

/-!
# Hölder continuity of the iteration

The correction series is Hölder continuous by splitting it at the first scale
smaller than the distance between the two evaluation points.
-/

open Filter Metric Set
open scoped BigOperators Topology

namespace FatSingularSets

private theorem rpow_pow_comm {r : ℝ} (hr : 0 ≤ r) (u : ℝ) (k : ℕ) :
    (r ^ u) ^ k = (r ^ k) ^ u := by
  rw [← Real.rpow_natCast (r ^ u) k, ← Real.rpow_mul hr, mul_comm,
    Real.rpow_natCast_mul hr]

/-- The Hölder estimate for a series with geometric amplitude decay and
geometric growth of the Lipschitz bounds. -/
theorem holder_geometric_correction_series {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [CompleteSpace Y]
    {r α C₀ C₁ : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hα : 0 < α) (hα₁ : α < 1)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (v : ℕ → X → Y)
    (hamp : ∀ k x, ‖v k x‖ ≤ (r ^ (1 - α)) ^ k * C₀)
    (hLip : ∀ k x y, ‖v k x - v k y‖ ≤ (r ^ (-α)) ^ k * C₁ * dist x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖(∑' k, v k x) - (∑' k, v k y)‖ ≤ C * dist x y ^ (1 - α) := by
  let β := 1 - α
  let a := r ^ β
  let Λ := r ^ (-α)
  have hβ : 0 < β := sub_pos.mpr hα₁
  have ha : 0 < a := Real.rpow_pos_of_pos hr _
  have ha₁ : a < 1 := Real.rpow_lt_one hr.le hr₁ hβ
  have hΛ : 1 < Λ := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr₁ (neg_neg_of_pos hα)
  let C := C₁ / (Λ - 1) + (2 * C₀) / ((1 - a) * a)
  have hC : 0 ≤ C := add_nonneg (div_nonneg hC₁ (sub_nonneg.mpr hΛ.le))
    (div_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr ha₁.le) ha.le))
  refine ⟨C, hC, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    rw [sub_self, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hxy
  let f (k : ℕ) := v k x - v k y
  have hfx : Summable (fun k => v k x) :=
    ((summable_geometric_of_lt_one ha.le ha₁).mul_right C₀).of_norm_bounded (fun k => hamp k x)
  have hfy : Summable (fun k => v k y) :=
    ((summable_geometric_of_lt_one ha.le ha₁).mul_right C₀).of_norm_bounded (fun k => hamp k y)
  have hnorm (k : ℕ) : ‖f k‖ ≤ a ^ k * (2 * C₀) := by
    have hb := (norm_sub_le (v k x) (v k y)).trans (add_le_add (hamp k x) (hamp k y))
    nlinarith only [hb]
  rw [← hfx.tsum_sub hfy]
  change ‖∑' k, f k‖ ≤ C * d ^ β
  have htail (n : ℕ) : ‖∑' k : ℕ, f (k + n)‖ ≤ a ^ n * (2 * C₀ / (1 - a)) := by
    let b := a ^ n * (2 * C₀)
    have hb : ∀ k : ℕ, ‖f (k + n)‖ ≤ a ^ k * b := by
      intro k
      simpa only [b, pow_add, mul_assoc] using hnorm (k + n)
    have hg := (summable_geometric_of_lt_one ha.le ha₁).mul_right b
    have hsum := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    calc
      _ ≤ ∑' k : ℕ, ‖f (k + n)‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' k : ℕ, a ^ k * b := hsum.tsum_le_tsum hb hg
      _ = _ := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one ha.le ha₁]
        dsimp only [b]
        ring
  by_cases hd₁ : d ≤ 1
  · obtain ⟨n, hn₀, hn₁⟩ := exists_nat_pow_near_of_lt_one hd hd₁ hr hr₁
    have hrn : 0 < r ^ n := pow_pos hr _
    have hαpow : Λ ^ n * (r ^ n) ^ α = 1 := by
      rw [show Λ ^ n = (r ^ n) ^ (-α) from rpow_pow_comm hr.le (-α) n,
        Real.rpow_neg hrn.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hrn _).ne']
    have hL : Λ ^ n * d ≤ d ^ β := by
      have hb : Λ ^ n * d ^ α ≤ 1 := by
        rw [← hαpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hn₁ hα.le)
          (pow_nonneg (zero_le_one.trans hΛ.le) _)
      calc
        _ = (Λ ^ n * d ^ α) * d ^ β := by
          rw [mul_assoc, ← Real.rpow_add hd, show α + β = 1 by dsimp only [β]; ring, Real.rpow_one]
        _ ≤ _ := by
          simpa only [one_mul] using (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hd.le β))
    have hA : a ^ n ≤ d ^ β / a := by
      apply (le_div_iff₀ ha).2
      rw [← pow_succ, show a ^ (n + 1) = (r ^ (n + 1)) ^ β from rpow_pow_comm hr.le β _]
      exact Real.rpow_le_rpow (pow_nonneg hr.le _) hn₀.le hβ.le
    have hhead : ‖∑ k ∈ Finset.range n, f k‖ ≤ (C₁ / (Λ - 1)) * d ^ β := by
      calc
        _ ≤ ∑ k ∈ Finset.range n, ‖f k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n, Λ ^ k * C₁ * d := Finset.sum_le_sum (fun k _ => hLip k x y)
        _ = ((Λ ^ n - 1) / (Λ - 1)) * C₁ * d := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, geom_sum_eq hΛ.ne']
        _ ≤ (Λ ^ n / (Λ - 1)) * C₁ * d := by gcongr; exact sub_le_self _ zero_le_one
        _ = (C₁ / (Λ - 1)) * (Λ ^ n * d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (div_nonneg hC₁ (sub_nonneg.mpr hΛ.le))
    have htail' : ‖∑' k : ℕ, f (k + n)‖ ≤ ((2 * C₀) / ((1 - a) * a)) * d ^ β := by
      refine (htail n).trans ?_
      calc
        _ ≤ (d ^ β / a) * (2 * C₀ / (1 - a)) :=
          mul_le_mul_of_nonneg_right hA (div_nonneg (by positivity) (sub_nonneg.mpr ha₁.le))
        _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring
    rw [← (hfx.sub hfy).sum_add_tsum_nat_add n]
    calc
      _ ≤ ‖∑ k ∈ Finset.range n, f k‖ + ‖∑' k : ℕ, f (k + n)‖ := norm_add_le ..
      _ ≤ C * d ^ β := by simpa only [C, add_mul] using add_le_add hhead htail'
  · have hb : 1 ≤ d ^ β := Real.one_le_rpow (le_of_not_ge hd₁) hβ.le
    have hcoef : 2 * C₀ / (1 - a) ≤ C := by
      calc
        _ ≤ (2 * C₀) / ((1 - a) * a) := by
          apply div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr ha₁) ha)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁.le (sub_nonneg.mpr ha₁.le)
        _ ≤ C := le_add_of_nonneg_left (div_nonneg hC₁ (sub_nonneg.mpr hΛ.le))
    calc
      _ ≤ 2 * C₀ / (1 - a) := by simpa only [Nat.add_zero, pow_zero, one_mul] using htail 0
      _ ≤ C := hcoef
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hC


private theorem exists_uniform_bound_of_support {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] {B : Set X} {v : X → Y}
    (hB : IsCompact B) (hv : Continuous v) (hs : Function.support v ⊆ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖v x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ B
  · exact (hC x hx).trans (le_max_left _ _)
  · have hzero : v x = 0 := by
      by_contra hn
      exact hx (hs hn)
    rw [hzero, norm_zero]
    exact le_max_right _ _

/-- The Hölder estimate for the actual correction series, using the exact
rescaling of its zeroth and first derivatives. -/
theorem holder_iteration_corrections {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r α : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hα : 0 < α) (hα₁ : α < 1)
    {m : ℕ} {center : Fin m → X} {B : Set X} {v₀ : X → Y}
    (hv : ContDiff ℝ 1 v₀) (hB : IsCompact B) (hsupp : tsupport v₀ ⊆ B)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint
      (iterationCellMap r center i '' B) (iterationCellMap r center j '' B)) :
    let v := iterationCorrection r (r * r ^ (-α)) center v₀
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖(∑' k, v k x) - (∑' k, v k y)‖ ≤ C * dist x y ^ (1 - α) := by
  dsimp only
  let Λ := r ^ (-α)
  let a := r * Λ
  let v := iterationCorrection r a center v₀
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hr _
  have ha : 0 < a := mul_pos hr hΛ
  have haeq : a = r ^ (1 - α) := by
    change r * r ^ (-α) = _
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  obtain ⟨C₀, hC₀, hbound₀⟩ := exists_uniform_bound_of_support hB hv.continuous
    (subset_closure.trans hsupp)
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_uniform_bound_of_support hB (hv.continuous_fderiv (by simp))
    ((support_fderiv_subset ℝ).trans hsupp)
  apply holder_geometric_correction_series hr hr₁ hα hα₁ hC₀ hC₁ v
  · intro j x
    have hb (z : X) : ‖iteratedFDeriv ℝ 0 v₀ z‖ ≤ C₀ := by
      simpa only [norm_iteratedFDeriv_zero] using hbound₀ z
    have h := norm_iteratedFDeriv_iterationCorrection_le (a := a) hr.ne' hinside hsep hsupp
      (j := 0) (hv.of_le (by simp)) hC₀ hb j x
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ha.le _)] at h
    rw [← haeq]
    exact h
  · intro j x y
    have hd (z : X) : ‖fderiv ℝ (v j) z‖ ≤ Λ ^ j * C₁ := by
      have hb (z : X) : ‖iteratedFDeriv ℝ 1 v₀ z‖ ≤ C₁ := by
        simpa only [norm_iteratedFDeriv_one] using hbound₁ z
      have h := norm_iteratedFDeriv_iterationCorrection_le (a := a) hr.ne' hinside hsep hsupp
        (j := 1) hv hC₁ hb j z
      have hscale : a ^ j * (r ^ j)⁻¹ = Λ ^ j := by
        change (r * Λ) ^ j * (r ^ j)⁻¹ = _
        rw [mul_pow, mul_comm (r ^ j) (Λ ^ j), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
      rw [norm_iteratedFDeriv_one, pow_one, hscale, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hΛ.le _)] at h
      exact h
    have hvs : ContDiff ℝ 1 (v j) := iterationCorrection_contDiff hv j
    have h := (convex_univ : Convex ℝ (Set.univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hvs.differentiable (by simp) z) (fun z _ => hd z) (mem_univ y) (mem_univ x)
    simpa only [dist_eq_norm] using h


open ModelMap (Vec3)
open CellQuadratic (Target GradientBlocks)

/-- The extra polynomial coordinates preserve the Hölder bound on the
closed ball of radius two. -/
theorem holder_liftedMap_closedBall {l m : ℕ} {U : Vec3 → Target l m} {α C : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hU : ∀ x ∈ closedBall (0 : Vec3) 2, ∀ y ∈ closedBall (0 : Vec3) 2,
      ‖U x - U y‖ ≤ C * dist x y ^ (1 - α)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x ∈ closedBall (0 : Vec3) 2, ∀ y ∈ closedBall (0 : Vec3) 2,
      ‖liftedMap U x - liftedMap U y‖ ≤ C' * dist x y ^ (1 - α) := by
  have hP : ContDiff ℝ 1 readoutPolynomial := contDiff_readoutPolynomial
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Vec3) (2 : ℝ)).exists_bound_of_continuousOn
    (hP.continuous_fderiv (by simp)).continuousOn
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self (by norm_num)))
  refine ⟨C + L * (4 : ℝ) ^ α, by positivity, ?_⟩
  intro x hx y hy
  by_cases heq : x = y
  · subst y
    rw [sub_self, norm_zero]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr heq
  have hdist : dist x y ≤ 4 := (dist_le_norm_add_norm x y).trans (by
    linarith only [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy])
  have hp := (convex_closedBall (0 : Vec3) (2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hP.differentiable (by simp) z) hL hy hx
  rw [← dist_eq_norm] at hp
  have hpower : dist x y ≤ (4 : ℝ) ^ α * dist x y ^ (1 - α) := by
    calc
      _ = dist x y ^ α * dist x y ^ (1 - α) := by
        rw [← Real.rpow_add hd, show α + (1 - α) = 1 by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hdist hα) (by positivity)
  have hnorm : ‖liftedMap U x - liftedMap U y‖ ≤ ‖U x - U y‖ +
      ‖readoutPolynomial x - readoutPolynomial y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖U x - U y‖ ^ 2 + ‖readoutPolynomial x - readoutPolynomial y‖ ^ 2 ≤ _
    nlinarith only [mul_nonneg (norm_nonneg (U x - U y))
      (norm_nonneg (readoutPolynomial x - readoutPolynomial y))]
  calc
    _ ≤ _ := hnorm
    _ ≤ C * dist x y ^ (1 - α) + L * ((4 : ℝ) ^ α * dist x y ^ (1 - α)) :=
      add_le_add (hU x hx y hy) (hp.trans (mul_le_mul_of_nonneg_left hpower hL₀))
    _ = _ := by ring

/-- The lift has exactly the same differentiability points as the cell map. -/
theorem differentiableAt_liftedMap_iff {l m : ℕ} {U : Vec3 → Target l m} {x : Vec3} :
    DifferentiableAt ℝ (liftedMap U) x ↔ DifferentiableAt ℝ U x := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let _ : NormedSpace ℝ (LiftedTarget l m) := inferInstance
  constructor
  · intro h
    exact (WithLp.fstL 2 ℝ (Target l m) Vec3).differentiableAt.comp x h
  · intro h
    let W : (Target l m × Vec3) →L[ℝ] LiftedTarget l m :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Target l m) Vec3).symm.toContinuousLinearMap
    exact W.differentiableAt.comp x (h.prodMk (hasFDerivAt_readoutPolynomial x).differentiableAt)

/-- In particular, adjoining the readout does not remove nondifferentiability. -/
theorem not_differentiableAt_liftedMap {l m : ℕ} {U : Vec3 → Target l m} {x : Vec3}
    (h : ¬ DifferentiableAt ℝ U x) : ¬ DifferentiableAt ℝ (liftedMap U) x :=
  fun h' => h (differentiableAt_liftedMap_iff.mp h')

/-- The unmarked block gives a lower bound for the norm of the actual lifted
matrix at every differentiability point. -/
theorem norm_gradientBlocks_le_liftedGradientBlocks {l m : ℕ} {U : Vec3 → Target l m} {x : Vec3}
    (hx : DifferentiableAt ℝ U x) :
    ‖gradientBlocksOfDerivative l m (fderiv ℝ U x)‖ ≤
      ‖liftedGradientBlocks (fderiv ℝ (liftedMap U) x)‖ := by
  rw [liftedGradientBlocks_fderiv hx]
  exact WithLp.norm_fst_le (GradientBlocks l m) (liftedGradient (fun z => gradientBlocksOfDerivative l m
    (fderiv ℝ U z)) x)

/-- Blow-up of the unmarked gradient transfers to the lifted gradient. -/
theorem tendsto_norm_liftedGradientBlocks_of_unmarked {l m : ℕ} {U : Vec3 → Target l m}
    {C : Set Vec3} {x : Vec3} (hU : ∀ y ∈ Cᶜ, DifferentiableAt ℝ U y)
    (hblow : Tendsto (fun z => ‖gradientBlocksOfDerivative l m (fderiv ℝ U z)‖) (𝓝[Cᶜ] x) atTop) :
    Tendsto (fun z => ‖liftedGradientBlocks (fderiv ℝ (liftedMap U) z)‖) (𝓝[Cᶜ] x) atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Filter.tendsto_atTop.1 hblow b, self_mem_nhdsWithin] with z hz hzC
  exact hz.trans (norm_gradientBlocks_le_liftedGradientBlocks (hU z hzC))

namespace CellMap

open ModelMap (Vec3)
open CellCutoff (center transitionScale)

/-- The limit in Proposition 6.3 is Hölder continuous with exponent `1−α`
on the closed ball of radius two. -/
theorem cellIterationLimit_holder_closedBall (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : Vec3) 2, ∀ y ∈ closedBall (0 : Vec3) 2,
      ‖U x - U y‖ ≤ C * dist x y ^ (1 - α) := by
  let _ : NormedSpace ℝ (CellQuadratic.Target l m) := inferInstance
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let B := closedBall (0 : Vec3) (2 * R)
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hα₁ : α < 1 := by linarith only [hs, hα']
  have hR₀ : 0 < R := by linarith only [hR]
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hfirst, hsep⟩ := iteration_first_cells _ he hm hR hchoice₁
  have hsub : B ⊆ closedBall (0 : Vec3) (4 * R) := closedBall_subset_closedBall (by linarith only [hR])
  have hinside (i : Fin m) : iterationCellMap r (center m) i '' B ⊆ B :=
    (image_mono hsub).trans ((hfirst i).trans ((ball_subset_ball (by linarith only [hR] :
      (1 : ℝ) ≤ 2 * R)).trans ball_subset_closedBall))
  have hsep' : Pairwise fun i j => Disjoint
      (iterationCellMap r (center m) i '' B) (iterationCellMap r (center m) j '' B) :=
    fun _ _ hij => (hsep hij).mono (image_mono hsub) (image_mono hsub)
  obtain ⟨h₁, _, hsupp⟩ := firstReplacement_at_iteration_scales l m hs hα hα' hm hR hK hT hε
    hτ hφ hchoice₁ hchoice₂
  have hv : ContDiff ℝ 1 (U₁ - U₀) :=
    (h₁.sub (contDiff_initialProfile l m hR₀ K γ)).of_le (by simp)
  obtain ⟨C, hC, hholder⟩ := holder_iteration_corrections hr hr₁ hα hα₁ hv
    (isCompact_closedBall (0 : Vec3) (2 * R)) hsupp hinside hsep'
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  have hzero {z : Vec3} (hz : z ∈ closedBall (0 : Vec3) 2) : U₀ z = 0 :=
    initialProfile_eq_zero hR₀ ((mem_closedBall_zero_iff.mp hz).trans (by linarith only [hR]))
  let v := iterationCorrection r (r * Λ) (center m) (U₁ - U₀)
  change ‖(U₀ x + ∑' k, v k x) - (U₀ y + ∑' k, v k y)‖ ≤ _
  rw [hzero hx, hzero hy, zero_add, zero_add]
  exact hholder x y


/-- The actual map `Û` has the Hölder bound required in the three-dimensional
construction on the closed ball of radius two. -/
theorem liftedCellIterationLimit_holder_closedBall (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hτ : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := liftedMap (iterationLimit r (r * Λ) (center m) U₀ U₁)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : Vec3) 2, ∀ y ∈ closedBall (0 : Vec3) 2,
      ‖U x - U y‖ ≤ C * dist x y ^ (1 - α) := by
  dsimp only
  obtain ⟨C, hC, hholder⟩ := cellIterationLimit_holder_closedBall l m (μ := μ) hs hα hα' hm
    hR hK hT hε hτ hφ hchoice₁ hchoice₂
  exact holder_liftedMap_closedBall hα.le hC hholder

end CellMap
end FatSingularSets
