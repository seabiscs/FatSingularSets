module

public import FatSingularSets.SmoothContactExtension
public import FatSingularSets.IterationNonDifferentiability

@[expose] public section

/-!
# The abstract extension and the quantitative oscillation estimate

The choice of measure in the smoothing argument is internal. The oscillation
estimate uses the distance from each point to the center of its own Cantor
piece, with the original radius in the manuscript.
-/

open Filter MeasureTheory Metric Set

namespace FatSingularSets

/-- Proposition 7.1 on any finite-dimensional real inner-product space.
All measure data needed for smoothing are chosen in the proof. -/
theorem exists_smooth_quadratic_extension
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuadraticForm ℝ V) {a : ℝ} (ha : 1 ≤ a)
    {K : Set V} (hK : IsClosed K) (hK₀ : K.Nonempty)
    (hchart : ∀ x ∈ K, HasSmoothContactChart K x)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ^ 2 / a ≤ P (x - y)) :
    let τ := extensionTau a ‖quadraticOperator P‖
    let σ := 1 / (10 * a)
    let ν := σ / (1 + 2 * τ * σ)
    let L := 1 / τ + ν
    0 < ν ∧ ν ≤ L ∧ ∃ G : V → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
      (∀ x v, ν * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
        fderiv ℝ (fderiv ℝ G) x v v ≤ L * ‖v‖ ^ 2) ∧
      ∀ x ∈ K, G x = P x ∧ fderiv ℝ G x = fderiv ℝ P x := by
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let b := Module.Basis.ofVectorSpace ℝ V
  exact exists_smooth_contactExtension_of_quadraticForm b.addHaar P
    (zero_lt_one.trans_le ha) hK hK₀ hchart hsec

/-- The factor 1/4 is obtained by comparing each of the three function
values in the second difference with the value at the center. -/
private theorem oscillation_of_secondDifference {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] {u : E → F} {x p q z : E} {r a : ℝ}
    (hp : p ∈ ball x r) (hq : q ∈ ball x r) (hz : z ∈ ball x r)
    (heq : ‖u p + u q - u z - u z‖ = a) :
    ∃ y ∈ ball x r, a / 4 ≤ dist (u y) (u x) := by
  by_contra! h
  have hp' := h _ hp
  have hq' := h _ hq
  have hz' := h _ hz
  rw [dist_eq_norm] at hp' hq' hz'
  have he : u p + u q - u z - u z =
      ((u p - u x) + (u q - u x)) - (u z - u x) - (u z - u x) := by abel
  rw [he] at heq
  have h₁ := norm_add_le (u p - u x) (u q - u x)
  have h₂ := norm_sub_le ((u p - u x) + (u q - u x)) (u z - u x)
  have h₃ := norm_sub_le ((u p - u x) + (u q - u x) - (u z - u x)) (u z - u x)
  linarith only [heq, h₁, h₂, h₃, hp', hq', hz']

open ModelMap (Vec3 g norm_g g_smul)
open CellMap CellCutoff
open CellQuadratic (Target scalarBlocks)

private theorem affineCorrection_midpoint (l : ℕ) {m : ℕ}
    (R K γ T ε μ r : ℝ) (i : Fin m) (p q z : Vec3) (h : p + q = z + z) :
    affineCorrection l R K γ T ε μ r i p + affineCorrection l R K γ T ε μ r i q =
      affineCorrection l R K γ T ε μ r i z + affineCorrection l R K γ T ε μ r i z := by
  apply WithLp.ofLp_injective (p := 2)
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    let a := μ * etaFrozen (transitionScale T ε) * r
    change a • (branchBasis i j • p) + a • (branchBasis i j • q) =
      a • (branchBasis i j • z) + a • (branchBasis i j • z)
    simp only [← smul_add, h]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- The quantitative estimate in the remark after (seconddiff). The second
difference is nonzero and for each k ≥ 1 a point in the open ball realizes
the stated lower bound relative to the value at the center. -/
theorem cellIterationLimit_oscillation (l m : ℕ)
    {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let e : Vec3 := PiLp.single 2 (0 : Fin 3) 1
    let p := (5 * R / 2) • e
    let q := (7 * R / 2) • e
    let z := (3 * R) • e
    let b := U p + U q - U z - U z
    b ≠ 0 ∧ ∀ x ∈ cantorNested R r (center m), ∀ k : ℕ, 1 ≤ k →
      ∃ y ∈ ball x (4 * R * r ^ k),
        r ^ ((k : ℝ) * (1 - α)) * ‖b‖ / 4 ≤ dist (U y) (U x) := by
  let targetSpace : NormedSpace ℝ (Target l m) := inferInstance
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let β := 1 - γ
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let U := iterationLimit r (r * Λ) (center m) U₀ U₁
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith only [hs, hα]
  have hβ : 0 < β := by dsimp [β, γ]; linarith only [hα']
  have hβ₁ : β < 1 := by dsimp [β, γ]; linarith only [hs, hα]
  have heCenter : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by
    simp [PiLp.norm_single]
  obtain ⟨hfirst, _⟩ := iteration_first_cells _ heCenter hm hR hchoice₁
  have hB (i : Fin m) :
      iterationCellMap r (center m) i '' ball (0 : Vec3) (4 * R) ⊆ ball 0 (4 * R) :=
    (image_mono ball_subset_closedBall).trans
      ((hfirst i).trans (ball_subset_ball (by linarith only [hR])))
  have hc : scale K m ≤ 1 / 2 := by
    have hsqrt : 1 ≤ Real.sqrt m := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁.le
    have hprod : 2 ≤ K * Real.sqrt m := by
      exact (by norm_num : (2 : ℝ) ≤ 8 * 1).trans
        (mul_le_mul hK hsqrt zero_le_one hK₀.le)
    rw [scale, ← show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact inv_anti₀ (by norm_num) hprod
  let e : Vec3 := PiLp.single 2 (0 : Fin 3) 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have ht_norm {t : ℝ} (ht : 0 ≤ t) : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, he, mul_one]
  let W : Target l m := WithLp.toLp 2 (scalarBlocks (branchMean m) (g l β e), 0)
  have hW : W ≠ 0 := by
    intro hw
    let j : Fin m := ⟨0, by omega⟩
    have hp : branchMean m j • g l β e = 0 :=
      congrArg (fun z : Target l m => (WithLp.ofLp z).1 j) hw
    rw [branchMean_apply] at hp
    have hg : ‖g l β e‖ = 1 := by rw [norm_g l hβ, he, Real.one_rpow]
    have hn : g l β e ≠ 0 := by
      intro hh
      rw [hh, norm_zero] at hg
      exact zero_ne_one hg
    exact (smul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (zero_lt_one.trans hm₁)).ne') hn) hp
  have hval {t : ℝ} (ht : 2 * R ≤ t) : U (t • e) = (K⁻¹ * t ^ β) • W := by
    have ht₀ : 0 ≤ t := by linarith only [ht, hR]
    have hs₁ : 1 ≤ ‖t • e‖ := by rw [ht_norm ht₀]; linarith only [ht, hR]
    have hout : t • e ∈ stoppingExterior R r (center m) := by
      intro hmem
      obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      exact (not_lt_of_ge hs₁) (mem_ball_zero_iff.mp
        (hfirst i (image_mono ball_subset_closedBall hi)))
    have h := (cellIterationLimit_eventuallyEq_V l m (μ := μ) hs hα hα' hm hR hK hT hε hS
      hφ hchoice₁ hchoice₂ hout).eq_of_nhds
    change U (t • e) = V l m R K γ T ε μ (t • e) at h
    rw [h, V_outer l m hR₀ hK₀ hγ hT (by rw [ht_norm ht₀]; exact ht) hs₁ hc,
      g_smul l hβ ht₀, smul_smul]
    apply WithLp.ofLp_injective (p := 2)
    apply Prod.ext
    · apply PiLp.ext
      intro j
      change branchMean m j • ((K⁻¹ * t ^ β) • g l β e) =
        (K⁻¹ * t ^ β) • (branchMean m j • g l β e)
      exact smul_comm _ _ _
    · change (0 : CellQuadratic.MarkerTarget m) = (K⁻¹ * t ^ β) • 0
      rw [smul_zero]
  let p := (5 * R / 2) • e
  let q := (7 * R / 2) • e
  let z := (3 * R) • e
  have hp : p ∈ ball 0 (4 * R) := by
    rw [mem_ball_zero_iff, ht_norm (show 0 ≤ 5 * R / 2 by positivity)]
    linarith only [hR₀]
  have hq : q ∈ ball 0 (4 * R) := by
    rw [mem_ball_zero_iff, ht_norm (show 0 ≤ 7 * R / 2 by positivity)]
    linarith only [hR₀]
  have hz : z ∈ ball 0 (4 * R) := by
    rw [mem_ball_zero_iff, ht_norm (show 0 ≤ 3 * R by positivity)]
    linarith only [hR₀]
  have hmid : p + q = z + z := by
    dsimp [p, q, z]
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  have htstrict : (5 * R / 2) ^ β + (7 * R / 2) ^ β < 2 * (3 * R) ^ β := by
    have h := (Real.strictConcaveOn_rpow hβ hβ₁).2
      (show 5 * R / 2 ∈ Ici (0 : ℝ) from mem_Ici.mpr (by positivity))
      (show 7 * R / 2 ∈ Ici (0 : ℝ) from mem_Ici.mpr (by positivity))
      (show 5 * R / 2 ≠ 7 * R / 2 by intro hh; linarith only [hh, hR₀])
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * (5 * R / 2) + (1 / 2 : ℝ) * (7 * R / 2) = 3 * R by ring] at h
    linarith only [h]
  have hb : U p + U q - U z - U z ≠ 0 := by
    dsimp only [p, q, z]
    rw [hval (show 2 * R ≤ 5 * R / 2 by linarith only [hR₀]),
      hval (show 2 * R ≤ 7 * R / 2 by linarith only [hR₀]),
      hval (show 2 * R ≤ 3 * R by linarith only [hR₀]),
      ← add_smul, ← sub_smul, ← sub_smul]
    apply smul_ne_zero _ hW
    have h := mul_lt_mul_of_pos_left htstrict (inv_pos.mpr hK₀)
    rw [mul_add] at h
    intro hh
    linarith only [h, hh]
  refine ⟨hb, ?_⟩
  intro x hx k hk
  cases k with
  | zero => omega
  | succ k =>
    have hcopy : ∀ i y, y ∈ ball (0 : Vec3) (4 * R) →
        U (iterationCellMap r (center m) i y) =
          affineCorrection l R K γ T ε μ r i y + (r * Λ) • U y :=
      cellIterationLimit_copy l m hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂
    obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
    let S := iterationWordMap r (center m) w
    let a := iterationWordCenter r (center m) w
    have hpieces := iteration_cantor_pieces _ heCenter hm hR hchoice₁ w
    have hnear : dist x a ≤ 2 * r ^ (k + 1) / 3 := by
      exact mem_closedBall.mp (hpieces.2 (hpieces.1.symm ▸ ⟨hx, hw⟩))
    have hsmall {y : Vec3} (hy : ‖y‖ ≤ 7 * R / 2) :
        S y ∈ ball x (4 * R * r ^ (k + 1)) := by
      have hdist : dist (S y) a = r ^ (k + 1) * ‖y‖ := by
        rw [dist_eq_norm, show S y = a + r ^ (k + 1) • y from rfl, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
      refine mem_ball.mpr ((dist_triangle (S y) a x).trans_lt ?_)
      rw [hdist, dist_comm a x]
      have hlt : ‖y‖ + 2 / 3 < 4 * R := by linarith only [hy, hR]
      linarith only [hnear, mul_lt_mul_of_pos_right hlt (pow_pos hr (k + 1))]
    have hp' : S p ∈ ball x (4 * R * r ^ (k + 1)) := hsmall (by
      rw [ht_norm (show 0 ≤ 5 * R / 2 by positivity)]
      linarith only [hR])
    have hq' : S q ∈ ball x (4 * R * r ^ (k + 1)) := hsmall
      (ht_norm (show 0 ≤ 7 * R / 2 by positivity)).le
    have hz' : S z ∈ ball x (4 * R * r ^ (k + 1)) := hsmall (by
      rw [ht_norm (show 0 ≤ 3 * R by positivity)]
      linarith only [hR])
    apply oscillation_of_secondDifference (u := U) hp' hq' hz'
    have hdiff := @secondDifference_iterationWordMap
      Vec3 (Target l m) inferInstance inferInstance inferInstance targetSpace
      m r (r * Λ) (center m) (ball (0 : Vec3) (4 * R)) U (affineCorrection l R K γ T ε μ r)
      hB hcopy (affineCorrection_midpoint l R K γ T ε μ r) p q z hp hq hz hmid (k + 1) w
    have hscale : r * Λ = r ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
      rfl
    change ‖U (S p) + U (S q) - U (S z) - U (S z)‖ =
      r ^ ((↑(k + 1) : ℝ) * (1 - α)) * ‖U p + U q - U z - U z‖
    rw [hdiff, norm_smul, Real.norm_eq_abs, hscale,
      abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hr.le _) _),
      mul_comm ((↑(k + 1) : ℝ)) (1 - α), Real.rpow_mul_natCast hr.le]

end FatSingularSets
