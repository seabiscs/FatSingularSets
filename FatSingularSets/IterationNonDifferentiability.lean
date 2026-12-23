module

public import FatSingularSets.StoppingRegions
public import FatSingularSets.PointwiseHolder
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

/-! The nonzero exterior second difference and its propagation to every point
of the Cantor set in the proof of Theorem 1.1. -/

open Filter Metric Set
open scoped Topology

namespace FatSingularSets

section Word

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : ℕ} {r a : ℝ} {center : Fin m → E} {B : Set E} {u : E → F}
  {A : Fin m → E → F}

theorem iterationWordMap_add_eq_add {k : ℕ} (w : Fin k → Fin m)
    {p q z : E} (h : p + q = z + z) :
    iterationWordMap r center w p + iterationWordMap r center w q =
      iterationWordMap r center w z + iterationWordMap r center w z := by
  simp only [iterationWordMap]
  calc
    _ = (iterationWordCenter r center w + iterationWordCenter r center w) +
        r ^ k • (p + q) := by rw [smul_add]; abel
    _ = _ := by rw [h, smul_add]; abel

theorem secondDifference_iterationWordMap
    (hB : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hcopy : ∀ i y, y ∈ B → u (iterationCellMap r center i y) = A i y + a • u y)
    (hA : ∀ i p q z, p + q = z + z → A i p + A i q = A i z + A i z)
    {p q z : E} (hp : p ∈ B) (hq : q ∈ B) (hz : z ∈ B) (hmid : p + q = z + z)
    {k : ℕ} (w : Fin k → Fin m) :
    u (iterationWordMap r center w p) + u (iterationWordMap r center w q) -
      u (iterationWordMap r center w z) - u (iterationWordMap r center w z) =
        a ^ k • (u p + u q - u z - u z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Fin.cons_self_tail w]
    let i := w 0
    let v := Fin.tail w
    change u (iterationWordMap r center (Fin.cons i v) p) +
      u (iterationWordMap r center (Fin.cons i v) q) -
      u (iterationWordMap r center (Fin.cons i v) z) -
      u (iterationWordMap r center (Fin.cons i v) z) = _
    let P := iterationWordMap r center v p
    let Q := iterationWordMap r center v q
    let Z := iterationWordMap r center v z
    have memB {y} (hy : y ∈ B) : iterationWordMap r center v y ∈ B :=
      iterationWordMap_image_subset hB k v ⟨y, hy, rfl⟩
    simp only [iterationWordMap_cons, hcopy _ _ (memB hp), hcopy _ _ (memB hq),
      hcopy _ _ (memB hz)]
    change (A i P + a • u P) + (A i Q + a • u Q) - (A i Z + a • u Z) -
      (A i Z + a • u Z) = _
    have hAZ : A i P + A i Q = A i Z + A i Z :=
      hA i P Q Z (iterationWordMap_add_eq_add v hmid)
    calc
      _ = a • (u P + u Q - u Z - u Z) := by
        rw [smul_sub, smul_sub, smul_add]
        calc
          _ = (A i P + A i Q - (A i Z + A i Z)) +
            (a • u P + a • u Q - a • u Z - a • u Z) := by abel
          _ = _ := by rw [hAZ, sub_self, zero_add]
      _ = _ := by rw [ih v, smul_smul, pow_succ']

/-- A nonzero second difference of the starting profile propagates to all
points of the actual nested set. -/
theorem iteration_secondDifference_obstructions
    {R Λ : ℝ} (hR : 0 < R) (hr : 0 < r) (hr₁ : r < 1) (hΛ : 1 ≤ Λ)
    (hB : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    (hcopy : ∀ i y, y ∈ ball 0 (4 * R) →
      u (iterationCellMap r center i y) = A i y + (r * Λ) • u y)
    (hA : ∀ i p q z, p + q = z + z → A i p + A i q = A i z + A i z)
    {p q z : E} (hp : p ∈ ball 0 (4 * R)) (hq : q ∈ ball 0 (4 * R))
    (hz : z ∈ ball 0 (4 * R)) (hmid : p + q = z + z)
    (hb : u p + u q - u z - u z ≠ 0) {x : E} (hx : x ∈ cantorNested R r center) :
    ¬ DifferentiableAt ℝ u x ∧
    ∀ β C : ℝ, 0 < β → r ^ β < r * Λ → 0 ≤ C →
      ¬ ∀ᶠ y in 𝓝 x, dist (u y) (u x) ≤ C * dist y x ^ β := by
  classical
  have hex (k : ℕ) : ∃ w : Fin (k + 1) → Fin m,
      x ∈ closedBall (iterationWordCenter r center w) (4 * R * r ^ (k + 1)) :=
    mem_iUnion.mp (mem_iInter.mp hx k)
  choose w hw using hex
  let P (k : ℕ) := iterationWordMap r center (w k) p
  let Q (k : ℕ) := iterationWordMap r center (w k) q
  let Z (k : ℕ) := iterationWordMap r center (w k) z
  have hd {y : E} (hy : y ∈ ball 0 (4 * R)) (k : ℕ) :
      dist (iterationWordMap r center (w k) y) x ≤ (8 * R * r) * r ^ k := by
    let c := iterationWordCenter r center (w k)
    have h := dist_triangle (iterationWordMap r center (w k) y) c x
    have hc : dist (iterationWordMap r center (w k) y) c = r ^ (k + 1) * ‖y‖ := by
      rw [iterationWordMap, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
    rw [hc, dist_comm c x] at h
    have hy' := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le (pow_nonneg hr.le (k + 1))
    have hsum : (8 * R * r) * r ^ k = (4 * R) * r ^ (k + 1) + (4 * R) * r ^ (k + 1) := by
      rw [pow_succ]
      ring
    rw [hsum]
    linarith only [h, hy', mem_closedBall.mp (hw k)]
  let b' := (r * Λ) • (u p + u q - u z - u z)
  have hb' : b' ≠ 0 := smul_ne_zero (mul_ne_zero hr.ne' (by linarith only [hΛ])) hb
  have hdiff (k : ℕ) : u (P k) + u (Q k) - u (Z k) - u (Z k) = (r * Λ) ^ k • b' := by
    dsimp only [P, Q, Z, b']
    rw [secondDifference_iterationWordMap hB hcopy hA hp hq hz hmid (w k),
      smul_smul, pow_succ]
  have hK : 0 < 8 * R * r := by positivity
  refine ⟨not_differentiableAt_of_scaled_second_difference hr hr₁ hΛ hK hb' P Q Z
    (fun k => iterationWordMap_add_eq_add (w k) hmid)
    (hd hp) (hd hq) (hd hz) hdiff, ?_⟩
  intro β C hβ hlt hC
  exact not_pointwiseHolder_of_scaled_second_difference hr hr₁
    (mul_pos hr (zero_lt_one.trans_le hΛ)) hK hb' P Q Z
    (hd hp) (hd hq) (hd hz) hdiff hβ hlt hC

theorem not_differentiableAt_iteration_of_secondDifference
    {R Λ : ℝ} (hR : 0 < R) (hr : 0 < r) (hr₁ : r < 1) (hΛ : 1 ≤ Λ)
    (hB : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    (hcopy : ∀ i y, y ∈ ball 0 (4 * R) →
      u (iterationCellMap r center i y) = A i y + (r * Λ) • u y)
    (hA : ∀ i p q z, p + q = z + z → A i p + A i q = A i z + A i z)
    {p q z : E} (hp : p ∈ ball 0 (4 * R)) (hq : q ∈ ball 0 (4 * R))
    (hz : z ∈ ball 0 (4 * R)) (hmid : p + q = z + z)
    (hb : u p + u q - u z - u z ≠ 0) {x : E} (hx : x ∈ cantorNested R r center) :
    ¬ DifferentiableAt ℝ u x := by
  exact (iteration_secondDifference_obstructions hR hr hr₁ hΛ hB hcopy hA hp hq hz hmid hb hx).1

end Word
open ModelMap (Vec3 g norm_g g_smul)
open CellMap CellCutoff
open CellQuadratic (Target scalarBlocks)

private theorem affineCorrection_add_eq_add (l : ℕ) {m : ℕ}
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
/-- The actual series in (iter) is nondifferentiable at every point of the
actual nested Cantor set. -/
theorem cellIterationLimit_pointwise_sharpness (l m : ℕ)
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
    ∀ x ∈ cantorNested R r (center m),
      ¬ DifferentiableAt ℝ (iterationLimit r (r * Λ) (center m) U₀ U₁) x ∧
      ∀ θ C : ℝ, 1 - α < θ → 0 ≤ C →
        ¬ ∀ᶠ y in 𝓝 x, dist (iterationLimit r (r * Λ) (center m) U₀ U₁ y)
          (iterationLimit r (r * Λ) (center m) U₀ U₁ x) ≤ C * dist y x ^ θ := by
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
  have hr₁ : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 1 ≤ Λ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁.le (neg_nonpos.mpr hα.le)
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
  intro x hx
  have hcopy : ∀ i y, y ∈ ball (0 : Vec3) (4 * R) →
      U (iterationCellMap r (center m) i y) =
        affineCorrection l R K γ T ε μ r i y + (r * Λ) • U y :=
    cellIterationLimit_copy l m hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂
  have h := @iteration_secondDifference_obstructions
    Vec3 (Target l m) inferInstance inferInstance inferInstance targetSpace
    m r (center m) U (affineCorrection l R K γ T ε μ r) R Λ
    hR₀ hr hr₁ hΛ hB hcopy (affineCorrection_add_eq_add l R K γ T ε μ r)
    p q z hp hq hz hmid hb x hx

  refine ⟨h.1, ?_⟩
  intro θ C hθ hC
  have heq : r * Λ = r ^ (1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
    rfl
  exact h.2 θ C (by linarith only [hs, hα', hθ])
    ((Real.rpow_lt_rpow_of_exponent_gt hr hr₁ hθ).trans_eq heq.symm) hC

set_option synthInstance.maxHeartbeats 100000 in
theorem not_differentiableAt_cellIterationLimit_on_cantor (l m : ℕ)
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
    ∀ x ∈ cantorNested R r (center m),
      ¬ DifferentiableAt ℝ (iterationLimit r (r * Λ) (center m) U₀ U₁) x := by
  dsimp only
  intro x hx
  exact (cellIterationLimit_pointwise_sharpness l m (μ := μ) hs hα hα' hm hR hK hT hε hS hφ
    hchoice₁ hchoice₂ x hx).1

end FatSingularSets
