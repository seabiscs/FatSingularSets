module

public import FatSingularSets.CellCutoff
public import FatSingularSets.CellQuadratic

@[expose] public section

/-!
# The rotation error in the cone component

The tensor expression (defR) and its uniform estimates (error) in Lemma 4.5.
-/

open Set Filter
open scoped BigOperators InnerProductSpace Topology

namespace FatSingularSets.RotationError

open CellCutoff (directionClock transitionScale branchBasis branchMean)
open CellQuadratic (ConeBlocks scalarBlocks)
open ModelMap (Vec3 tensorPower)

/-- The angular tensor `u^⊗ℓ ⊗ u`, with the last factor written as gradient columns. -/
noncomputable def angular (l : ℕ) (u : Vec3) : ConePairing.GradientSpace l :=
  scalarBlocks u (tensorPower l u)

/-- The correction due to the varying branch direction, as in (defR). -/
noncomputable def rotationError (l : ℕ) {m : ℕ} (i : Fin m) (γ T ε : ℝ) (p : Vec3) : ConeBlocks l m :=
  if p = 0 then 0 else
    scalarBlocks ((-γ * ‖p‖ ^ 2) • deriv (directionClock i T ε) ‖p‖)
      (angular l (‖p‖⁻¹ • p))

@[simp] theorem rotationError_zero (l : ℕ) {m : ℕ} (i : Fin m) (γ T ε : ℝ) :
    rotationError l i γ T ε 0 = 0 := by rw [rotationError, ite_eq_left rfl]

private theorem scalarBlocks_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) (p : E) :
    scalarBlocks (a - b) p = scalarBlocks a p - scalarBlocks b p := by
  apply PiLp.ext
  intro i
  exact sub_smul (a i) (b i) p

private theorem scalarBlocks_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (p q : E) :
    scalarBlocks a (p - q) = scalarBlocks a p - scalarBlocks a q := by
  apply PiLp.ext
  intro i
  exact smul_sub (a i) p q

private theorem norm_scalarBlocks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (a : EuclideanSpace ℝ (Fin m)) (p : E) : ‖scalarBlocks a p‖ = ‖a‖ * ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖a i • p‖ ^ 2 = a i ^ 2 * ‖p‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem inner_scalarBlocks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) (p q : E) :
    ⟪scalarBlocks a p, scalarBlocks b q⟫_ℝ = ⟪a, b⟫_ℝ * ⟪p, q⟫_ℝ := by
  rw [PiLp.inner_apply (scalarBlocks a p) (scalarBlocks b q), PiLp.inner_apply a b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪a k • p, b k • q⟫_ℝ = ⟪a k, b k⟫_ℝ * ⟪p, q⟫_ℝ
  simp only [real_inner_smul_left, real_inner_smul_right, RCLike.inner_apply', conj_trivial]
  ring

private theorem norm_angular_unit (l : ℕ) {u : Vec3} (hu : ‖u‖ = 1) : ‖angular l u‖ = 1 := by
  rw [angular, norm_scalarBlocks u (tensorPower l u), ModelMap.norm_tensorPower, hu, one_pow, one_mul]

private theorem one_sub_pow_le (k : ℕ) {t : ℝ} (ht : |t| ≤ 1) : 1 - t ^ k ≤ k * (1 - t) := by
  have ht₁ := (le_abs_self t).trans ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : t ^ k ≤ 1 := (le_abs_self _).trans (by
      rw [abs_pow]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht k)
    have h := mul_le_mul_of_nonneg_right ht₁ (sub_nonneg.mpr hp)
    rw [pow_succ]
    push_cast
    nlinarith only [ih, h]

private theorem norm_angular_sub_unit (l : ℕ) {u v : Vec3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖angular l u - angular l v‖ ≤ Real.sqrt (l + 1) * ‖u - v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, norm_angular_unit l hu, norm_angular_unit l hv, angular, angular,
    inner_scalarBlocks u v (tensorPower l u) (tensorPower l v)]
  change 1 ^ 2 - 2 * (⟪u, v⟫_ℝ * ⟪(Tensor3.power u : Tensor3 (Fin l)), Tensor3.power v⟫_ℝ) + 1 ^ 2 ≤ _
  rw [Tensor3.inner_power, Fintype.card_fin, ← pow_succ', mul_pow, Real.sq_sqrt (by positivity),
    norm_sub_sq_real, hu, hv]
  have ht : |⟪u, v⟫_ℝ| ≤ 1 := by simpa only [hu, hv, one_mul] using abs_real_inner_le_norm u v
  have h := one_sub_pow_le (l + 1) ht
  push_cast at h
  nlinarith only [h]

private theorem norm_normalized {p : Vec3} (hp : p ≠ 0) : ‖‖p‖⁻¹ • p‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

private theorem norm_normalized_sub {p q : Vec3} (hq : q ≠ 0) (hpq : ‖q‖ ≤ ‖p‖) :
    ‖‖p‖⁻¹ • p - ‖q‖⁻¹ • q‖ ≤ 2 * ‖p - q‖ / ‖p‖ := by
  let r := ‖p‖
  let s := ‖q‖
  have hs : 0 < s := norm_pos_iff.mpr hq
  have hr : 0 < r := hs.trans_le hpq
  have hdecomp : r⁻¹ • p - s⁻¹ • q = r⁻¹ • (p - q) + (r⁻¹ - s⁻¹) • q := by
    rw [smul_sub, sub_smul]
    abel
  change ‖r⁻¹ • p - s⁻¹ • q‖ ≤ _
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hs hpq)), neg_sub]
  change r⁻¹ * ‖p - q‖ + (s⁻¹ - r⁻¹) * s ≤ 2 * ‖p - q‖ / r
  rw [sub_mul, inv_mul_cancel₀ hs.ne']
  have hdist : r - s ≤ ‖p - q‖ := norm_sub_norm_le p q
  rw [div_eq_mul_inv]
  calc
    _ = r⁻¹ * ‖p - q‖ + r⁻¹ * (r - s) := by rw [mul_sub, inv_mul_cancel₀ hr.ne']
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hr.le)
      linarith only [h]

private noncomputable def radialFactor {m : ℕ} (i : Fin m) (T ε r : ℝ) :=
  r ^ 2 • deriv (directionClock i T ε) r

private theorem rotationError_eq {m l : ℕ} (i : Fin m) (γ T ε : ℝ) (p : Vec3) :
    rotationError l i γ T ε p =
      (-γ) • scalarBlocks (radialFactor i T ε ‖p‖) (angular l (‖p‖⁻¹ • p)) := by
  apply PiLp.ext
  intro j
  by_cases hp : p = 0
  · simp [rotationError, hp, scalarBlocks, radialFactor]
  · simp only [rotationError, hp, ite_false, scalarBlocks, radialFactor, PiLp.toLp_apply,
      PiLp.smul_apply, smul_eq_mul, smul_smul]
    ring_nf

private theorem contDiff_directionClock {m : ℕ} (i : Fin m) {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (directionClock i T ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : 0 < t
  · exact (CellCutoff.contDiffOn_directionClock i hT hε).contDiffAt (Ioi_mem_nhds ht)
  · have hnear : directionClock i T ε =ᶠ[𝓝 t] fun _ => branchBasis i := by
      filter_upwards [Iio_mem_nhds ((le_of_not_gt ht).trans_lt hT)] with z hz
      exact CellCutoff.directionClock_eq_basis i (mem_Iio.mp hz).le
    exact contDiffAt_const.congr_of_eventuallyEq hnear

private theorem deriv_directionClock_eq_zero_of_le {m : ℕ} (i : Fin m) {T ε t : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (ht : t ≤ T) : deriv (directionClock i T ε) t = 0 := by
  have he : EqOn (directionClock i T ε) (fun _ => branchBasis i) (Iic T) :=
    fun _ hz => CellCutoff.directionClock_eq_basis i hz
  rw [← ((contDiff_directionClock i hT hε).differentiable (by simp) t).derivWithin (uniqueDiffOn_Iic T t ht),
    derivWithin_congr he (he ht)]
  change derivWithin (Function.const ℝ (branchBasis i)) _ _ = 0
  rw [derivWithin_const]
  rfl

private theorem deriv_directionClock_eq_zero_of_ge {m : ℕ} (i : Fin m) {T ε t : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (ht : transitionScale T ε ≤ t) :
    deriv (directionClock i T ε) t = 0 := by
  have he : EqOn (directionClock i T ε) (fun _ => branchMean m) (Ici (transitionScale T ε)) :=
    fun _ hz => CellCutoff.directionClock_eq_mean i hT hε hz
  rw [← ((contDiff_directionClock i hT hε.le).differentiable (by simp) t).derivWithin
      (uniqueDiffOn_Ici _ t ht), derivWithin_congr he (he ht)]
  change derivWithin (Function.const ℝ (branchMean m)) _ _ = 0
  rw [derivWithin_const]
  rfl

/-- The rotation error vanishes outside the open transition annulus. -/
theorem rotationError_eq_zero_of_outside {m l : ℕ} (i : Fin m) {γ T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) {p : Vec3} (hp : ‖p‖ ≤ T ∨ transitionScale T ε ≤ ‖p‖) :
    rotationError l i γ T ε p = 0 := by
  have h : deriv (directionClock i T ε) ‖p‖ = 0 := hp.elim
    (deriv_directionClock_eq_zero_of_le i hT hε.le) (deriv_directionClock_eq_zero_of_ge i hT hε)
  rw [rotationError_eq, radialFactor, h, smul_zero]
  apply PiLp.ext
  intro j
  simp [scalarBlocks]

private theorem norm_radialFactor_le {m : ℕ} (i : Fin m) {T ε B r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ t > 0, t * ‖deriv (directionClock i T ε) t‖ +
      t ^ 2 * ‖deriv (deriv (directionClock i T ε)) t‖ ≤ B * ε) :
    ‖radialFactor i T ε r‖ ≤ B * ε * r := by
  rcases hr.eq_or_lt with h | h
  · simp [← h, radialFactor]
  · have hb := (le_add_of_nonneg_right (by positivity)).trans (hB r h)
    rw [radialFactor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb hr).trans_eq (mul_comm _ _)

private theorem norm_radialFactor_sub_le {m : ℕ} (i : Fin m) {T ε B r s : ℝ} (hr : s ≤ r)
    (hs : 0 ≤ s) (hT : 0 < T) (hε : 0 ≤ ε) (hB₀ : 0 ≤ B)
    (hB : ∀ t > 0, t * ‖deriv (directionClock i T ε) t‖ +
      t ^ 2 * ‖deriv (deriv (directionClock i T ε)) t‖ ≤ B * ε) :
    ‖radialFactor i T ε r - radialFactor i T ε s‖ ≤ 2 * (B * ε) * (r - s) := by
  let w := directionClock i T ε
  have hw : Differentiable ℝ (deriv w) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_directionClock i hT hε)).2).differentiable (by simp)
  have hd (t : ℝ) : HasDerivAt (radialFactor i T ε)
      (t ^ 2 • deriv (deriv w) t + (2 * t) • deriv w t) t := by
    have h := ((hasDerivAt_id t).pow 2).smul (hw t).hasDerivAt
    have h' := h.congr_of_eventuallyEq (show radialFactor i T ε =ᶠ[𝓝 t] _ from .of_forall fun _ => rfl)
    simpa only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using h'
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => ?_) r ⟨hr, le_rfl⟩
  rcases (hs.trans ht.1).eq_or_lt with h | h
  · simpa only [← h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_smul, add_zero, norm_zero]
      using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hB₀ hε)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ 2 * t)]
    have hn : 0 ≤ t ^ 2 * ‖deriv (deriv w) t‖ := by positivity
    nlinarith only [hB t h, hn]

private theorem norm_rotationError_le {l m : ℕ} (i : Fin m) (γ : ℝ) {T ε B : ℝ}
    (hB : ∀ t > 0, t * ‖deriv (directionClock i T ε) t‖ +
      t ^ 2 * ‖deriv (deriv (directionClock i T ε)) t‖ ≤ B * ε) (p : Vec3) :
    ‖rotationError l i γ T ε p‖ ≤ |γ| * B * ε * ‖p‖ := by
  by_cases hp : p = 0
  · simp [rotationError, hp]
  · rw [rotationError_eq, norm_smul, Real.norm_eq_abs, abs_neg,
      norm_scalarBlocks (radialFactor i T ε ‖p‖) (angular l (‖p‖⁻¹ • p)),
      norm_angular_unit l (norm_normalized hp), mul_one]
    calc
      _ ≤ |γ| * (B * ε * ‖p‖) := mul_le_mul_of_nonneg_left
        (norm_radialFactor_le i (norm_nonneg p) hB) (abs_nonneg _)
      _ = _ := by ring

private theorem norm_rotationError_sub_le {l m : ℕ} (i : Fin m) (γ : ℝ) {T ε B : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hB₀ : 0 ≤ B)
    (hB : ∀ t > 0, t * ‖deriv (directionClock i T ε) t‖ +
      t ^ 2 * ‖deriv (deriv (directionClock i T ε)) t‖ ≤ B * ε)
    {p q : Vec3} (hpq : ‖q‖ ≤ ‖p‖) :
    ‖rotationError l i γ T ε p - rotationError l i γ T ε q‖ ≤
      |γ| * (2 + 2 * Real.sqrt (l + 1)) * B * ε * ‖p - q‖ := by
  by_cases hq : q = 0
  · simp only [hq, rotationError_zero, sub_zero]
    have h := norm_rotationError_le (l := l) i γ hB p
    have hh : |γ| * B * ε * ‖p‖ ≤ |γ| * (2 + 2 * Real.sqrt (l + 1)) * B * ε * ‖p‖ := by
      have hA : 1 ≤ 2 + 2 * Real.sqrt (l + 1) := by
        have hn := Real.sqrt_nonneg ((l : ℝ) + 1)
        linarith only [hn]
      have hn : 0 ≤ |γ| * B * ε * ‖p‖ := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hA hn]
    exact h.trans hh
  · let r := ‖p‖
    let s := ‖q‖
    have hs : 0 < s := norm_pos_iff.mpr hq
    have hr : 0 < r := hs.trans_le hpq
    have hp : p ≠ 0 := norm_pos_iff.mp hr
    let a := radialFactor i T ε r
    let b := radialFactor i T ε s
    let u := angular l (r⁻¹ • p)
    let v := angular l (s⁻¹ • q)
    have hu : ‖u‖ = 1 := norm_angular_unit l (norm_normalized hp)
    have huv : ‖u - v‖ ≤ Real.sqrt (l + 1) * (2 * ‖p - q‖ / r) :=
      (norm_angular_sub_unit l (norm_normalized hp) (norm_normalized hq)).trans
        (mul_le_mul_of_nonneg_left (norm_normalized_sub hq hpq) (Real.sqrt_nonneg _))
    have hab : ‖a - b‖ ≤ 2 * (B * ε) * ‖p - q‖ :=
      (norm_radialFactor_sub_le i hpq hs.le hT hε hB₀ hB).trans
        (mul_le_mul_of_nonneg_left (norm_sub_norm_le p q) (by positivity))
    have hb : ‖b‖ ≤ B * ε * r :=
      (norm_radialFactor_le i hs.le hB).trans (mul_le_mul_of_nonneg_left hpq (by positivity))
    have hsplit : scalarBlocks a u - scalarBlocks b v =
        scalarBlocks (a - b) u + scalarBlocks b (u - v) := by
      rw [scalarBlocks_sub_left (E := PiLp 2 (fun _ : Fin 3 => ModelMap.Sym3 l)) a b u,
        scalarBlocks_sub_right (E := PiLp 2 (fun _ : Fin 3 => ModelMap.Sym3 l)) b u v]
      abel
    rw [rotationError_eq, rotationError_eq]
    change ‖(-γ) • scalarBlocks a u - (-γ) • scalarBlocks b v‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, hsplit]
    have hc : ‖scalarBlocks (a - b) u + scalarBlocks b (u - v)‖ ≤
        (2 + 2 * Real.sqrt (l + 1)) * B * ε * ‖p - q‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_scalarBlocks (E := PiLp 2 (fun _ : Fin 3 => ModelMap.Sym3 l)) (a - b) u,
        norm_scalarBlocks (E := PiLp 2 (fun _ : Fin 3 => ModelMap.Sym3 l)) b (u - v), hu, mul_one]
      have hh := mul_le_mul hb huv (norm_nonneg _) (by positivity)
      rw [show B * ε * r * (Real.sqrt (l + 1) * (2 * ‖p - q‖ / r)) =
          2 * Real.sqrt (l + 1) * B * ε * ‖p - q‖ by field_simp [hr.ne']] at hh
      linarith only [hab, hh]
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg γ)).trans_eq (by ring)

/-- Both inequalities in (error). The constant depends only on the exponent
and tensor order and is uniform in all cutoff parameters and the number of copies. -/
theorem rotationError_bounds (l : ℕ) (γ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {m : ℕ} (i : Fin m) {T ε : ℝ}, 0 < T → 0 ≤ ε → ε ≤ 1 →
      ∀ p q : Vec3, ‖rotationError l i γ T ε p‖ ≤ C * ε * ‖p‖ ∧
        ‖rotationError l i γ T ε p - rotationError l i γ T ε q‖ ≤ C * ε * ‖p - q‖ := by
  obtain ⟨B, hB₀, hB⟩ := CellCutoff.directionClock_derivatives_bounded
  let A := |γ| * (2 + 2 * Real.sqrt (l + 1)) * B
  have hA : |γ| * B ≤ A := by
    have hh : 1 ≤ 2 + 2 * Real.sqrt (l + 1) := by
      have hn := Real.sqrt_nonneg ((l : ℝ) + 1)
      linarith only [hn]
    have hn := mul_nonneg (abs_nonneg γ) hB₀
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_left hh hn]
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro m i T ε hT hε hε₁ p q
  have hb (t : ℝ) (ht : 0 < t) := hB i T ε t hT hε hε₁ ht
  constructor
  · exact (norm_rotationError_le i γ hb p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA.trans (le_max_right _ _)) hε) (norm_nonneg _))
  · have hs : ‖rotationError l i γ T ε p - rotationError l i γ T ε q‖ ≤ A * ε * ‖p - q‖ := by
      rcases le_total ‖q‖ ‖p‖ with hpq | hqp
      · exact norm_rotationError_sub_le i γ hT hε hB₀ hb hpq
      · rw [norm_sub_rev (rotationError l i γ T ε p), norm_sub_rev p]
        exact norm_rotationError_sub_le i γ hT hε hB₀ hb hqp
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε) (norm_nonneg _))

end FatSingularSets.RotationError
