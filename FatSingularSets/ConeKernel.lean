module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar kernel estimates for the model singularity

The polynomial (kernel2) and the scalar estimates in Proposition 3.3 of
De Filippis–Kristensen–Mingione, *Fat singular sets of minima of uniformly
convex integrals*.
-/

namespace FatSingularSets.ConeKernel

/-- The angular kernel in (kernel2). -/
noncomputable def kappa (l : ℕ) (β t : ℝ) : ℝ :=
  (l : ℝ) * ((2 * β + 1) * t ^ (l - 1) + (1 - t ^ 2) / 2 *
    (((l : ℝ) - β) ^ 2 * t ^ (l - 1) -
      ((l : ℝ) - 1) * ((l : ℝ) - 2) * t ^ (l - 3)))

/-- The coefficient of the linear term in `1 - t ^ 2` in the factored formula. -/
noncomputable def delta (l : ℕ) (β : ℝ) : ℝ :=
  ((l : ℝ) - β) ^ 2 - ((l : ℝ) - 1) * ((l : ℝ) - 2)

theorem delta_pos {l : ℕ} (hl : 3 ≤ l) {β : ℝ} (hβ : β < 1) :
    0 < delta l β := by
  have hl' : 3 ≤ (l : ℝ) := by exact_mod_cast hl
  have hsq : ((l : ℝ) - 1) ^ 2 < ((l : ℝ) - β) ^ 2 :=
    (sq_lt_sq₀ (by linarith only [hl']) (by linarith only [hl', hβ])).2
      (by linarith only [hβ])
  unfold delta
  nlinarith only [hl', hsq]

@[simp] theorem kappa_one (l : ℕ) (β : ℝ) :
    kappa l β 1 = (l : ℝ) * (2 * β + 1) := by
  simp [kappa]

theorem kappa_odd {l : ℕ} (hl : 3 ≤ l) (he : Even l) (β : ℝ) :
    Function.Odd (kappa l β) := by
  obtain ⟨k, hk⟩ := he
  have h1 : Odd (l - 1) := ⟨k - 1, by omega⟩
  have h3 : Odd (l - 3) := ⟨k - 2, by omega⟩
  intro t
  rw [kappa, kappa, h1.neg_pow, h3.neg_pow, neg_sq]
  ring

/-- The factored expression (kappa1). It is a polynomial identity on all of `ℝ`. -/
theorem kappa_factored {l : ℕ} (hl : 3 ≤ l) (β t : ℝ) :
    kappa l β t = (l : ℝ) *
      (t ^ (l - 1) * (2 * β + 1 + delta l β * (1 - t ^ 2) / 2) -
        ((l : ℝ) - 1) * ((l : ℝ) - 2) / 2 * t ^ (l - 3) * (1 - t ^ 2) ^ 2) := by
  rw [kappa, delta, show l - 1 = l - 3 + 2 by omega, pow_add]
  ring

/-- The derivative at one in (kappa2), expressed without division by the tensor order. -/
theorem kappa_hasDerivAt_one {l : ℕ} (hl : 3 ≤ l) (β : ℝ) :
    HasDerivAt (kappa l β)
      ((l : ℝ) * (((l : ℝ) - 1) * (2 * β + 1) - delta l β)) 1 := by
  have h₁ := (hasDerivAt_pow (l - 1) (1 : ℝ)).const_mul (2 * β + 1)
  have h₂ := ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).div_const 2
  have h₃ := ((hasDerivAt_pow (l - 1) (1 : ℝ)).const_mul (((l : ℝ) - β) ^ 2)).sub
    ((hasDerivAt_pow (l - 3) (1 : ℝ)).const_mul (((l : ℝ) - 1) * ((l : ℝ) - 2)))
  have hl1 : (1 : ℕ) ≤ l := by omega
  have h : HasDerivAt (kappa l β) _ 1 := (h₁.add (h₂.mul h₃)).const_mul (l : ℝ)
  simp only [Pi.sub_apply, one_pow, Nat.cast_sub hl1, Nat.cast_one, Nat.cast_ofNat,
    mul_one, sub_self, zero_div, zero_mul, add_zero] at h
  convert h using 1
  unfold delta
  ring

/-- The endpoint derivative has the positive quantitative lower bound in (kappa2). -/
theorem kappa_endpoint_coefficient_ge {l : ℕ} {γ : ℝ}
    (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    1 + 2 * γ - (1 - γ) ^ 2 ≤
      ((l : ℝ) - 1) * (2 * (1 - γ) + 1) - delta l (1 - γ) := by
  unfold delta
  linarith only [hchoice]

theorem kappa_deriv_one_pos {l : ℕ} (hl : 3 ≤ l) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    0 < deriv (kappa l (1 - γ)) 1 := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hs' : (1 - γ) ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ (by linarith only [hγ₁]) zero_le_one).2 (by linarith only [hγ])
  have hs : (1 - γ) ^ 2 < 1 := by simpa only [one_pow] using hs'
  have hpos : 0 < 1 + 2 * γ - (1 - γ) ^ 2 := by linarith only [hs, hγ]
  rw [(kappa_hasDerivAt_one hl (1 - γ)).deriv]
  exact mul_pos hl' (lt_of_lt_of_le hpos
    (kappa_endpoint_coefficient_ge hchoice))

private theorem pow_mul_bernoulli_le_one {t : ℝ}
    (ht : 0 < t) (n : ℕ) :
    t ^ n * (1 + (n : ℝ) * (1 - t ^ 2) / 2) ≤ 1 := by
  have hsmall : (1 - t ^ 2) / 2 ≤ t⁻¹ - 1 := by
    have h : 2 - t ≤ 1 / t :=
      (le_div_iff₀ ht).2 (by nlinarith only [sq_nonneg (t - 1)])
    rw [one_div] at h
    linarith only [h, sq_nonneg (t - 1)]
  have hbern := one_add_mul_le_pow (a := t⁻¹ - 1) (by linarith [inv_nonneg.mpr ht.le]) n
  rw [show 1 + (t⁻¹ - 1) = t⁻¹ by ring] at hbern
  calc
    _ ≤ t ^ n * (1 + (n : ℝ) * (t⁻¹ - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
      rw [mul_div_assoc]
      gcongr
    _ ≤ t ^ n * t⁻¹ ^ n := mul_le_mul_of_nonneg_left hbern (pow_nonneg ht.le _)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]

/-- The strict maximum estimate on the positive half of the interval. -/
theorem kappa_lt_one_of_pos {l : ℕ} (hl : 8 ≤ l) {γ t : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ))
    (ht : 0 < t) (ht₁ : t < 1) : kappa l (1 - γ) t < kappa l (1 - γ) 1 := by
  have hl' : 8 ≤ (l : ℝ) := by exact_mod_cast hl
  have hβ : 0 < 2 * (1 - γ) + 1 := by linarith only [hγ₁]
  have hγsq : (1 - γ) ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ (by linarith only [hγ₁]) zero_le_one).2 (by linarith only [hγ])
  have hd := kappa_endpoint_coefficient_ge hchoice
  have hlt : delta l (1 - γ) < ((l : ℝ) - 1) * (2 * (1 - γ) + 1) := by
    nlinarith only [hγ, hγsq, hd]
  have hz : 0 < 1 - t ^ 2 := by
    have h := (sq_lt_sq₀ ht.le zero_le_one).2 ht₁
    simpa only [one_pow, sub_pos] using h
  have hl1 : (1 : ℕ) ≤ l := by omega
  have hbern := pow_mul_bernoulli_le_one ht (l - 1)
  rw [Nat.cast_sub hl1, Nat.cast_one] at hbern
  have hl₁ : 0 ≤ (l : ℝ) - 1 := by linarith only [hl']
  have hl₂ : 0 ≤ (l : ℝ) - 2 := by linarith only [hl']
  rw [kappa_factored (by omega), kappa_one]
  refine mul_lt_mul_of_pos_left ?_ (by linarith only [hl'])
  calc
    _ ≤ t ^ (l - 1) * (2 * (1 - γ) + 1 + delta l (1 - γ) * (1 - t ^ 2) / 2) :=
      sub_le_self _ (by positivity)
    _ < (2 * (1 - γ) + 1) * (t ^ (l - 1) *
        (1 + ((l : ℝ) - 1) * (1 - t ^ 2) / 2)) := by
      have h := mul_lt_mul_of_pos_right hlt hz
      have h' := mul_lt_mul_of_pos_left h (pow_pos ht (l - 1))
      linarith only [h']
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbern hβ.le

private theorem sq_mul_exp_neg_le {b z : ℝ} (hb : 0 < b) (hz : 0 ≤ z) :
    z ^ 2 * Real.exp (-(b * z)) ≤ 4 / (Real.exp 1 * b) ^ 2 := by
  have he := Real.mul_exp_neg_le_exp_neg_one (b * z / 2)
  have he₀ : 0 ≤ b * z / 2 * Real.exp (-(b * z / 2)) := by positivity
  have hs := pow_le_pow_left₀ he₀ he 2
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  rw [show (2 : ℝ) * -(b * z / 2) = -(b * z) by ring] at hs
  have hbs : 0 < (Real.exp 1 * b) ^ 2 := by positivity
  apply (le_div_iff₀ hbs).2
  have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ (4 : ℝ) * Real.exp 1 ^ 2 by positivity)
  have hx : Real.exp (-2) * (4 * Real.exp 1 ^ 2) = 4 := by
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat, mul_one]
    rw [mul_left_comm, ← Real.exp_add]
    norm_num
  rw [hx] at h
  convert h using 1
  ring

private theorem kappa_neg_bound_lt_two :
    (336 : ℝ) / (25 * Real.exp 1 ^ 2) < 2 := by
  have he := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one 4
  have hval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at he
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 3) he 2
  refine (div_lt_iff₀ (by positivity)).2 ?_
  linarith only [hs]

private theorem ratio_le {l : ℕ} (hl : 8 ≤ l) :
    ((l : ℝ) - 1) * ((l : ℝ) - 2) ≤ 42 / 25 * ((l : ℝ) - 3) ^ 2 := by
  have h : 8 ≤ (l : ℝ) := by exact_mod_cast hl
  have hp : 0 ≤ ((l : ℝ) - 8) * (17 * (l : ℝ) - 41) :=
    mul_nonneg (by linarith only [h]) (by linarith only [h])
  nlinarith only [hp]

private theorem pow_le_exp_decay {l : ℕ} (hl : 8 ≤ l) {r : ℝ}
    (hr : 0 ≤ r) :
    r ^ (l - 3) ≤ Real.exp (-(((l : ℝ) - 3) * (1 - r ^ 2) / 2)) := by
  have hL : 0 ≤ (l : ℝ) - 3 := by
    have h : 8 ≤ (l : ℝ) := by exact_mod_cast hl
    linarith only [h]
  have hl3 : (3 : ℕ) ≤ l := by omega
  calc
    _ = (r ^ 2) ^ (((l : ℝ) - 3) / 2) := by
      rw [← Real.rpow_natCast_mul hr, show ((2 : ℕ) : ℝ) * (((l : ℝ) - 3) / 2) =
        ((l - 3 : ℕ) : ℝ) by push_cast [Nat.cast_sub hl3]; ring, Real.rpow_natCast]
    _ ≤ Real.exp (-(1 - r ^ 2)) ^ (((l : ℝ) - 3) / 2) := by
      have h := Real.add_one_le_exp (-(1 - r ^ 2))
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith only [h]) (by positivity)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

/-- The uniform upper bound for the negative half of the interval in Proposition 3.3. -/
theorem kappa_div_le_of_neg {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ t : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (ht₀ : -1 ≤ t) (ht : t < 0) :
    kappa l (1 - γ) t / (l : ℝ) ≤ 336 / (25 * Real.exp 1 ^ 2) := by
  let r := -t
  have hr : 0 < r := neg_pos.mpr ht
  have hr₁ : r ≤ 1 := by
    dsimp only [r]
    linarith only [ht₀]
  let z := 1 - r ^ 2
  let b := ((l : ℝ) - 3) / 2
  have hz : 0 ≤ z := by
    have h := pow_le_pow_left₀ hr.le hr₁ 2
    simpa only [one_pow, z, sub_nonneg] using h
  have hl' : 8 ≤ (l : ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (l : ℝ) := by linarith only [hl']
  have hl₁ : 0 ≤ (l : ℝ) - 1 := by linarith only [hl']
  have hl₂ : 0 ≤ (l : ℝ) - 2 := by linarith only [hl']
  have hb : 0 < b := by dsimp only [b]; linarith only [hl']
  have hβ : 0 < 2 * (1 - γ) + 1 := by linarith only [hγ₁]
  have hδ := delta_pos (l := l) (by omega) (β := 1 - γ) (by linarith only [hγ])
  have heq : kappa l (1 - γ) t = -kappa l (1 - γ) r := by
    have h := kappa_odd (by omega) he (1 - γ) r
    rw [show -r = t by simp only [r, neg_neg]] at h
    exact h
  rw [heq, kappa_factored (by omega), ← mul_neg, mul_div_cancel_left₀ _ hl₀.ne']
  change -(_ - ((l : ℝ) - 1) * ((l : ℝ) - 2) / 2 * r ^ (l - 3) * z ^ 2) ≤ _
  calc
    _ ≤ ((l : ℝ) - 1) * ((l : ℝ) - 2) / 2 * (r ^ (l - 3) * z ^ 2) := by
      have h : 0 ≤ r ^ (l - 1) * (2 * (1 - γ) + 1 + delta l (1 - γ) * z / 2) :=
        mul_nonneg (pow_nonneg hr.le _) (add_nonneg hβ.le (by positivity))
      linarith only [h]
    _ ≤ ((l : ℝ) - 1) * ((l : ℝ) - 2) / 2 *
        (z ^ 2 * Real.exp (-(b * z))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm (z ^ 2)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
      rw [show -(b * z) = -(((l : ℝ) - 3) * (1 - r ^ 2) / 2) by
        dsimp only [b, z]
        ring]
      exact pow_le_exp_decay hl hr.le
    _ ≤ ((l : ℝ) - 1) * ((l : ℝ) - 2) / 2 * (4 / (Real.exp 1 * b) ^ 2) :=
      mul_le_mul_of_nonneg_left (sq_mul_exp_neg_le hb hz) (by positivity)
    _ ≤ (42 / 25 * ((l : ℝ) - 3) ^ 2) / 2 * (4 / (Real.exp 1 * b) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right (ratio_le hl) (by norm_num)
    _ = _ := by
      dsimp only [b]
      have hL : (l : ℝ) - 3 ≠ 0 := by linarith only [hl']
      have hE := (Real.exp_pos 1).ne'
      field_simp
      ring

/-- The angular kernel attains its maximum on the interval only at one. -/
theorem kappa_lt_one {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ t : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ))
    (ht₀ : -1 ≤ t) (ht₁ : t < 1) : kappa l (1 - γ) t < kappa l (1 - γ) 1 := by
  have hl₀ : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [kappa_one]
    have hβ : (2 : ℝ) < 2 * (1 - γ) + 1 := by linarith only [hγ₁]
    simpa only [mul_comm (l : ℝ)] using
      (div_lt_iff₀ hl₀).1 ((kappa_div_le_of_neg hl he hγ hγ₁ ht₀ ht).trans_lt
        (kappa_neg_bound_lt_two.trans hβ))
  · have hl1 : l - 1 ≠ 0 := by omega
    have hl3 : l - 3 ≠ 0 := by omega
    have hzero : kappa l (1 - γ) 0 = 0 := by
      simp only [kappa, zero_pow hl1, zero_pow hl3, zero_pow (by decide : 2 ≠ 0), mul_zero,
        sub_self, add_zero]
    rw [hzero, kappa_one]
    exact mul_pos hl₀ (by linarith only [hγ₁])
  · exact kappa_lt_one_of_pos hl hγ hγ₁ hchoice ht ht₁

/-- The scalar gap estimate (kappa3) including the endpoint. -/
theorem kappa_linear_gap {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (1 - t) / c ≤ kappa l (1 - γ) 1 - kappa l (1 - γ) t := by
  let f := kappa l (1 - γ)
  have hc : Continuous f := by
    unfold f kappa
    fun_prop
  have hd : DifferentiableAt ℝ f 1 := (kappa_hasDerivAt_one (by omega) _).differentiableAt
  have hds : ContinuousOn (dslope f 1) (Set.Icc (-1 : ℝ) 1) := by
    intro x _
    rcases eq_or_ne x 1 with rfl | hx
    · exact (continuousAt_dslope_same.2 hd).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hx).2 hc.continuousAt).continuousWithinAt
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < dslope f 1 x := by
    rcases eq_or_ne x 1 with rfl | hne
    · rw [dslope_same]
      exact kappa_deriv_one_pos (by omega) hγ hγ₁ hchoice
    · rw [dslope_of_ne _ hne, slope_def_field]
      have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
      exact div_pos_of_neg_of_neg
        (sub_neg.2 (kappa_lt_one hl he hγ hγ₁ hchoice hx.1 hlt)) (sub_neg.2 hlt)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, by norm_num, le_rfl⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty) hds
  let a := min 1 (dslope f 1 x₀)
  have ha : 0 < a := lt_min zero_lt_one (hp x₀ hx₀)
  have ha₁ : a ≤ 1 := min_le_left _ _
  refine ⟨a⁻¹, (one_le_inv₀ ha).2 ha₁, ?_⟩
  intro t ht
  rcases eq_or_ne t 1 with rfl | hne
  · simp
  have hlow : a ≤ dslope f 1 t := (min_le_right _ _).trans (hmin ht)
  have hnorm : dslope f 1 t * (1 - t) = f 1 - f t := by
    rw [dslope_of_ne _ hne, slope_def_field]
    field_simp [sub_ne_zero.mpr hne]
    ring
  calc
    (1 - t) / a⁻¹ = a * (1 - t) := by rw [div_eq_mul_inv, inv_inv, mul_comm]
    _ ≤ dslope f 1 t * (1 - t) := mul_le_mul_of_nonneg_right hlow (sub_nonneg.2 ht.2)
    _ = _ := hnorm

/-- The radial inequality after expanding the quadratic form, using only the
scalar kernel. The identification with the paired gradients belongs to (kernel1). -/
theorem kappa_radial_gap {l : ℕ} (hl : 8 ≤ l) (he : Even l) {γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 2) (hchoice : 1 ≤ (1 - 2 * γ) * (l : ℝ)) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (r ^ 2 + s ^ 2 - 2 * r * s * t) / c ≤
        r ^ 2 * kappa l (1 - γ) 1 - 2 * r * s * kappa l (1 - γ) t +
          s ^ 2 * kappa l (1 - γ) 1 := by
  obtain ⟨c, hc, hgap⟩ := kappa_linear_gap hl he hγ hγ₁ hchoice
  refine ⟨c, hc, ?_⟩
  intro r s hr hs t ht
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  have hk : 1 ≤ kappa l (1 - γ) 1 := by
    rw [kappa_one]
    exact one_le_mul_of_one_le_of_one_le hl' (by linarith only [hγ₁])
  have hc' : 0 < c := by linarith only [hc]
  have hdiv : 1 / c ≤ kappa l (1 - γ) 1 := by
    apply le_trans _ hk
    simpa only [one_mul] using (div_le_iff₀ hc').2
      (show (1 : ℝ) ≤ 1 * c by rwa [one_mul])
  calc
    _ = (r - s) ^ 2 * (1 / c) + 2 * r * s * ((1 - t) / c) := by ring
    _ ≤ (r - s) ^ 2 * kappa l (1 - γ) 1 +
          2 * r * s * (kappa l (1 - γ) 1 - kappa l (1 - γ) t) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (hgap t ht) (by positivity))
    _ = _ := by ring

end FatSingularSets.ConeKernel
