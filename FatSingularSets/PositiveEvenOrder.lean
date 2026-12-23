module

public import FatSingularSets.ConePairing
import all FatSingularSets.ConeIdentity
import all FatSingularSets.ConeObstruction

public section

/-! The angular obstruction, including the first positive even tensor order. -/

open Filter Set
open scoped BigOperators Matrix InnerProductSpace Topology

namespace FatSingularSets.ConeIdentity

open ModelMap ConePairing

theorem pairing_gradient_eq_kappa_of_two_le {l : ℕ} (hl : 2 ≤ l) (β : ℝ)
    {x y : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    pairing l (gradient l β x) (gradient l β y) = ConeKernel.kappa l β ⟪x, y⟫_ℝ := by
  have hxx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [← vec_inner_eq_dot, real_inner_self_eq_norm_sq, hx, one_pow]
  have hyy : y.ofLp ⬝ᵥ y.ofLp = 1 := by
    rw [← vec_inner_eq_dot, real_inner_self_eq_norm_sq, hy, one_pow]
  have hd : (x.ofLp ⨯₃ y.ofLp) ⬝ᵥ (x.ofLp ⨯₃ y.ofLp) = 1 - ⟪x, y⟫_ℝ ^ 2 := by
    rw [cross_dot_cross, hxx, hyy, dotProduct_comm y.ofLp x.ofLp, ← vec_inner_eq_dot, one_mul, sq]
  simp only [pairing_apply, gradient_axisPair (show 2 ≤ l by omega) β hx hy]
  rw [contract_axisExpression, hxx, hyy, hd, ← vec_inner_eq_dot x y, ConeKernel.kappa]
  have hpow : ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ ^ (l - 2) = ⟪x, y⟫_ℝ ^ (l - 1) := by
    rw [show l - 1 = l - 2 + 1 by omega, pow_succ, mul_comm]
  rw [show 4 * ⟪x, y⟫_ℝ * ⟪x, y⟫_ℝ ^ (l - 2) =
    4 * ⟪x, y⟫_ℝ ^ (l - 1) by rw [mul_assoc, hpow]]
  ring

end FatSingularSets.ConeIdentity

namespace FatSingularSets.ConeKernel

private theorem kappa_hasDerivAt_one_of_two_le {l : ℕ} (hl : 2 ≤ l) (β : ℝ) :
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

theorem kappa_deriv_one_eq_of_two_le {l : ℕ} (hl : 2 ≤ l) (β : ℝ) :
    deriv (kappa l β) 1 = (l : ℝ) * ((4 * β - 2) * ((l : ℝ) - 1 / 2) - β ^ 2) := by
  rw [(kappa_hasDerivAt_one_of_two_le hl β).deriv, delta]
  ring

/-- The strict reverse inequality on the tensor order makes the angular
kernel decrease at the endpoint. -/
theorem kappa_deriv_one_neg_of_two_le {l : ℕ} (hl : 2 ≤ l) {β : ℝ}
    (h : (4 * β - 2) * ((l : ℝ) - 1 / 2) < β ^ 2) : deriv (kappa l β) 1 < 0 := by
  rw [kappa_deriv_one_eq_of_two_le hl β]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < l by omega)) (sub_neg.mpr h)

/-- A negative endpoint derivative gives a larger angular value at an angle
with cosine strictly between zero and one. -/
theorem exists_kappa_gt_endpoint_of_two_le {l : ℕ} (hl : 2 ≤ l) {β : ℝ}
    (h : deriv (kappa l β) 1 < 0) : ∃ t ∈ Ioo (0 : ℝ) 1, kappa l β 1 < kappa l β t := by
  have hd := (kappa_hasDerivAt_one_of_two_le hl β).differentiableAt.hasDerivAt
  have hleft := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t, h₀, h₁, hs⟩ := (hpos.and (hlt.and (hleft.eventually (Iio_mem_nhds h)))).exists
  refine ⟨t, ⟨h₀, h₁⟩, ?_⟩
  change slope (kappa l β) 1 t < 0 at hs
  rw [slope_def_field] at hs
  have hh := (div_lt_iff_of_neg (sub_neg.mpr h₁)).mp hs
  rwa [zero_mul, sub_pos] at hh

end FatSingularSets.ConeKernel

namespace FatSingularSets.ConeComparison

open ModelMap ConePairing ConeIdentity ConeKernel

theorem exists_unit_negative_cone_secant_of_two_le {l : ℕ} (hl : 2 ≤ l) (_he : Even l)
    {β : ℝ} (_hβ : 1 / 2 < β) (_hβ₁ : β < 1)
    (h : (4 * β - 2) * ((l : ℝ) - 1 / 2) < β ^ 2) :
    deriv (kappa l β) 1 < 0 ∧
      ∃ p q : Vec3, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ Q l (H l β p - H l β q) < 0 := by
  have hneg := kappa_deriv_one_neg_of_two_le hl h
  obtain ⟨t, ht, hk⟩ := exists_kappa_gt_endpoint_of_two_le hl hneg
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_unit_inner ht.1 ht.2
  refine ⟨hneg, p, q, hp, hq, ?_⟩
  have hH (z : Vec3) (hz : ‖z‖ = 1) : H l β z = gradient l β z := by
    have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
    rw [H, ite_eq_right hz₀, hz, inv_one, one_smul, one_smul]
  rw [hH p hp, hH q hq]
  change pairing l (gradient l β p - gradient l β q) (gradient l β p - gradient l β q) < 0
  simp only [map_sub, LinearMap.sub_apply, pairing_symm l (gradient l β q) (gradient l β p),
    pairing_gradient_eq_kappa_of_two_le hl β hp hp, pairing_gradient_eq_kappa_of_two_le hl β hq hq,
    pairing_gradient_eq_kappa_of_two_le hl β hp hq, real_inner_self_eq_norm_sq, hp, hq, one_pow, hpq]
  linarith only [hk]

/-- Any fixed eligible order fails the coercive cone estimate for all
`γ` sufficiently close to one half from below. -/
theorem eventually_not_cone_bound_of_fixed_order_of_two_le {l : ℕ} (hl : 2 ≤ l) (he : Even l) :
    ∀ᶠ γ : ℝ in 𝓝[<] (1 / 2),
      ¬ ∃ c : ℝ, 1 ≤ c ∧ ∀ p q : Vec3,
        ‖p - q‖ ^ 2 / c ≤ Q l (H l (1 - γ) p - H l (1 - γ) q) := by
  let a (γ : ℝ) := (4 * (1 - γ) - 2) * ((l : ℝ) - 1 / 2) - (1 - γ) ^ 2
  have ha : Continuous a := by dsimp [a]; fun_prop
  have h₀ : a (1 / 2) < 0 := by dsimp [a]; ring_nf; norm_num
  have hnear : ∀ᶠ γ in 𝓝[<] (1 / 2 : ℝ), a γ < 0 :=
    (ha.continuousAt.eventually (Iio_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ γ in 𝓝[<] (1 / 2 : ℝ), 0 < γ :=
    Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hlt : ∀ᶠ γ : ℝ in 𝓝[<] (1 / 2), γ < 1 / 2 := self_mem_nhdsWithin
  filter_upwards [hnear, hpos, hlt] with γ hγ hγ₀ hγ₁
  rintro ⟨c, hc, hco⟩
  obtain ⟨_, p, q, _, _, hneg⟩ := exists_unit_negative_cone_secant_of_two_le hl he
    (show (1 / 2 : ℝ) < 1 - γ by linarith only [hγ₁]) (show 1 - γ < 1 by linarith only [hγ₀])
    (sub_neg.mp hγ)
  exact (not_lt_of_ge ((div_nonneg (sq_nonneg _) (zero_le_one.trans hc)).trans (hco p q))) hneg

end FatSingularSets.ConeComparison
