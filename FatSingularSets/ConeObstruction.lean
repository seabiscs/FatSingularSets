module

public import FatSingularSets.ConeIdentity

@[expose] public section

/-! The angular obstruction from Remark 3.4. -/

open Filter Set
open scoped InnerProductSpace Topology

namespace FatSingularSets.ConeKernel

/-- The expanded form of the endpoint derivative in (kappa2). -/
theorem kappa_deriv_one_eq {l : ℕ} (hl : 3 ≤ l) (β : ℝ) :
    deriv (kappa l β) 1 = (l : ℝ) * ((4 * β - 2) * ((l : ℝ) - 1 / 2) - β ^ 2) := by
  rw [(kappa_hasDerivAt_one hl β).deriv, delta]
  ring

/-- The strict reverse inequality on the tensor order makes the angular
kernel decrease at the endpoint. -/
theorem kappa_deriv_one_neg {l : ℕ} (hl : 3 ≤ l) {β : ℝ}
    (h : (4 * β - 2) * ((l : ℝ) - 1 / 2) < β ^ 2) : deriv (kappa l β) 1 < 0 := by
  rw [kappa_deriv_one_eq hl β]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < l by omega)) (sub_neg.mpr h)

/-- A negative endpoint derivative gives a larger angular value at an angle
with cosine strictly between zero and one. -/
theorem exists_kappa_gt_endpoint {l : ℕ} (hl : 3 ≤ l) {β : ℝ}
    (h : deriv (kappa l β) 1 < 0) : ∃ t ∈ Ioo (0 : ℝ) 1, kappa l β 1 < kappa l β t := by
  have hd := (kappa_hasDerivAt_one hl β).differentiableAt.hasDerivAt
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

private theorem exists_unit_inner {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    ∃ p q : Vec3, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ = t := by
  let p : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let q : Vec3 := WithLp.toLp 2 ![t, Real.sqrt (1 - t ^ 2), 0]
  have hs : 0 ≤ 1 - t ^ 2 := by nlinarith only [h₀, h₁, mul_nonneg h₀.le (sub_nonneg.mpr h₁.le)]
  have hq : ‖q‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    change ‖t‖ ^ 2 + ‖Real.sqrt (1 - t ^ 2)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1 ^ 2
    rw [Real.norm_of_nonneg h₀.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    simp
  refine ⟨p, q, by simp [p], (sq_eq_sq_iff_eq_or_eq_neg.mp hq).resolve_right (by
    intro h; linarith only [h, norm_nonneg q]), ?_⟩
  rw [show p = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from rfl, EuclideanSpace.inner_single_left]
  simp [q]

/-- Remark 3.4. Under the strict reverse endpoint inequality, even tensor
orders in the range of the angular identity admit unit vectors whose cone
secant has strictly negative quadratic energy. -/
theorem exists_unit_negative_cone_secant {l : ℕ} (hl : 3 ≤ l) (_he : Even l)
    {β : ℝ} (_hβ : 1 / 2 < β) (_hβ₁ : β < 1)
    (h : (4 * β - 2) * ((l : ℝ) - 1 / 2) < β ^ 2) :
    deriv (kappa l β) 1 < 0 ∧
      ∃ p q : Vec3, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ Q l (H l β p - H l β q) < 0 := by
  have hneg := kappa_deriv_one_neg hl h
  obtain ⟨t, ht, hk⟩ := exists_kappa_gt_endpoint hl hneg
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_unit_inner ht.1 ht.2
  refine ⟨hneg, p, q, hp, hq, ?_⟩
  have hH (z : Vec3) (hz : ‖z‖ = 1) : H l β z = gradient l β z := by
    have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
    rw [H, ite_eq_right hz₀, hz, inv_one, one_smul, one_smul]
  rw [hH p hp, hH q hq]
  change pairing l (gradient l β p - gradient l β q) (gradient l β p - gradient l β q) < 0
  simp only [map_sub, LinearMap.sub_apply, pairing_symm l (gradient l β q) (gradient l β p),
    pairing_gradient_eq_kappa hl β hp hp, pairing_gradient_eq_kappa hl β hq hq,
    pairing_gradient_eq_kappa hl β hp hq, real_inner_self_eq_norm_sq, hp, hq, one_pow, hpq]
  linarith only [hk]

/-- Any fixed eligible order fails the coercive cone estimate for all
`γ` sufficiently close to one half from below. -/
theorem eventually_not_cone_bound_of_fixed_order {l : ℕ} (hl : 3 ≤ l) (he : Even l) :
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
  obtain ⟨_, p, q, _, _, hneg⟩ := exists_unit_negative_cone_secant hl he
    (show (1 / 2 : ℝ) < 1 - γ by linarith only [hγ₁]) (show 1 - γ < 1 by linarith only [hγ₀])
    (sub_neg.mp hγ)
  exact (not_lt_of_ge ((div_nonneg (sq_nonneg _) (zero_le_one.trans hc)).trans (hco p q))) hneg

end FatSingularSets.ConeComparison
