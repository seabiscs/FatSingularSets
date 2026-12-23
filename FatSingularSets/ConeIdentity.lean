module

public import FatSingularSets.ConePairing
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The angular kernel identity

Expansion of the model gradient pairings in (kernel1) of
De Filippis–Kristensen–Mingione, *Fat singular sets of minima of uniformly
convex integrals*.
-/

namespace FatSingularSets.ConeIdentity

open scoped BigOperators Matrix InnerProductSpace
open ModelMap ConePairing

private noncomputable def replacement {l : ℕ} (x u : Vec3) (k : Fin l) : Tensor3 (Fin l) :=
  Tensor3.pure (Function.update (fun _ => x) k u)

private theorem derivativeAtUnit_eq (l : ℕ) (β : ℝ) {x : Vec3} (hx : ‖x‖ = 1) (u : Vec3) :
    gDerivative l β x u = ((β - (l : ℝ)) * ⟪x, u⟫_ℝ) • Tensor3.power x +
      ∑ k, replacement x u k := by
  apply PiLp.ext
  intro i
  rw [gDerivative_apply, hx, Real.one_rpow, Real.one_rpow, mul_one, one_mul, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  congr 1
  change _ = PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin l → Fin 3 => ℝ) i (∑ k, replacement x u k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  change replacement x u k i = _
  rw [replacement, Tensor3.pure_apply, Fintype.prod_eq_prod_compl_mul k, Function.update_self]
  congr 1
  have hc : ({k}ᶜ : Finset (Fin l)) = Finset.univ.erase k := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
  rw [hc]
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private noncomputable def crossPair {l : ℕ} (i : Fin 3) (T S : Tensor3 (Fin l)) : ℝ :=
  ⟪Tensor3.lift (Tensor3.crossBasis i) T, S⟫_ℝ

private theorem crossPair_skew {l : ℕ} (i : Fin 3) (T S : Tensor3 (Fin l)) :
    crossPair i T S = -crossPair i S T := by
  simpa only [crossPair, real_inner_comm (Tensor3.lift (Tensor3.crossBasis i) S) T] using
    Tensor3.lift_skew (Tensor3.crossBasis i) (Tensor3.crossBasis_skew i) T S

private theorem crossPair_power_replacement {l : ℕ} (i : Fin 3) (m : Fin l) (x y v : Vec3) :
    crossPair i (Tensor3.power x) (replacement y v m) =
      (x.ofLp ⨯₃ v.ofLp) i * ⟪x, y⟫_ℝ ^ (l - 1) +
        ((l - 1 : ℕ) : ℝ) * (x.ofLp ⨯₃ y.ofLp) i * ⟪x, v⟫_ℝ * ⟪x, y⟫_ℝ ^ (l - 2) := by
  rw [crossPair_skew, replacement, crossPair, inner_lift_cross_replacement_power,
    ← cross_anticomm x.ofLp v.ofLp, ← cross_anticomm x.ofLp y.ofLp,
    real_inner_comm x y, real_inner_comm x v]
  change -((-((x.ofLp ⨯₃ v.ofLp) i)) * ⟪x, y⟫_ℝ ^ (l - 1) +
    ((l - 1 : ℕ) : ℝ) * (-((x.ofLp ⨯₃ y.ofLp) i)) * ⟪x, v⟫_ℝ * ⟪x, y⟫_ℝ ^ (l - 2)) = _
  ring

private theorem crossPair_power_power (l : ℕ) (i : Fin 3) (x y : Vec3) :
    crossPair i (Tensor3.power x : Tensor3 (Fin l)) (Tensor3.power y) =
      l * ⟪x, y⟫_ℝ ^ (l - 1) * (x.ofLp ⨯₃ y.ofLp) i := by
  rw [crossPair, Tensor3.lift_inner_power, Tensor3.crossBasis_inner, Fintype.card_fin, mul_assoc]

private theorem crossPair_unit_expansion {l : ℕ} (hl : 2 ≤ l) (β : ℝ) (i : Fin 3)
    {x y : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (u v : Vec3) :
    let a := (β - (l : ℝ)) * ⟪x, u⟫_ℝ
    let b := (β - (l : ℝ)) * ⟪y, v⟫_ℝ
    let t := ⟪x, y⟫_ℝ
    let d := (x.ofLp ⨯₃ y.ofLp) i
    crossPair i (gDerivative l β x u) (gDerivative l β y v) =
      (l : ℝ) * (
        a * b * (t ^ (l - 1) * d) +
        a * ((x.ofLp ⨯₃ v.ofLp) i * t ^ (l - 1) +
          ((l : ℝ) - 1) * d * ⟪x, v⟫_ℝ * t ^ (l - 2)) +
        b * ((u.ofLp ⨯₃ y.ofLp) i * t ^ (l - 1) +
          ((l : ℝ) - 1) * d * ⟪u, y⟫_ℝ * t ^ (l - 2)) +
        ((u.ofLp ⨯₃ v.ofLp) i * t ^ (l - 1) +
          ((l : ℝ) - 1) * d * ⟪u, v⟫_ℝ * t ^ (l - 2)) +
        ((l : ℝ) - 1) * (
          ((u.ofLp ⨯₃ y.ofLp) i * ⟪x, v⟫_ℝ + (x.ofLp ⨯₃ v.ofLp) i * ⟪u, y⟫_ℝ) *
            t ^ (l - 2) +
          ((l : ℝ) - 2) * d * ⟪u, y⟫_ℝ * ⟪x, v⟫_ℝ * t ^ (l - 3))) := by
  dsimp only
  let a := (β - (l : ℝ)) * ⟪x, u⟫_ℝ
  let b := (β - (l : ℝ)) * ⟪y, v⟫_ℝ
  let t := ⟪x, y⟫_ℝ
  let d := (x.ofLp ⨯₃ y.ofLp) i
  let same := (u.ofLp ⨯₃ v.ofLp) i * t ^ (l - 1) +
    ((l : ℝ) - 1) * d * ⟪u, v⟫_ℝ * t ^ (l - 2)
  let distinct :=
    ((u.ofLp ⨯₃ y.ofLp) i * ⟪x, v⟫_ℝ + (x.ofLp ⨯₃ v.ofLp) i * ⟪u, y⟫_ℝ) * t ^ (l - 2) +
      ((l : ℝ) - 2) * d * ⟪u, y⟫_ℝ * ⟪x, v⟫_ℝ * t ^ (l - 3)
  let Px : Tensor3 (Fin l) := Tensor3.power x
  let Py : Tensor3 (Fin l) := Tensor3.power y
  let R (k : Fin l) := replacement x u k
  let S (m : Fin l) := replacement y v m
  have hl₁ : 1 ≤ l := by omega
  have hPP : crossPair i Px Py = (l : ℝ) * t ^ (l - 1) * d :=
    crossPair_power_power l i x y
  have hPS (m : Fin l) : crossPair i Px (S m) =
      (x.ofLp ⨯₃ v.ofLp) i * t ^ (l - 1) +
        ((l : ℝ) - 1) * d * ⟪x, v⟫_ℝ * t ^ (l - 2) := by
    simpa only [Nat.cast_sub hl₁, Nat.cast_one] using crossPair_power_replacement i m x y v
  have hRP (k : Fin l) : crossPair i (R k) Py =
      (u.ofLp ⨯₃ y.ofLp) i * t ^ (l - 1) +
        ((l : ℝ) - 1) * d * ⟪u, y⟫_ℝ * t ^ (l - 2) := by
    dsimp only [crossPair, R, Py, replacement, t, d]
    simpa only [Nat.cast_sub hl₁, Nat.cast_one] using
      inner_lift_cross_replacement_power i k x y u
  have hsame (k : Fin l) : crossPair i (R k) (S k) = same := by
    dsimp only [crossPair, R, S, replacement, same, t, d]
    simpa only [Nat.cast_sub hl₁, Nat.cast_one] using
      inner_lift_cross_replacement_same i k x y u v
  have hdistinct {k m : Fin l} (hkm : k ≠ m) : crossPair i (R k) (S m) = distinct := by
    dsimp only [crossPair, R, S, replacement, distinct, t, d]
    simpa only [Nat.cast_sub hl, Nat.cast_ofNat] using
      inner_lift_cross_replacement_distinct i hkm x y u v
  have hsum (k : Fin l) : ∑ m, crossPair i (R k) (S m) = same + ((l : ℝ) - 1) * distinct := by
    rw [Fintype.sum_eq_add_sum_compl k, hsame]
    have hr : ∑ m ∈ {k}ᶜ, crossPair i (R k) (S m) = ∑ _m ∈ {k}ᶜ, distinct := by
      refine Finset.sum_congr rfl fun m hm => ?_
      apply hdistinct
      exact Ne.symm (by simpa only [Finset.mem_compl, Finset.mem_singleton] using hm : m ≠ k)
    rw [hr, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Finset.card_singleton,
      Fintype.card_fin, Nat.cast_sub hl₁, Nat.cast_one]
  rw [derivativeAtUnit_eq l β hx u, derivativeAtUnit_eq l β hy v]
  change crossPair i (a • Px + ∑ k, R k) (b • Py + ∑ m, S m) = _
  simp only [crossPair, map_add, map_smul, map_sum, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change b * (a * crossPair i Px Py) + b * (∑ k, crossPair i (R k) Py) +
    (a * (∑ m, crossPair i Px (S m)) + ∑ m, ∑ k, crossPair i (R k) (S m)) = _
  rw [Finset.sum_comm (f := fun m k => crossPair i (R k) (S m))]
  simp only [hPP, hPS, hRP, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, a, b, same, distinct, t, d]
  ring

private def coordinateBasis (j : Fin 3) : Fin 3 → ℝ :=
  Pi.single j 1

private noncomputable def axisExpression (x y d : Fin 3 → ℝ) (L A P W R : ℝ)
    (i j k : Fin 3) : ℝ :=
  L * (
    A * x j * (A * y k) * (P * d i) +
    A * x j * ((x ⨯₃ coordinateBasis k) i * P + (L - 1) * d i * x k * W) +
    A * y k * ((coordinateBasis j ⨯₃ y) i * P + (L - 1) * d i * y j * W) +
    ((coordinateBasis j ⨯₃ coordinateBasis k) i * P + (L - 1) * d i * coordinateBasis j k * W) +
    (L - 1) * (
      ((coordinateBasis j ⨯₃ y) i * x k + (x ⨯₃ coordinateBasis k) i * y j) * W +
      (L - 2) * d i * y j * x k * R))

/-- The contraction is evaluated with an arbitrary vector `d` so the final
cross-product pairing stays factored. -/
private theorem contract_axisExpression (x y d : Fin 3 → ℝ) (L A P W R : ℝ) :
    alternatingContraction (axisExpression x y d L A P W R) =
      L * (A ^ 2 * P * ((x ⨯₃ y) ⬝ᵥ d) + 2 * A * P * (x ⬝ᵥ x + y ⬝ᵥ y) +
        6 * P + (L - 1) * (4 * (x ⬝ᵥ y) * W - (L - 2) * R * ((x ⨯₃ y) ⬝ᵥ d))) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [alternatingContraction, axisExpression, coordinateBasis, cross_apply,
    Pi.single_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
    h01, h02, h12, h01.symm, h02.symm, h12.symm]
  ring

private theorem gradient_axisPair {l : ℕ} (hl : 2 ≤ l) (β : ℝ)
    {x y : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (i j k : Fin 3) :
    ⟪Tensor3.crossLift i (gradient l β x j), gradient l β y k⟫_ℝ =
      axisExpression x.ofLp y.ofLp (x.ofLp ⨯₃ y.ofLp) l (β - (l : ℝ))
        (⟪x, y⟫_ℝ ^ (l - 1)) (⟪x, y⟫_ℝ ^ (l - 2)) (⟪x, y⟫_ℝ ^ (l - 3)) i j k := by
  have hx₀ : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hy₀ : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  let u := EuclideanSpace.single j (1 : ℝ)
  let v := EuclideanSpace.single k (1 : ℝ)
  change crossPair i (fderiv ℝ (g l β) x u : Tensor3 (Fin l))
    (fderiv ℝ (g l β) y v : Tensor3 (Fin l)) = _
  rw [coe_fderiv_g_apply l β hx₀, coe_fderiv_g_apply l β hy₀,
    crossPair_unit_expansion hl β i hx hy u v]
  have hu : u.ofLp = coordinateBasis j := rfl
  have hv : v.ofLp = coordinateBasis k := rfl
  simp only [axisExpression, u, v, hu, hv, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private theorem vec_inner_eq_dot (x y : Vec3) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, dotProduct]

/-- Lemma 3.2, (kernel1). The identity is algebraic and holds for arbitrary exponent
`β` and tensor order at least three, in particular the source's choice (ellchoice). -/
theorem pairing_gradient_eq_kappa {l : ℕ} (hl : 3 ≤ l) (β : ℝ)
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

/-- The polar form of the model quadratic form is the contraction (ker0). -/
theorem associated_Q_eq_pairing (l : ℕ) :
    QuadraticMap.associatedHom ℝ (Q l) = pairing l :=
  QuadraticMap.associated_left_inverse ℝ (pairing_symm l)

/-- Lemma 3.2 expressed with the associated form of the model quadratic form. -/
theorem associated_Q_gradient_eq_kappa {l : ℕ} (hl : 3 ≤ l) (β : ℝ)
    {x y : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    QuadraticMap.associatedHom ℝ (Q l) (gradient l β x) (gradient l β y) =
      ConeKernel.kappa l β ⟪x, y⟫_ℝ := by
  rw [associated_Q_eq_pairing, pairing_gradient_eq_kappa hl β hx hy]

end FatSingularSets.ConeIdentity
