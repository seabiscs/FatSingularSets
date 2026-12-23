module

public import FatSingularSets.ModelMap
public import FatSingularSets.ConeKernel
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bilinear pairings of model gradients

Constituent identities for (kernel1) of De Filippis–Kristensen–Mingione,
*Fat singular sets of minima of uniformly convex integrals*.
-/

namespace FatSingularSets.ConePairing

open scoped BigOperators Matrix InnerProductSpace
open ModelMap

abbrev GradientSpace (l : ℕ) := PiLp 2 (fun _ : Fin 3 => Sym3 l)

/-- Contraction with the three-dimensional alternating symbol. -/
def alternatingContraction (F : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  F 0 1 2 + F 1 2 0 + F 2 0 1 - F 0 2 1 - F 1 0 2 - F 2 1 0

/-- The polar form (ker0), with the six nonzero alternating terms made explicit. -/
noncomputable def pairing (l : ℕ) : LinearMap.BilinMap ℝ (GradientSpace l) ℝ where
  toFun X :=
    { toFun := fun Y => alternatingContraction (fun i j k => ⟪Tensor3.crossLift i (X j), Y k⟫_ℝ) / 2
      map_add' := by
        intro Y Z
        simp only [alternatingContraction, PiLp.add_apply, inner_add_right]
        ring
      map_smul' := by
        intro c Y
        simp only [alternatingContraction, PiLp.smul_apply, real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' X Z := by
    ext Y
    change alternatingContraction (fun i j k => ⟪Tensor3.crossLift i ((X + Z) j), Y k⟫_ℝ) / 2 =
      alternatingContraction (fun i j k => ⟪Tensor3.crossLift i (X j), Y k⟫_ℝ) / 2 +
        alternatingContraction (fun i j k => ⟪Tensor3.crossLift i (Z j), Y k⟫_ℝ) / 2
    simp only [alternatingContraction, PiLp.add_apply, map_add, inner_add_left]
    ring
  map_smul' c X := by
    ext Y
    change alternatingContraction (fun i j k => ⟪Tensor3.crossLift i ((c • X) j), Y k⟫_ℝ) / 2 =
      c * (alternatingContraction (fun i j k => ⟪Tensor3.crossLift i (X j), Y k⟫_ℝ) / 2)
    have hs (u v : Sym3 l) : ⟪c • u, v⟫_ℝ = c * ⟪u, v⟫_ℝ := real_inner_smul_left u v c
    simp only [alternatingContraction, PiLp.smul_apply, map_smul, hs]
    ring

theorem pairing_apply (l : ℕ) (X Y : GradientSpace l) :
    pairing l X Y = alternatingContraction (fun i j k => ⟪Tensor3.crossLift i (X j), Y k⟫_ℝ) / 2 :=
  rfl

theorem pairing_symm (l : ℕ) (X Y : GradientSpace l) :
    pairing l X Y = pairing l Y X := by
  have h (i j k : Fin 3) : ⟪Tensor3.crossLift i (Y j), X k⟫_ℝ =
      -⟪Tensor3.crossLift i (X k), Y j⟫_ℝ := by
    simpa only [real_inner_comm (Tensor3.crossLift i (X k)) (Y j)] using
      Tensor3.crossLift_skew i (Y j) (X k)
  simp only [pairing_apply, alternatingContraction]
  conv_rhs => simp only [h]
  ring

/-- The model quadratic form of (defQl). -/
noncomputable def Q (l : ℕ) : QuadraticForm ℝ (GradientSpace l) :=
  (pairing l).toQuadraticMap

theorem Q_apply (l : ℕ) (X : GradientSpace l) :
    Q l X =
      ⟪Tensor3.crossLift 0 (X 1), X 2⟫_ℝ + ⟪Tensor3.crossLift 1 (X 2), X 0⟫_ℝ +
        ⟪Tensor3.crossLift 2 (X 0), X 1⟫_ℝ := by
  change pairing l X X = _
  rw [pairing_apply, alternatingContraction]
  have h01 : ⟪Tensor3.crossLift 0 (X 2), X 1⟫_ℝ =
      -⟪Tensor3.crossLift 0 (X 1), X 2⟫_ℝ := by
    rw [Tensor3.crossLift_skew, ← real_inner_comm]
  have h12 : ⟪Tensor3.crossLift 1 (X 0), X 2⟫_ℝ =
      -⟪Tensor3.crossLift 1 (X 2), X 0⟫_ℝ := by
    rw [Tensor3.crossLift_skew, ← real_inner_comm]
  have h20 : ⟪Tensor3.crossLift 2 (X 1), X 0⟫_ℝ =
      -⟪Tensor3.crossLift 2 (X 0), X 1⟫_ℝ := by
    rw [Tensor3.crossLift_skew, ← real_inner_comm]
  rw [h01, h12, h20]
  ring

/-- The coordinate form of the tensor action paired against arbitrary pure tensors.
This is the factor-by-factor extension of (propJ). -/
theorem inner_lift_crossBasis_pure {l : ℕ} (i : Fin 3) (f g : Fin l → Vec3) :
    ⟪Tensor3.lift (Tensor3.crossBasis i) (Tensor3.pure f), Tensor3.pure g⟫_ℝ =
      ∑ k : Fin l, ((f k).ofLp ⨯₃ (g k).ofLp) i * ∏ j ∈ {k}ᶜ, ⟪f j, g j⟫_ℝ := by
  rw [Tensor3.lift, LinearMap.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tensor3.slotMap_pure, Tensor3.inner_pure, Fintype.prod_eq_mul_prod_compl k,
    Function.update_self, Tensor3.crossBasis_inner]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ k := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hj
  rw [Function.update_of_ne hne]

private theorem prod_with_constant_rest {l : ℕ} (a : Fin l → ℝ) (s t : Finset (Fin l))
    (hst : t ⊆ s) (c : ℝ) (hc : ∀ j ∈ s \ t, a j = c) :
    (∏ j ∈ s, a j) = (∏ j ∈ t, a j) * c ^ (s.card - t.card) := by
  rw [← Finset.prod_sdiff hst, mul_comm, ← Finset.card_sdiff_of_subset hst]
  congr 1
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl hc

private theorem weighted_prod_one {l : ℕ} (k : Fin l) (a b : Fin l → ℝ) (t c : ℝ)
    (ha : ∀ j, j ≠ k → a j = t) (hb : ∀ j, j ≠ k → b j = c) :
    (∑ j, b j * ∏ m ∈ {j}ᶜ, a m) =
      b k * t ^ (l - 1) + ((l - 1 : ℕ) : ℝ) * c * a k * t ^ (l - 2) := by
  have hp : (∏ m ∈ {k}ᶜ, a m) = t ^ (l - 1) := by
    have hc : ({k}ᶜ : Finset (Fin l)).card = l - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    rw [← hc, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => ha j
      (by simpa only [Finset.mem_compl, Finset.mem_singleton] using hj)
  have hc : ∀ j ∈ ({k}ᶜ : Finset (Fin l)),
      b j * (∏ m ∈ {j}ᶜ, a m) = c * (a k * t ^ (l - 2)) := by
    intro j hj
    have hne : j ≠ k := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hj
    have hsub : ({k} : Finset (Fin l)) ⊆ {j}ᶜ := by
      simpa only [Finset.singleton_subset_iff, Finset.mem_compl, Finset.mem_singleton] using hne.symm
    rw [hb j hne, prod_with_constant_rest a _ _ hsub t, Finset.prod_singleton,
      Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Finset.card_singleton, show (l - 1) - 1 = l - 2 by omega]
    intro m hm
    exact ha m (by simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hm).2)
  rw [Fintype.sum_eq_add_sum_compl k, hp,
    Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
    Finset.card_singleton]
  ring

/-- Pairing with one replaced factor. The coefficient is independent of the chosen
position of that factor. -/
theorem inner_lift_cross_replacement_power {l : ℕ} (i : Fin 3) (k : Fin l) (x y u : Vec3) :
    ⟪Tensor3.lift (Tensor3.crossBasis i) (Tensor3.pure (Function.update (fun _ => x) k u)),
      Tensor3.power y⟫_ℝ =
      (u.ofLp ⨯₃ y.ofLp) i * ⟪x, y⟫_ℝ ^ (l - 1) +
        ((l - 1 : ℕ) : ℝ) * (x.ofLp ⨯₃ y.ofLp) i * ⟪u, y⟫_ℝ * ⟪x, y⟫_ℝ ^ (l - 2) := by
  rw [Tensor3.power, inner_lift_crossBasis_pure]
  let a := fun j : Fin l => ⟪Function.update (fun _ => x) k u j, y⟫_ℝ
  let b := fun j : Fin l => ((Function.update (fun _ => x) k u j).ofLp ⨯₃ y.ofLp) i
  have ha : ∀ j, j ≠ k → a j = ⟪x, y⟫_ℝ := by
    intro j hj
    dsimp only [a]
    rw [Function.update_of_ne hj]
  have hb : ∀ j, j ≠ k → b j = (x.ofLp ⨯₃ y.ofLp) i := by
    intro j hj
    dsimp only [b]
    rw [Function.update_of_ne hj]
  simpa only [a, b, Function.update_self] using weighted_prod_one k a b _ _ ha hb

/-- Pairing where the replaced factors on the two sides are at the same position. -/
theorem inner_lift_cross_replacement_same {l : ℕ} (i : Fin 3) (k : Fin l)
    (x y u v : Vec3) :
    ⟪Tensor3.lift (Tensor3.crossBasis i) (Tensor3.pure (Function.update (fun _ => x) k u)),
      Tensor3.pure (Function.update (fun _ => y) k v)⟫_ℝ =
      (u.ofLp ⨯₃ v.ofLp) i * ⟪x, y⟫_ℝ ^ (l - 1) +
        ((l - 1 : ℕ) : ℝ) * (x.ofLp ⨯₃ y.ofLp) i * ⟪u, v⟫_ℝ * ⟪x, y⟫_ℝ ^ (l - 2) := by
  rw [inner_lift_crossBasis_pure]
  let a := fun j : Fin l => ⟪Function.update (fun _ => x) k u j, Function.update (fun _ => y) k v j⟫_ℝ
  let b := fun j : Fin l =>
    ((Function.update (fun _ => x) k u j).ofLp ⨯₃ (Function.update (fun _ => y) k v j).ofLp) i
  have ha : ∀ j, j ≠ k → a j = ⟪x, y⟫_ℝ := by
    intro j hj
    dsimp only [a]
    simp only [Function.update_of_ne hj]
  have hb : ∀ j, j ≠ k → b j = (x.ofLp ⨯₃ y.ofLp) i := by
    intro j hj
    dsimp only [b]
    simp only [Function.update_of_ne hj]
  simpa only [a, b, Function.update_self] using weighted_prod_one k a b _ _ ha hb

private theorem weighted_prod_two {l : ℕ} {k m : Fin l} (hkm : k ≠ m)
    (a b : Fin l → ℝ) (t c : ℝ)
    (ha : ∀ j, j ≠ k → j ≠ m → a j = t) (hb : ∀ j, j ≠ k → j ≠ m → b j = c) :
    (∑ j, b j * ∏ j' ∈ {j}ᶜ, a j') =
      (b k * a m + b m * a k) * t ^ (l - 2) +
        ((l - 2 : ℕ) : ℝ) * c * a k * a m * t ^ (l - 3) := by
  have hk : (∏ j ∈ {k}ᶜ, a j) = a m * t ^ (l - 2) := by
    have hs : ({m} : Finset (Fin l)) ⊆ {k}ᶜ := by
      simpa only [Finset.singleton_subset_iff, Finset.mem_compl, Finset.mem_singleton] using hkm.symm
    rw [prod_with_constant_rest a _ _ hs t, Finset.prod_singleton, Finset.card_compl,
      Fintype.card_fin, Finset.card_singleton, Finset.card_singleton,
      show (l - 1) - 1 = l - 2 by omega]
    intro j hj
    have hd := Finset.mem_sdiff.mp hj
    exact ha j (by simpa only [Finset.mem_compl, Finset.mem_singleton] using hd.1)
      (by simpa only [Finset.mem_singleton] using hd.2)
  have hm : (∏ j ∈ {m}ᶜ, a j) = a k * t ^ (l - 2) := by
    have hs : ({k} : Finset (Fin l)) ⊆ {m}ᶜ := by
      simpa only [Finset.singleton_subset_iff, Finset.mem_compl, Finset.mem_singleton] using hkm
    rw [prod_with_constant_rest a _ _ hs t, Finset.prod_singleton, Finset.card_compl,
      Fintype.card_fin, Finset.card_singleton, Finset.card_singleton,
      show (l - 1) - 1 = l - 2 by omega]
    intro j hj
    have hd := Finset.mem_sdiff.mp hj
    exact ha j (by simpa only [Finset.mem_singleton] using hd.2)
      (by simpa only [Finset.mem_compl, Finset.mem_singleton] using hd.1)
  have hrest :
      ∀ j ∈ (Finset.univ \ {k, m} : Finset (Fin l)),
        b j * (∏ j' ∈ {j}ᶜ, a j') = c * ((a k * a m) * t ^ (l - 3)) := by
    intro j hj
    have hne : ¬(j = k ∨ j = m) := by
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] using hj
    have hs : ({k, m} : Finset (Fin l)) ⊆ {j}ᶜ := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h
      · subst p
        simpa only [Finset.mem_compl, Finset.mem_singleton] using
          (show k ≠ j from fun hh => hne (Or.inl hh.symm))
      · subst p
        simpa only [Finset.mem_compl, Finset.mem_singleton] using
          (show m ≠ j from fun hh => hne (Or.inr hh.symm))
    rw [hb j (fun h => hne (Or.inl h)) (fun h => hne (Or.inr h)),
      prod_with_constant_rest a _ _ hs t, Finset.prod_pair hkm, Finset.card_compl,
      Fintype.card_fin, Finset.card_singleton, Finset.card_pair hkm,
      show (l - 1) - 2 = l - 3 by omega]
    intro p hp
    have hn : ¬ (p = k ∨ p = m) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_sdiff.mp hp).2
    exact ha p (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
  rw [← Finset.sum_sdiff (Finset.subset_univ ({k, m} : Finset (Fin l))),
    Finset.sum_pair hkm, hk, hm, Finset.sum_congr rfl hrest,
    Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_pair hkm]
  ring

/-- Pairing where the replaced factors are at different positions. -/
theorem inner_lift_cross_replacement_distinct {l : ℕ} (i : Fin 3) {k m : Fin l} (hkm : k ≠ m)
    (x y u v : Vec3) :
    ⟪Tensor3.lift (Tensor3.crossBasis i) (Tensor3.pure (Function.update (fun _ => x) k u)),
      Tensor3.pure (Function.update (fun _ => y) m v)⟫_ℝ =
      ((u.ofLp ⨯₃ y.ofLp) i * ⟪x, v⟫_ℝ + (x.ofLp ⨯₃ v.ofLp) i * ⟪u, y⟫_ℝ) *
        ⟪x, y⟫_ℝ ^ (l - 2) +
      ((l - 2 : ℕ) : ℝ) * (x.ofLp ⨯₃ y.ofLp) i * ⟪u, y⟫_ℝ * ⟪x, v⟫_ℝ *
        ⟪x, y⟫_ℝ ^ (l - 3) := by
  rw [inner_lift_crossBasis_pure]
  let a := fun j : Fin l => ⟪Function.update (fun _ => x) k u j, Function.update (fun _ => y) m v j⟫_ℝ
  let b := fun j : Fin l =>
    ((Function.update (fun _ => x) k u j).ofLp ⨯₃ (Function.update (fun _ => y) m v j).ofLp) i
  have ha : ∀ j, j ≠ k → j ≠ m → a j = ⟪x, y⟫_ℝ := by
    intro j hj hj'
    dsimp only [a]
    simp only [Function.update_of_ne hj, Function.update_of_ne hj']
  have hb : ∀ j, j ≠ k → j ≠ m → b j = (x.ofLp ⨯₃ y.ofLp) i := by
    intro j hj hj'
    dsimp only [b]
    simp only [Function.update_of_ne hj, Function.update_of_ne hj']
  simpa only [a, b, Function.update_self, Function.update_of_ne hkm, Function.update_of_ne hkm.symm]
    using weighted_prod_two hkm a b _ _ ha hb

end FatSingularSets.ConePairing
