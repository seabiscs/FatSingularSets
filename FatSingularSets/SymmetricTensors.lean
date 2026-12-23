module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Coordinate tensors and the action on a single tensor factor

This file formalizes the symmetric tensor subsection in §2 of De Filippis–Kristensen–
Mingione, *Fat singular sets of minima of uniformly convex integrals*.
The positions may be any finite type; the paper uses `Fin ℓ`.
-/

namespace FatSingularSets

open scoped BigOperators Matrix InnerProductSpace

/-- An array with one index in `Fin 3` for each tensor position, with Euclidean norm. -/
abbrev Tensor3 (ι : Type*) := EuclideanSpace ℝ (ι → Fin 3)

namespace Tensor3

variable {ι : Type*} [Fintype ι]

/-- The tensor product of a family of vectors, expressed through its coordinates. -/
noncomputable def pure (x : ι → EuclideanSpace ℝ (Fin 3)) : Tensor3 ι :=
  WithLp.toLp 2 fun i => ∏ k, x k (i k)

@[simp] theorem pure_apply (x : ι → EuclideanSpace ℝ (Fin 3)) (i : ι → Fin 3) :
    pure x i = ∏ k, x k (i k) :=
  rfl

variable [DecidableEq ι] in
/-- The inner product of tensor products is the product of the factor inner products,
as in (prodten). -/
theorem inner_pure (x y : ι → EuclideanSpace ℝ (Fin 3)) :
    ⟪pure x, pure y⟫_ℝ = ∏ k, ⟪x k, y k⟫_ℝ := by
  simp only [PiLp.inner_apply, pure_apply, RCLike.inner_apply', conj_trivial]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun _ _ => (Finset.prod_mul_distrib ..).symm)

/-- The tensor power of a vector with one copy per tensor position. -/
noncomputable def power (x : EuclideanSpace ℝ (Fin 3)) : Tensor3 ι :=
  pure (fun _ : ι => x)

variable [DecidableEq ι] in
@[simp] theorem inner_power (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪(power x : Tensor3 ι), power y⟫_ℝ = ⟪x, y⟫_ℝ ^ Fintype.card ι := by
  rw [power, power, inner_pure, Finset.prod_const, Finset.card_univ]

/-- The symmetric tensors are the arrays invariant under permutations of their positions. -/
def symmetric : Submodule ℝ (Tensor3 ι) where
  carrier := {T | ∀ (σ : Equiv.Perm ι) (i : ι → Fin 3), T (i ∘ σ) = T i}
  zero_mem' := fun _ _ => rfl
  add_mem' {T S} hT hS := by
    intro σ i
    change T (i ∘ σ) + S (i ∘ σ) = T i + S i
    rw [hT σ i, hS σ i]
  smul_mem' r T hT := by
    intro σ i
    change r * T (i ∘ σ) = r * T i
    rw [hT σ i]

omit [Fintype ι] in
@[simp] theorem mem_symmetric {T : Tensor3 ι} :
    T ∈ symmetric ↔ ∀ (σ : Equiv.Perm ι) (i : ι → Fin 3), T (i ∘ σ) = T i :=
  Iff.rfl

theorem power_mem_symmetric (x : EuclideanSpace ℝ (Fin 3)) :
    (power x : Tensor3 ι) ∈ symmetric := by
  intro σ i
  exact Equiv.prod_comp σ (fun j => x (i j))

variable [DecidableEq ι]

/-- The fiber of an array when one coordinate is allowed to vary. -/
noncomputable def fiber (T : Tensor3 ι) (k : ι) (i : ι → Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => T (Function.update i k j)

omit [Fintype ι] in
@[simp] theorem fiber_apply (T : Tensor3 ι) (k : ι) (i : ι → Fin 3) (j : Fin 3) :
    fiber T k i j = T (Function.update i k j) :=
  rfl

/-- Acting by a linear map on the (k)-th tensor factor. -/
noncomputable def slotMap (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (k : ι) : Tensor3 ι →ₗ[ℝ] Tensor3 ι where
  toFun T := WithLp.toLp 2 fun i => A (fiber T k i) (i k)
  map_add' T S := by
    ext i
    have h : fiber (T + S) k i = fiber T k i + fiber S k i := by
      ext j
      rfl
    change A (fiber (T + S) k i) (i k) =
      A (fiber T k i) (i k) + A (fiber S k i) (i k)
    rw [h, map_add]
    rfl
  map_smul' c T := by
    ext i
    have h : fiber (c • T) k i = c • fiber T k i := by
      ext j
      rfl
    change A (fiber (c • T) k i) (i k) = c * A (fiber T k i) (i k)
    rw [h, map_smul]
    rfl

omit [Fintype ι] in
@[simp] theorem slotMap_apply
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (k : ι) (T : Tensor3 ι) (i : ι → Fin 3) :
    slotMap A k T i = A (fiber T k i) (i k) :=
  rfl

/-- The sum of the actions on all individual tensor factors. -/
noncomputable def lift (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Tensor3 ι →ₗ[ℝ] Tensor3 ι :=
  ∑ k, slotMap A k

theorem lift_apply
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (T : Tensor3 ι) (i : ι → Fin 3) :
    lift A T i = ∑ k, A (fiber T k i) (i k) := by
  simp only [lift, LinearMap.sum_apply]
  change PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : ι → Fin 3 => ℝ) i (∑ k, slotMap A k T) = _
  rw [map_sum]
  rfl

omit [Fintype ι] in
theorem fiber_slotMap
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (k : ι) (T : Tensor3 ι) (i : ι → Fin 3) :
    fiber (slotMap A k T) k i = A (fiber T k i) := by
  ext j
  have h : fiber T k (Function.update i k j) = fiber T k i := by
    apply PiLp.ext
    intro l
    simp only [fiber_apply, Function.update_idem]
  rw [fiber_apply, slotMap_apply, Function.update_self, h]

private theorem fiber_pure (x : ι → EuclideanSpace ℝ (Fin 3)) (k : ι)
    (i : ι → Fin 3) :
    fiber (pure x) k i = (∏ l ∈ {k}ᶜ, x l (i l)) • x k := by
  ext j
  simp only [fiber_apply, pure_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Fintype.prod_eq_prod_compl_mul k, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro l hl
  have hne : l ≠ k := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hl
  rw [Function.update_of_ne hne]

/-- On a pure tensor, acting on a single position replaces the vector at that position. -/
theorem slotMap_pure
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (k : ι) (x : ι → EuclideanSpace ℝ (Fin 3)) :
    slotMap A k (pure x) = pure (Function.update x k (A (x k))) := by
  ext i
  rw [slotMap_apply, fiber_pure, map_smul, PiLp.smul_apply, smul_eq_mul, pure_apply,
    Fintype.prod_eq_prod_compl_mul k, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro l hl
  have hne : l ≠ k := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hl
  rw [Function.update_of_ne hne]

omit [Fintype ι] in
private theorem update_comp_perm (i : ι → Fin 3) (σ : Equiv.Perm ι) (k : ι) (j : Fin 3) :
    Function.update (i ∘ σ) k j = Function.update i (σ k) j ∘ σ := by
  funext l
  obtain rfl | h := eq_or_ne l k
  · simp only [Function.comp_apply, Function.update_self]
  · simp only [Function.comp_apply, Function.update_of_ne h,
      Function.update_of_ne (fun he => h (σ.injective he))]

/-- The sum of the actions on the positions preserves the symmetric subspace. -/
theorem lift_mem_symmetric
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {T : Tensor3 ι} (hT : T ∈ symmetric) : lift A T ∈ symmetric := by
  intro σ i
  have hf (k : ι) : fiber T k (i ∘ σ) = fiber T (σ k) i := by
    ext j
    rw [fiber_apply, fiber_apply, update_comp_perm, hT σ]
  simp only [lift_apply, hf, Function.comp_apply]
  exact Equiv.sum_comp σ (fun k => A (fiber T k i) (i k))

/-- The restriction to the symmetric subspace of the sum of the factor actions. -/
noncomputable def symmetricLift
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (symmetric : Submodule ℝ (Tensor3 ι)) →ₗ[ℝ] (symmetric : Submodule ℝ (Tensor3 ι)) :=
  LinearMap.codRestrict symmetric ((lift A).domRestrict symmetric)
    (fun T => lift_mem_symmetric A T.property)

@[simp] theorem coe_symmetricLift
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (T : (symmetric : Submodule ℝ (Tensor3 ι))) :
    (symmetricLift A T : Tensor3 ι) = lift A T :=
  rfl

private def join (k : ι) (i : {l // l ≠ k} → Fin 3) (j : Fin 3) : ι → Fin 3 :=
  (Equiv.funSplitAt k (Fin 3)).symm (j, i)

omit [Fintype ι] in
private theorem update_join (k : ι) (i : {l // l ≠ k} → Fin 3) (j l : Fin 3) :
    Function.update (join k i j) k l = join k i l := by
  funext u
  obtain rfl | h := eq_or_ne u k
  · simp only [Function.update_self, join, Equiv.funSplitAt_symm_apply, dite_true]
  · simp only [Function.update_of_ne h, join, Equiv.funSplitAt_symm_apply, dite_eq_right h]

private theorem sum_eq_sum_join (k : ι) (f : (ι → Fin 3) → ℝ) :
    ∑ i, f i = ∑ i : {l // l ≠ k} → Fin 3, ∑ j : Fin 3, f (join k i j) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Equiv.funSplitAt k (Fin 3)).symm f).symm

private theorem inner_eq_sum_fiber (k : ι) (T S : Tensor3 ι) :
    ⟪T, S⟫_ℝ = ∑ i : {l // l ≠ k} → Fin 3,
      ⟪fiber T k (join k i 0), fiber S k (join k i 0)⟫_ℝ := by
  rw [PiLp.inner_apply, sum_eq_sum_join k]
  exact Finset.sum_congr rfl
    (fun _ _ => by simp only [PiLp.inner_apply, fiber_apply, update_join])

/-- A skew linear map induces a skew action on any one tensor factor. -/
theorem slotMap_skew
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ) (k : ι) (T S : Tensor3 ι) :
    ⟪slotMap A k T, S⟫_ℝ = -⟪T, slotMap A k S⟫_ℝ := by
  rw [inner_eq_sum_fiber k (slotMap A k T) S, inner_eq_sum_fiber k T (slotMap A k S)]
  simp only [fiber_slotMap, hA, Finset.sum_neg_distrib]

/-- An upper bound for the norm of the action on a single factor follows by summing
the squared estimates on fibers. -/
theorem slotMap_norm_le
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖) (k : ι) (T : Tensor3 ι) :
    ‖slotMap A k T‖ ≤ C * ‖T‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq,
    inner_eq_sum_fiber k (slotMap A k T) (slotMap A k T), inner_eq_sum_fiber k T T,
    Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  simp only [fiber_slotMap, real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA _) 2

/-- The sum of factor actions is skew if the original map is skew. -/
theorem lift_skew
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ) (T S : Tensor3 ι) :
    ⟪lift A T, S⟫_ℝ = -⟪T, lift A S⟫_ℝ := by
  simp only [lift, LinearMap.sum_apply, sum_inner, inner_sum, slotMap_skew A hA,
    Finset.sum_neg_distrib]

/-- If the original map has norm bounded by `C`, the lift has norm bounded by the
number of positions times `C`. -/
theorem lift_norm_le
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖) (T : Tensor3 ι) :
    ‖lift A T‖ ≤ (Fintype.card ι : ℝ) * C * ‖T‖ := by
  simp only [lift, LinearMap.sum_apply, mul_assoc]
  calc
    ‖∑ k, slotMap A k T‖ ≤ ∑ _k : ι, C * ‖T‖ :=
      norm_sum_le_of_le _ (fun k _ => slotMap_norm_le A hC hA k T)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The action paired with two tensor powers is obtained by replacing one factor
in the inner-product identity (prodten). -/
theorem lift_inner_power
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪lift A (power x : Tensor3 ι), power y⟫_ℝ =
      (Fintype.card ι : ℝ) * (⟪x, y⟫_ℝ ^ (Fintype.card ι - 1) * ⟪A x, y⟫_ℝ) := by
  have h (k : ι) :
      ⟪slotMap A k (power x), power y⟫_ℝ = ⟪x, y⟫_ℝ ^ (Fintype.card ι - 1) * ⟪A x, y⟫_ℝ := by
    rw [power, power, slotMap_pure, inner_pure, Fintype.prod_eq_prod_compl_mul k,
      Function.update_self]
    congr 1
    calc
      _ = ∏ _l ∈ {k}ᶜ, ⟪x, y⟫_ℝ := by
        refine Finset.prod_congr rfl ?_
        intro l hl
        have hne : l ≠ k := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hl
        rw [Function.update_of_ne hne]
      _ = _ := by rw [Finset.prod_const, Finset.card_compl, Finset.card_singleton]
  simp only [lift, LinearMap.sum_apply, sum_inner, h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- The linear map (z \mapsto e_i 	imes z) on Euclidean three-space. -/
noncomputable def crossBasis (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  e.symm.toLinearMap ∘ₗ crossProduct (EuclideanSpace.single i (1 : ℝ)).ofLp ∘ₗ e.toLinearMap

omit [Fintype ι] [DecidableEq ι] in
private theorem inner_eq_dot (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, dotProduct]

/-- Scalar triple product for the cross product with a basis vector. -/
theorem crossBasis_inner (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossBasis i x, y⟫_ℝ = (x.ofLp ⨯₃ y.ofLp) i := by
  rw [inner_eq_dot]
  change ((EuclideanSpace.single i (1 : ℝ)).ofLp ⨯₃ x.ofLp) ⬝ᵥ y.ofLp = _
  rw [dotProduct_comm, triple_product_permutation]
  simp only [dotProduct, PiLp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem crossBasis_skew (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossBasis i x, y⟫_ℝ = -⟪x, crossBasis i y⟫_ℝ := by
  rw [real_inner_comm (crossBasis i y) x, crossBasis_inner, crossBasis_inner]
  exact (neg_eq_iff_eq_neg.mp (congrFun (cross_anticomm x.ofLp y.ofLp) i))

theorem crossBasis_norm_le (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖crossBasis i x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
  change ((EuclideanSpace.single i (1 : ℝ)).ofLp ⨯₃ x.ofLp) ⬝ᵥ
    ((EuclideanSpace.single i (1 : ℝ)).ofLp ⨯₃ x.ofLp) ≤ x.ofLp ⬝ᵥ x.ofLp
  rw [cross_dot_cross]
  have h (y : EuclideanSpace ℝ (Fin 3)) :
      (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ y.ofLp = y i := by
    simp only [dotProduct, PiLp.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

  rw [h, PiLp.single_apply, ite_eq_left rfl, one_mul, h,
    dotProduct_comm x.ofLp (EuclideanSpace.single i (1 : ℝ)).ofLp, h]
  exact sub_le_self _ (mul_self_nonneg _)

/-- The map (J_i) of (defJ) is the lift of the axial cross product to symmetric tensors. -/
noncomputable def crossLift (i : Fin 3) :
    (symmetric : Submodule ℝ (Tensor3 ι)) →ₗ[ℝ] (symmetric : Submodule ℝ (Tensor3 ι)) :=
  symmetricLift (crossBasis i)

/-- The skew-symmetry in (propJ). -/
theorem crossLift_skew (i : Fin 3) (T S : (symmetric : Submodule ℝ (Tensor3 ι))) :
    ⟪crossLift i T, S⟫_ℝ = -⟪T, crossLift i S⟫_ℝ := by
  change ⟪lift (crossBasis i) (T : Tensor3 ι), (S : Tensor3 ι)⟫_ℝ =
    -⟪(T : Tensor3 ι), lift (crossBasis i) (S : Tensor3 ι)⟫_ℝ
  exact lift_skew (crossBasis i) (crossBasis_skew i) (T : Tensor3 ι) (S : Tensor3 ι)

/-- The norm bound in (propJ). -/
theorem crossLift_norm_le (i : Fin 3) (T : (symmetric : Submodule ℝ (Tensor3 ι))) :
    ‖crossLift i T‖ ≤ (Fintype.card ι : ℝ) * ‖T‖ := by
  change ‖lift (crossBasis i) (T : Tensor3 ι)‖ ≤ (Fintype.card ι : ℝ) * ‖(T : Tensor3 ι)‖
  simpa only [mul_one] using lift_norm_le (crossBasis i) zero_le_one
    (fun x => (crossBasis_norm_le i x).trans_eq (one_mul _).symm) (T : Tensor3 ι)

/-- The diagonal pairing formula in (propJ). -/
theorem crossLift_inner_power (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossLift i (⟨power x, power_mem_symmetric x⟩ :
      (symmetric : Submodule ℝ (Tensor3 ι))),
      (⟨power y, power_mem_symmetric y⟩ : (symmetric : Submodule ℝ (Tensor3 ι)))⟫_ℝ =
        (Fintype.card ι : ℝ) * ⟪x, y⟫_ℝ ^ (Fintype.card ι - 1) *
          (x.ofLp ⨯₃ y.ofLp) i := by
  change ⟪lift (crossBasis i) (power x : Tensor3 ι), power y⟫_ℝ = _
  rw [lift_inner_power, crossBasis_inner, mul_assoc]

def symCode {n : ℕ} (f : Fin n → Fin 3) : Sym (Fin 3) n :=
  Sym.ofVector (List.Vector.ofFn f)

theorem symCode_surj (n : ℕ) : Function.Surjective (@symCode n) := by
  intro s
  obtain ⟨l, hl⟩ := Quotient.exists_rep s.1
  have hn : l.length = n := by
    have hc := s.property
    rw [← hl] at hc
    exact hc
  let v : List.Vector (Fin 3) n := ⟨l, hn⟩
  refine ⟨v.get, ?_⟩
  rw [symCode, List.Vector.ofFn_get]
  exact Subtype.ext hl

theorem symCode_comp_perm {n : ℕ} (f : Fin n → Fin 3) (σ : Equiv.Perm (Fin n)) :
    symCode (f ∘ σ) = symCode f := by
  apply Subtype.ext
  change ((List.Vector.ofFn (f ∘ σ)).toList : Multiset (Fin 3)) =
    ((List.Vector.ofFn f).toList : Multiset (Fin 3))
  rw [List.Vector.toList_ofFn, List.Vector.toList_ofFn]
  exact Quotient.sound (Equiv.Perm.ofFn_comp_perm σ f)

private theorem card_coord_fiber {n : ℕ} (f : Fin n → Fin 3) (j : Fin 3) :
    Fintype.card {k // f k = j} = (symCode f).1.count j := by
  rw [Fintype.card_subtype]
  change _ = ((List.Vector.ofFn f).toList : Multiset (Fin 3)).count j
  rw [Multiset.coe_count]
  simpa only [List.Vector.get_ofFn] using
    Fin.card_filter_univ_eq_vector_get_eq_count j (List.Vector.ofFn f)

private theorem exists_perm_of_symCode_eq {n : ℕ} {f g : Fin n → Fin 3}
    (h : symCode f = symCode g) : ∃ σ : Equiv.Perm (Fin n), g ∘ σ = f := by
  let ef (j : Fin 3) : {k // f k = j} ≃ {k // g k = j} :=
    Fintype.equivOfCardEq (by rw [card_coord_fiber f j, card_coord_fiber g j, h])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, ?_⟩
  funext k
  exact (ef (f k) ⟨k, rfl⟩).property

/-- Symmetric array entries are parametrized by the multisets of coordinate indices. -/
noncomputable def symmetricEquivMultiset (n : ℕ) :
    (symmetric : Submodule ℝ (Tensor3 (Fin n))) ≃ₗ[ℝ] (Sym (Fin 3) n → ℝ) where
  toFun T s := (T : Tensor3 (Fin n)) (Function.surjInv (symCode_surj n) s)
  invFun x := ⟨WithLp.toLp 2 (x ∘ symCode), fun σ f =>
    congrArg x (symCode_comp_perm f σ)⟩
  left_inv T := by
    apply Subtype.ext
    apply PiLp.ext
    intro f
    change (T : Tensor3 (Fin n)) (Function.surjInv (symCode_surj n) (symCode f)) = (T : Tensor3 (Fin n)) f
    obtain ⟨σ, hσ⟩ := exists_perm_of_symCode_eq
      (Function.surjInv_eq (symCode_surj n) (symCode f))
    calc
      _ = (T : Tensor3 (Fin n)) (f ∘ σ) :=
        congrArg (fun g => (T : Tensor3 (Fin n)) g) hσ.symm
      _ = _ := T.property σ f
  right_inv x := by
    funext s
    exact congrArg x (Function.surjInv_eq (symCode_surj n) s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension of the symmetric tensor space, as in (dimsl). -/
theorem finrank_symmetric (n : ℕ) :
    Module.finrank ℝ (symmetric : Submodule ℝ (Tensor3 (Fin n))) = (n + 2).choose 2 := by
  rw [(symmetricEquivMultiset n).finrank_eq, Module.finrank_pi, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show 3 + n - 1 = n + 2 by omega]
  exact Nat.choose_symm_add (a := n) (b := 2)

end Tensor3

end FatSingularSets
