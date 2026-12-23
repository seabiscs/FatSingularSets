module

public import FatSingularSets.SymmetricTensors
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The model singularity and its derivative

The map `g` in (defg) of De Filippis–Kristensen–Mingione, *Fat singular sets
of minima of uniformly convex integrals*.
-/

namespace FatSingularSets.ModelMap

open scoped BigOperators InnerProductSpace Topology

abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

abbrev Sym3 (l : ℕ) := (Tensor3.symmetric : Submodule ℝ (Tensor3 (Fin l)))

/-- The tensor power in the symmetric tensor space. -/
noncomputable def tensorPower (l : ℕ) (x : Vec3) : Sym3 l :=
  ⟨Tensor3.power x, Tensor3.power_mem_symmetric x⟩

/-- The map in (defg), with homogeneity exponent `β` and tensor order `l`. -/
noncomputable def g (l : ℕ) (β : ℝ) (x : Vec3) : Sym3 l :=
  if x = 0 then 0 else ‖x‖ ^ (β - (l : ℝ)) • tensorPower l x

@[simp] theorem g_zero (l : ℕ) (β : ℝ) : g l β 0 = 0 := by
  rw [g, ite_eq_left rfl]

noncomputable def ofCoords (l : ℕ) :
    ((Fin l → Fin 3) → ℝ) ≃L[ℝ] Tensor3 (Fin l) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l → Fin 3 => ℝ)).symm

/-- The derivative of the ambient tensor power, given by summing the products with
one vector coordinate replaced by the corresponding coordinate of the increment. -/
noncomputable def tensorPowerDerivative (l : ℕ) (x : Vec3) : Vec3 →L[ℝ] Tensor3 (Fin l) :=
  (ofCoords l).toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i =>
    ∑ k : Fin l, (∏ j ∈ Finset.univ.erase k, x (i j)) • PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (i k))

theorem tensorPowerDerivative_apply (l : ℕ) (x v : Vec3) (i : Fin l → Fin 3) :
    tensorPowerDerivative l x v i =
      ∑ k : Fin l, (∏ j ∈ Finset.univ.erase k, x (i j)) * v (i k) := by
  change (ContinuousLinearMap.pi (fun i : Fin l → Fin 3 =>
    ∑ k : Fin l, (∏ j ∈ Finset.univ.erase k, x (i j)) • PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (i k)) v) i = _
  simp only [ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, smul_eq_mul, PiLp.proj_apply]

theorem tensorPower_hasFDerivAt (l : ℕ) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => (Tensor3.power y : Tensor3 (Fin l)))
      (tensorPowerDerivative l x) x := by
  have h (i : Fin l → Fin 3) :
      HasFDerivAt (fun y : Vec3 => ∏ k, y (i k))
        (∑ k : Fin l, (∏ j ∈ Finset.univ.erase k, x (i j)) • PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (i k)) x := by
    exact HasFDerivAt.finsetProd (u := Finset.univ)
      (g := fun k y => y (i k)) (g' := fun k => PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (i k))
      (fun k _ => (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (i k)).hasFDerivAt)
  exact (ofCoords l).toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.2 h)

/-- The differential of a real power of the norm away from zero. -/
theorem norm_rpow_hasFDerivAt (p : ℝ) {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec3 => ‖y‖ ^ p)
      ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  have hn := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := p / 2)
    (Or.inl (pow_ne_zero 2 hn.ne'))
  have hfun (y : Vec3) : (‖y‖ ^ (2 : ℕ)) ^ (p / 2) = ‖y‖ ^ p := by
    rw [← Real.rpow_natCast_mul (norm_nonneg y), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hfun y).symm)).congr_fderiv ?_
  rw [← Real.rpow_natCast_mul hn.le,
    show ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 by push_cast; ring]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num only [Nat.cast_ofNat]
  congr 1
  ring

/-- The Fréchet derivative in ambient tensor coordinates. -/
noncomputable def gDerivative (l : ℕ) (β : ℝ) (x : Vec3) : Vec3 →L[ℝ] Tensor3 (Fin l) :=
  ‖x‖ ^ (β - (l : ℝ)) • tensorPowerDerivative l x +
    (((β - (l : ℝ)) * ‖x‖ ^ (β - (l : ℝ) - 2)) •
      innerSL ℝ x).smulRight (Tensor3.power x)

/-- Differentiation of (defg) away from the zero of the model map. -/
theorem coe_g_hasFDerivAt (l : ℕ) (β : ℝ) {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec3 => (g l β y : Tensor3 (Fin l))) (gDerivative l β x) x := by
  refine ((norm_rpow_hasFDerivAt (β - (l : ℝ)) hx).smul
    (tensorPower_hasFDerivAt l x)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [g, ite_eq_right hy]
  rfl

theorem g_hasFDerivAt (l : ℕ) (β : ℝ) {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (g l β)
      ((Tensor3.symmetric : Submodule ℝ (Tensor3 (Fin l))).orthogonalProjectionOnto.comp
        (gDerivative l β x)) x := by
  let P := (Tensor3.symmetric : Submodule ℝ (Tensor3 (Fin l))).orthogonalProjectionOnto
  refine (P.hasFDerivAt.comp x (coe_g_hasFDerivAt l β hx)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall (fun y =>
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (g l β y)).symm)

/-- The values of the derivative in the symmetric subspace agree with the
ambient derivative after inclusion. -/
theorem coe_fderiv_g_apply (l : ℕ) (β : ℝ) {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    (fderiv ℝ (g l β) x v : Tensor3 (Fin l)) = gDerivative l β x v := by
  let I := (Tensor3.symmetric : Submodule ℝ (Tensor3 (Fin l))).subtypeL
  have h : HasFDerivAt (fun y : Vec3 => (g l β y : Tensor3 (Fin l))) _ x :=
    I.hasFDerivAt.comp x (g_hasFDerivAt l β hx)
  have heq := h.fderiv.symm.trans (coe_g_hasFDerivAt l β hx).fderiv
  rw [(g_hasFDerivAt l β hx).fderiv]
  exact congrArg (fun L : Vec3 →L[ℝ] Tensor3 (Fin l) => L v) heq

/-- The directional derivative written in the coordinates of the tensor. -/
theorem gDerivative_apply (l : ℕ) (β : ℝ) (x v : Vec3) (i : Fin l → Fin 3) :
    gDerivative l β x v i =
      (β - (l : ℝ)) * ‖x‖ ^ (β - (l : ℝ) - 2) * ⟪x, v⟫_ℝ *
        (Tensor3.power x : Tensor3 (Fin l)) i +
      ‖x‖ ^ (β - (l : ℝ)) *
        ∑ k : Fin l, (∏ j ∈ Finset.univ.erase k, x (i j)) * v (i k) := by
  simp only [gDerivative, add_apply, PiLp.add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.smul_apply,
    innerSL_apply_apply, smul_eq_mul, tensorPowerDerivative_apply, add_comm]

theorem contDiff_tensorPower (l : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (tensorPower l) := by
  let P := (Tensor3.symmetric : Submodule ℝ (Tensor3 (Fin l))).orthogonalProjectionOnto
  have h : ContDiff ℝ n (fun x : Vec3 => (Tensor3.power x : Tensor3 (Fin l))) := by
    refine contDiff_piLp' 2 (fun i => ?_)
    change ContDiff ℝ n (fun x : Vec3 => ∏ k, x (i k))
    exact contDiff_prod (fun k _ => (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (i k)).contDiff)
  have heq : (fun x : Vec3 => P (Tensor3.power x)) = tensorPower l := by
    funext x
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (tensorPower l x)
  rw [← heq]
  exact P.contDiff.comp h

/-- Smoothness away from the zero of the model map. -/
theorem contDiffOn_g (l : ℕ) (β : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (g l β) ({0}ᶜ : Set Vec3) := by
  have hr : ContDiffOn ℝ n (fun x : Vec3 => ‖x‖ ^ (β - (l : ℝ))) ({0}ᶜ : Set Vec3) :=
    (contDiffOn_id.norm ℝ (fun _ hx => hx)).rpow_const_of_ne (fun _ hx => norm_ne_zero_iff.mpr hx)
  refine (hr.smul (contDiff_tensorPower l).contDiffOn).congr ?_
  intro x hx
  change x ≠ 0 at hx
  rw [g, ite_eq_right hx]
  rfl

/-- The norm of the tensor power is the corresponding power of the vector norm. -/
theorem norm_tensorPower (l : ℕ) (x : Vec3) : ‖tensorPower l x‖ = ‖x‖ ^ l := by
  change ‖(Tensor3.power x : Tensor3 (Fin l))‖ = ‖x‖ ^ l
  have heq : ‖(Tensor3.power x : Tensor3 (Fin l))‖ ^ 2 = (‖x‖ ^ l) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Tensor3.inner_power, Fintype.card_fin,
      real_inner_self_eq_norm_sq, ← pow_mul, Nat.mul_comm 2 l, pow_mul]
  have h1 := sq_le_sq₀ (norm_nonneg (Tensor3.power x : Tensor3 (Fin l)))
    (pow_nonneg (norm_nonneg x) l)
  have h2 := sq_le_sq₀ (pow_nonneg (norm_nonneg x) l)
    (norm_nonneg (Tensor3.power x : Tensor3 (Fin l)))
  exact le_antisymm (h1.mp heq.le) (h2.mp heq.ge)

/-- The norm identity in the paragraph following (defg). -/
theorem norm_g (l : ℕ) {β : ℝ} (hβ : 0 < β) (x : Vec3) : ‖g l β x‖ = ‖x‖ ^ β := by
  by_cases hx : x = 0
  · subst x
    rw [g_zero, norm_zero, norm_zero, Real.zero_rpow hβ.ne']
  · have hn := norm_pos_iff.mpr hx
    rw [g, ite_eq_right hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn.le _),
      norm_tensorPower, ← Real.rpow_natCast ‖x‖ l, ← Real.rpow_add hn]
    congr 1
    ring

theorem tensorPower_smul (l : ℕ) (r : ℝ) (x : Vec3) :
    tensorPower l (r • x) = r ^ l • tensorPower l x := by
  apply Subtype.ext
  ext i
  simp only [tensorPower, Tensor3.power, Tensor3.pure_apply, Submodule.coe_smul_of_tower,
    PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Positive homogeneity of the model map, including the zero scale. -/
theorem g_smul (l : ℕ) {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 0 ≤ r) (x : Vec3) :
    g l β (r • x) = r ^ β • g l β x := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_smul, g_zero, Real.zero_rpow hβ.ne', zero_smul]
  by_cases hx : x = 0
  · rw [hx, smul_zero, g_zero, smul_zero]
  · have hn := norm_pos_iff.mpr hx
    rw [g, ite_eq_right (smul_ne_zero hr.ne' hx), g, ite_eq_right hx, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, Real.mul_rpow hr.le hn.le, tensorPower_smul, smul_smul, smul_smul,
      ← Real.rpow_natCast r l]
    congr 1
    rw [mul_right_comm, ← Real.rpow_add hr, sub_add_cancel]

/-- The tensor order is even in (ellchoice), so the model map is even. -/
theorem g_even {l : ℕ} (he : Even l) (β : ℝ) : Function.Even (g l β) := by
  intro x
  by_cases hx : x = 0
  · simp only [hx, neg_zero]
  · rw [g, ite_eq_right (neg_ne_zero.mpr hx), g, ite_eq_right hx, norm_neg, ← neg_one_smul ℝ x,
      tensorPower_smul, he.neg_pow, one_pow, one_smul]

/-- The derivative of the model map is positively homogeneous of degree `β - 1`. -/
theorem fderiv_g_smul_apply (l : ℕ) {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 0 < r)
    {x : Vec3} (hx : x ≠ 0) (v : Vec3) :
    fderiv ℝ (g l β) (r • x) v = r ^ (β - 1) • fderiv ℝ (g l β) x v := by
  let L : Vec3 →L[ℝ] Vec3 := r • ContinuousLinearMap.id ℝ Vec3
  have hd := (g_hasFDerivAt l β hx).differentiableAt.hasFDerivAt
  have hdr := (g_hasFDerivAt l β (smul_ne_zero hr.ne' hx)).differentiableAt.hasFDerivAt
  have hl : HasFDerivAt (fun y : Vec3 => g l β (r • y))
      ((fderiv ℝ (g l β) (r • x)).comp L) x :=
    hdr.comp x L.hasFDerivAt
  have hh : HasFDerivAt (fun y : Vec3 => g l β (r • y))
      (r ^ β • fderiv ℝ (g l β) x) x := by
    refine (hd.const_smul (r ^ β)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall (fun y => g_smul l hβ hr.le y)
  have he := congrArg (fun D : Vec3 →L[ℝ] Sym3 l => D v) (hl.fderiv.symm.trans hh.fderiv)
  change fderiv ℝ (g l β) (r • x) (r • v) = r ^ β • fderiv ℝ (g l β) x v at he
  rw [map_smul] at he
  have he' := congrArg (fun u : Sym3 l => r⁻¹ • u) he
  simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at he'
  rwa [← Real.rpow_neg_one r, ← Real.rpow_add hr, show (-1 : ℝ) + β = β - 1 by ring] at he'

/-- The derivative as its three columns with the Euclidean product norm. -/
noncomputable def gradient (l : ℕ) (β : ℝ) (x : Vec3) : PiLp 2 (fun _ : Fin 3 => Sym3 l) :=
  WithLp.toLp 2 fun j => fderiv ℝ (g l β) x (EuclideanSpace.single j (1 : ℝ))

theorem gradient_smul (l : ℕ) {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 0 < r)
    {x : Vec3} (hx : x ≠ 0) :
    gradient l β (r • x) = r ^ (β - 1) • gradient l β x := by
  apply PiLp.ext
  intro j
  exact fderiv_g_smul_apply l hβ hr hx _

/-- The model gradient as a positively homogeneous function of the gauge variable. -/
noncomputable def H (l : ℕ) (β : ℝ) (p : Vec3) : PiLp 2 (fun _ : Fin 3 => Sym3 l) :=
  if p = 0 then 0 else ‖p‖ • gradient l β (‖p‖⁻¹ • p)

@[simp] theorem H_zero (l : ℕ) (β : ℝ) : H l β 0 = 0 := by
  rw [H, ite_eq_left rfl]

private theorem normalized_smul {r : ℝ} (hr : 0 < r) (p : Vec3) :
    ‖r • p‖⁻¹ • (r • p) = ‖p‖⁻¹ • p := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

/-- The first equality in the second item of Lemma 3.1. -/
theorem H_smul (l : ℕ) (β : ℝ) {r : ℝ} (hr : 0 ≤ r) (p : Vec3) :
    H l β (r • p) = r • H l β p := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_smul, H_zero, zero_smul]
  by_cases hp : p = 0
  · rw [hp, smul_zero, H_zero, smul_zero]
  · rw [H, ite_eq_right (smul_ne_zero hr.ne' hp), H, ite_eq_right hp, normalized_smul hr,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]

/-- The relation between the model gradient and the gauge variable in Lemma 3.1. -/
theorem gradient_eq_H_gauge (l : ℕ) {γ : ℝ} (hγ : γ < 1 / 2)
    {x : Vec3} (hx : x ≠ 0) :
    gradient l (1 - γ) x = H l (1 - γ) (‖x‖ ^ (-1 - γ) • x) := by
  have hn := norm_pos_iff.mpr hx
  have hr := Real.rpow_pos_of_pos hn (-1 - γ)
  have hβ : 0 < 1 - γ := by linarith only [hγ]
  rw [H, ite_eq_right (smul_ne_zero hr.ne' hx), normalized_smul hr,
    gradient_smul l hβ (inv_pos.mpr hn) hx, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    smul_smul, Real.inv_rpow hn.le, show 1 - γ - 1 = -γ by ring]
  have hscale : ‖x‖ ^ (-1 - γ) * ‖x‖ = ‖x‖ ^ (-γ) := by
    calc
      _ = ‖x‖ ^ (-1 - γ) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hn]
        congr 1
        ring
  rw [hscale, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn _).ne', one_smul]

private noncomputable def replacedFactor {l : ℕ} (x v : Vec3) (k : Fin l) :
    Tensor3 (Fin l) :=
  Tensor3.pure (Function.update (fun _ : Fin l => x) k v)

private theorem tensorPowerDerivative_eq_sum (l : ℕ) (x v : Vec3) :
    tensorPowerDerivative l x v = ∑ k : Fin l, replacedFactor x v k := by
  apply PiLp.ext
  intro i
  rw [tensorPowerDerivative_apply]
  have h (k : Fin l) :
      replacedFactor x v k i = (∏ j ∈ Finset.univ.erase k, x (i j)) * v (i k) := by
    rw [replacedFactor, Tensor3.pure_apply, Fintype.prod_eq_prod_compl_mul k, Function.update_self]
    congr 1
    have hc : ({k}ᶜ : Finset (Fin l)) = Finset.univ.erase k := by
      ext j
      simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [hc]
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change _ = PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin l → Fin 3 => ℝ) i (∑ k, replacedFactor x v k)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun k _ => (h k).symm)

private theorem inner_replacedFactor_power {l : ℕ} {x v : Vec3} (hx : ‖x‖ = 1) (k : Fin l) :
    ⟪replacedFactor x v k, (Tensor3.power x : Tensor3 (Fin l))⟫_ℝ = ⟪x, v⟫_ℝ := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [replacedFactor, Tensor3.power, Tensor3.inner_pure, Fintype.prod_eq_prod_compl_mul k,
    Function.update_self]
  have h : ∏ j ∈ {k}ᶜ, ⟪Function.update (fun _ => x) k v j, x⟫_ℝ = 1 :=
    Finset.prod_eq_one (fun j hj => by
      rw [Function.update_of_ne (by simpa only [Finset.mem_compl, Finset.mem_singleton] using hj), hxx])
  rw [h, one_mul, real_inner_comm]

private theorem inner_replacedFactor {l : ℕ} {x v : Vec3} (hx : ‖x‖ = 1) (k m : Fin l) :
    ⟪replacedFactor x v k, replacedFactor x v m⟫_ℝ =
      if k = m then ‖v‖ ^ 2 else ⟪x, v⟫_ℝ ^ 2 := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rcases eq_or_ne k m with rfl | hkm
  · rw [ite_eq_left rfl, replacedFactor, Tensor3.inner_pure, Fintype.prod_eq_prod_compl_mul k,
      Function.update_self]
    have h : ∏ j ∈ {k}ᶜ,
        ⟪Function.update (fun _ => x) k v j, Function.update (fun _ => x) k v j⟫_ℝ = 1 :=
      Finset.prod_eq_one (fun j hj => by
        rw [Function.update_of_ne (by simpa only [Finset.mem_compl, Finset.mem_singleton] using hj),
          hxx])
    rw [h, one_mul, real_inner_self_eq_norm_sq]
  · have hm : m ∈ ({k}ᶜ : Finset (Fin l)) := by
      simpa only [Finset.mem_compl, Finset.mem_singleton] using hkm.symm
    rw [ite_eq_right hkm, replacedFactor, replacedFactor, Tensor3.inner_pure,
      Fintype.prod_eq_prod_compl_mul k, Function.update_self, Function.update_of_ne hkm,
      Finset.prod_eq_prod_sdiff_singleton_mul hm, Function.update_self, Function.update_of_ne hkm.symm]
    have h : ∏ j ∈ {k}ᶜ \ {m},
        ⟪Function.update (fun _ => x) k v j, Function.update (fun _ => x) m v j⟫_ℝ = 1 :=
      Finset.prod_eq_one (fun j hj => by
        have hne := Finset.mem_sdiff.mp hj
        have hjk : j ≠ k := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hne.1
        have hjm : j ≠ m := by simpa only [Finset.mem_singleton] using hne.2
        rw [Function.update_of_ne hjk, Function.update_of_ne hjm, hxx])
    rw [h, one_mul, real_inner_comm v x, sq]

/-- At a unit point, the squared norm of the directional derivative is the
sum of its radial and tangential contributions. -/
theorem norm_gDerivative_unit_sq {l : ℕ} (hl : 1 ≤ l) (β : ℝ)
    {x : Vec3} (hx : ‖x‖ = 1) (v : Vec3) :
    ‖gDerivative l β x v‖ ^ 2 = (β ^ 2 - (l : ℝ)) * ⟪x, v⟫_ℝ ^ 2 + (l : ℝ) * ‖v‖ ^ 2 := by
  let a := ⟪x, v⟫_ℝ
  let P : Tensor3 (Fin l) := Tensor3.power x
  let w : Tensor3 (Fin l) := ∑ k, replacedFactor x v k
  have hD : gDerivative l β x v = w + ((β - (l : ℝ)) * a) • P := by
    simp only [gDerivative, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hx,
      Real.one_rpow, one_smul, mul_one, innerSL_apply_apply, tensorPowerDerivative_eq_sum, w, a, P,
      smul_eq_mul]
  have hPP : ⟪P, P⟫_ℝ = 1 := by
    change ⟪(Tensor3.power x : Tensor3 (Fin l)), Tensor3.power x⟫_ℝ = 1
    rw [Tensor3.inner_power, real_inner_self_eq_norm_sq, hx, one_pow, one_pow]
  have hwP : ⟪w, P⟫_ℝ = (l : ℝ) * a := by
    simp only [w, P, sum_inner, inner_replacedFactor_power hx, a, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hPw : ⟪P, w⟫_ℝ = (l : ℝ) * a := by rw [← real_inner_comm, hwP]
  have hww : ⟪w, w⟫_ℝ = (l : ℝ) *
      (‖v‖ ^ 2 + ((l : ℝ) - 1) * a ^ 2) := by
    change ⟪(∑ k : Fin l, replacedFactor x v k), ∑ m : Fin l, replacedFactor x v m⟫_ℝ = _
    rw [sum_inner]
    have h1 (k : Fin l) : ⟪replacedFactor x v k, ∑ m, replacedFactor x v m⟫_ℝ =
        ‖v‖ ^ 2 + ((l : ℝ) - 1) * a ^ 2 := by
      rw [inner_sum, Fintype.sum_eq_add_sum_compl k]
      simp only [inner_replacedFactor hx, ite_true]
      have h : ∑ m ∈ {k}ᶜ, (if k = m then ‖v‖ ^ 2 else ⟪x, v⟫_ℝ ^ 2) =
          ∑ _m ∈ {k}ᶜ, a ^ 2 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hne : m ≠ k := by
          simpa only [Finset.mem_compl, Finset.mem_singleton] using hm
        rw [ite_eq_right hne.symm]
      rw [h, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
        Finset.card_singleton, Nat.cast_sub hl, Nat.cast_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← real_inner_self_eq_norm_sq, hD]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hww, hwP, hPw, hPP]
  change _ = (β ^ 2 - (l : ℝ)) * a ^ 2 + (l : ℝ) * ‖v‖ ^ 2
  ring

/-- The Hilbert–Schmidt norm identity at a unit point, (normg). -/
theorem norm_gradient_unit_sq {l : ℕ} (hl : 1 ≤ l) (β : ℝ)
    {x : Vec3} (hx : ‖x‖ = 1) :
    ‖gradient l β x‖ ^ 2 = β ^ 2 + 2 * (l : ℝ) := by
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑ j : Fin 3, ‖(fderiv ℝ (g l β) x (EuclideanSpace.single j (1 : ℝ)) :
    Tensor3 (Fin l))‖ ^ 2 = _
  simp only [coe_fderiv_g_apply l β hx₀, norm_gDerivative_unit_sq hl β hx,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.norm_single, norm_one,
    one_pow, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  norm_num only [Nat.cast_ofNat]
  ring

/-- The norm formula in the second item of Lemma 3.1. -/
theorem norm_H {l : ℕ} (hl : 1 ≤ l) (β : ℝ) (p : Vec3) :
    ‖H l β p‖ = Real.sqrt (β ^ 2 + 2 * (l : ℝ)) * ‖p‖ := by
  by_cases hp : p = 0
  · rw [hp, H_zero, norm_zero, norm_zero, mul_zero]
  · have hn := norm_pos_iff.mpr hp
    have hu : ‖‖p‖⁻¹ • p‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have hv := norm_gradient_unit_sq hl β hu
    rw [H, ite_eq_right hp, norm_smul, Real.norm_eq_abs, abs_of_pos hn,
      ← Real.sqrt_sq (norm_nonneg (gradient l β (‖p‖⁻¹ • p))), hv, mul_comm]

theorem contDiffOn_gradient (l : ℕ) (β : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (gradient l β) ({0}ᶜ : Set Vec3) := by
  have ho : IsOpen ({0}ᶜ : Set Vec3) := isClosed_singleton.isOpen_compl
  have hd : ContDiffOn ℝ n (fderiv ℝ (g l β)) ({0}ᶜ : Set Vec3) :=
    (contDiffOn_g l β (n := ⊤)).fderiv_of_isOpen ho le_top
  refine contDiffOn_piLp' 2 (fun j => ?_)
  exact hd.clm_apply contDiffOn_const

/-- Smoothness away from the zero of the gauge variable, as in Lemma 3.1. -/
theorem contDiffOn_H (l : ℕ) (β : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (H l β) ({0}ᶜ : Set Vec3) := by
  have hn : ContDiffOn ℝ n (fun x : Vec3 => ‖x‖) ({0}ᶜ : Set Vec3) :=
    contDiffOn_id.norm ℝ fun _ hx => hx
  have hi : ContDiffOn ℝ n (fun x : Vec3 => ‖x‖⁻¹ • x) ({0}ᶜ : Set Vec3) :=
    (hn.inv fun _ hx => norm_ne_zero_iff.mpr hx).smul contDiffOn_id
  have hm : Set.MapsTo (fun x : Vec3 => ‖x‖⁻¹ • x) ({0}ᶜ : Set Vec3) ({0}ᶜ : Set Vec3) :=
    fun _ hx => smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx
  refine (hn.smul ((contDiffOn_gradient l β).comp hi hm)).congr ?_
  intro x hx
  change x ≠ 0 at hx
  rw [H, ite_eq_right hx]
  rfl

private theorem differentiableAt_H (l : ℕ) (β : ℝ) {p : Vec3} (hp : p ≠ 0) :
    DifferentiableAt ℝ (H l β) p :=
  ((contDiffOn_H l β (n := 1)).differentiableOn_one p hp).differentiableAt
    (isClosed_singleton.isOpen_compl.mem_nhds hp)

/-- The derivative of the gauged gradient is homogeneous of degree zero off the origin. -/
theorem fderiv_H_smul (l : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r)
    {p : Vec3} (hp : p ≠ 0) :
    fderiv ℝ (H l β) (r • p) = fderiv ℝ (H l β) p := by
  let : NormedSpace ℝ (PiLp 2 (fun _ : Fin 3 => Sym3 l)) :=
    PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => Sym3 l)
  let L : Vec3 →L[ℝ] Vec3 := r • ContinuousLinearMap.id ℝ Vec3
  have hd := (differentiableAt_H l β hp).hasFDerivAt
  have hdr := (differentiableAt_H l β (smul_ne_zero hr.ne' hp)).hasFDerivAt
  have hl : HasFDerivAt (fun y : Vec3 => H l β (r • y))
      ((fderiv ℝ (H l β) (r • p)).comp L) p :=
    hdr.comp p L.hasFDerivAt
  have hh : HasFDerivAt (fun y : Vec3 => H l β (r • y))
      (r • fderiv ℝ (H l β) p) p :=
    (hd.const_smul r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => H_smul l β hr.le y))
  ext1 v
  have he := congrArg (fun D : Vec3 →L[ℝ] PiLp 2 (fun _ : Fin 3 => Sym3 l) => D v)
    (hl.fderiv.symm.trans hh.fderiv)
  change fderiv ℝ (H l β) (r • p) (r • v) = r • fderiv ℝ (H l β) p v at he
  rw [map_smul] at he
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using
    congrArg (fun u : PiLp 2 (fun _ : Fin 3 => Sym3 l) => r⁻¹ • u) he

/-- A common constant for the global Lipschitz bound and the derivative bound in
(lipH), the last item of Lemma 3.1. -/
theorem H_lipschitz_and_derivative_bound {l : ℕ} (hl : 1 ≤ l) (β : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧
      (∀ p q : Vec3, ‖H l β p - H l β q‖ ≤ c * ‖p - q‖) ∧
      (∀ p : Vec3, p ≠ 0 → ‖fderiv ℝ (H l β) p‖ ≤ c) := by
  let : NormedSpace ℝ (PiLp 2 (fun _ : Fin 3 => Sym3 l)) :=
    PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => Sym3 l)
  have hn : ContinuousOn (fderiv ℝ (H l β)) ({0}ᶜ : Set Vec3) :=
    (contDiffOn_H l β (n := 1)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl
  have hs : Metric.sphere (0 : Vec3) 1 ⊆ ({0}ᶜ : Set Vec3) := by
    intro x hx hzero
    have hz : x = 0 := hzero
    subst x
    have h := mem_sphere_zero_iff_norm.1 hx
    rw [norm_zero] at h
    exact zero_ne_one h
  have hnNorm : ContinuousOn (fun p : Vec3 => ‖fderiv ℝ (H l β) p‖) ({0}ᶜ : Set Vec3) :=
    ContinuousOn.norm (E := Vec3 →L[ℝ] PiLp 2 (fun _ : Fin 3 => Sym3 l)) hn
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Vec3) 1).bddAbove_image (hnNorm.mono hs)
  let c := max 1 (max M (Real.sqrt (β ^ 2 + 2 * (l : ℝ))))
  have hc : 1 ≤ c := le_max_left _ _
  have hMc : M ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc' : Real.sqrt (β ^ 2 + 2 * (l : ℝ)) ≤ c :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hb (p : Vec3) (hp : p ≠ 0) : ‖fderiv ℝ (H l β) p‖ ≤ c := by
    have hn' := norm_pos_iff.mpr hp
    let y := ‖p‖⁻¹ • p
    have hy : y ∈ Metric.sphere (0 : Vec3) 1 := by
      apply mem_sphere_zero_iff_norm.2
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'), inv_mul_cancel₀ hn'.ne']
    have hscale : ‖p‖ • y = p := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]
    have he := fderiv_H_smul l β hn' (hs hy)
    rw [hscale] at he
    rw [he]
    exact (hM (Set.mem_image_of_mem _ hy)).trans hMc
  refine ⟨c, hc, ?_, hb⟩
  intro p q
  by_cases h : (0 : Vec3) ∈ segment ℝ q p
  · have hadd := dist_add_dist_of_mem_segment h
    rw [dist_zero_right, dist_zero_left, dist_comm q p, dist_eq_norm, add_comm] at hadd
    calc
      ‖H l β p - H l β q‖ ≤ ‖H l β p‖ + ‖H l β q‖ := norm_sub_le _ _
      _ = Real.sqrt (β ^ 2 + 2 * (l : ℝ)) * ‖p - q‖ := by
        rw [norm_H hl, norm_H hl, ← mul_add, hadd]
      _ ≤ c * ‖p - q‖ := mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
  · have hnot (x : Vec3) (hx : x ∈ segment ℝ q p) : x ≠ 0 := by
      rintro rfl
      exact h hx
    exact (convex_segment (𝕜 := ℝ) q p).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => differentiableAt_H l β (hnot x hx))
      (fun x hx => hb x (hnot x hx)) (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)

end FatSingularSets.ModelMap
