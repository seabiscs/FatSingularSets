module

public import FatSingularSets.CellCollar
public import FatSingularSets.IterationSupremum

@[expose] public section

/-!
# Euclidean derivative norms in Lemma 6.2

Taking all ordered partial derivatives turns a rescaled sum into a rescaled sum
of arrays. The norm on these arrays is the Euclidean product norm of Section 2.
Applying the zeroth order scaling identities to the arrays gives both (sup)
and (sob) for the derivatives with this norm.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace FatSingularSets

open ModelMap (Vec3)

section Arrays

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Evaluate a multilinear map on every ordered tuple of standard basis vectors. -/
noncomputable def euclideanDerivativeArray (j : ℕ) :
    (Vec3 [×j]→L[ℝ] Y) →L[ℝ] PiLp 2 (fun _ : Fin j → Fin 3 => Y) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j → Fin 3 => Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I : Fin j → Fin 3 =>
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Vec3) Y
        (fun i => EuclideanSpace.single (I i) 1))

/-- The order-`j` Euclidean partial derivative array. For order zero there is
one entry. For order one the entries are the three columns of the gradient. -/
noncomputable def euclideanDerivative (j : ℕ) (u : Vec3 → Y) (x : Vec3) :
    PiLp 2 (fun _ : Fin j → Fin 3 => Y) :=
  euclideanDerivativeArray j (iteratedFDeriv ℝ j u x)

theorem euclideanDerivative_norm_sq (j : ℕ) (u : Vec3 → Y) (x : Vec3) :
    ‖euclideanDerivative j u x‖ ^ 2 = ∑ I : Fin j → Fin 3,
      ‖iteratedFDeriv ℝ j u x (fun i => EuclideanSpace.single (I i) 1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem euclideanDerivative_zero_norm (u : Vec3 → Y) (x : Vec3) :
    ‖euclideanDerivative 0 u x‖ = ‖u x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [euclideanDerivative_norm_sq]
  simp

/-- In order one the squared norm sums the squares of all three column norms. -/
theorem euclideanDerivative_one_norm_sq (u : Vec3 → Y) (x : Vec3) :
    ‖euclideanDerivative 1 u x‖ ^ 2 =
      ∑ i : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [euclideanDerivative_norm_sq]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ ?_
  intro I
  rw [iteratedFDeriv_one_apply]
  rfl

/-- In order two every ordered pair of standard directions occurs once. -/
theorem euclideanDerivative_two_norm_sq (u : Vec3 → Y) (x : Vec3) :
    ‖euclideanDerivative 2 u x‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3,
      ‖fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 := by
  rw [euclideanDerivative_norm_sq, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ ?_
  intro I
  rw [iteratedFDeriv_two_apply]
  rfl

variable {m : ℕ} {r Λ : ℝ} {center : Fin m → Vec3} {v₀ : Vec3 → Y}

private theorem euclideanDerivative_smooth (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v₀) (j : ℕ) :
    ContDiff ℝ 1 (euclideanDerivative j v₀) :=
  (euclideanDerivativeArray j).contDiff.comp (hv.iteratedFDeriv_right (by simp))

private theorem euclideanDerivative_tsupport (j : ℕ) (v₀ : Vec3 → Y) :
    tsupport (euclideanDerivative j v₀) ⊆ tsupport v₀ := by
  refine (closure_mono ?_).trans (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := v₀) j)
  intro x hx hzero
  exact hx (by rw [euclideanDerivative, hzero, map_zero])

private theorem derivative_amplitude (hr : 0 < r) (Λ : ℝ) (j : ℕ) :
    r * ((r⁻¹) ^ j * Λ) = r ^ (1 - (j : ℝ)) * Λ := by
  rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le,
    Real.rpow_natCast, inv_pow, mul_assoc]

/-- Differentiating a generation amounts to changing the amplitude of its copies. -/
theorem euclideanDerivative_iterationCorrection (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v₀)
    (j k : ℕ) :
    euclideanDerivative j (iterationCorrection r (r * Λ) center v₀ k) =
      iterationCorrection r (r * ((r⁻¹) ^ j * Λ)) center (euclideanDerivative j v₀) k := by
  have hj : ContDiff ℝ j v₀ := hv.of_le (by simp)
  have heq : (r * Λ) ^ k * ((r ^ k)⁻¹) ^ j = (r * ((r⁻¹) ^ j * Λ)) ^ k := by
    rw [← inv_pow, ← pow_mul, Nat.mul_comm k j, pow_mul,
      show r * ((r⁻¹) ^ j * Λ) = (r * Λ) * (r⁻¹) ^ j by ring, mul_pow (r * Λ)]
  funext x
  rw [euclideanDerivative, iteratedFDeriv_iterationCorrection hj, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [iteratedFDeriv_iterationCorrectionTerm hj, map_smul, heq]
  rfl

/-- Both essential suprema and the integral of each power of the Euclidean
partial derivative array. The measure is ordinary volume on Euclidean space. -/
theorem euclidean_iteration_scaling (hm : 0 < m) (hr : 0 < r) (hΛ : 0 ≤ Λ)
    {B : Set Vec3}
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    (hB : tsupport v₀ ⊆ B) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v₀) (k : ℕ) :
    let v := iterationCorrection r (r * Λ) center v₀ k
    eLpNorm v ⊤ volume = ENNReal.ofReal ((r * Λ) ^ k) * eLpNorm v₀ ⊤ volume ∧
    eLpNorm (euclideanDerivative 1 v) ⊤ volume =
      ENNReal.ofReal (Λ ^ k) * eLpNorm (euclideanDerivative 1 v₀) ⊤ volume ∧
    ∀ (q : ℝ), 1 ≤ q → ∀ j : ℕ,
      (∫⁻ x, ‖euclideanDerivative j v x‖ₑ ^ q) =
        ENNReal.ofReal ((m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ q) ^ k *
          ∫⁻ x, ‖euclideanDerivative j v₀ x‖ₑ ^ q := by
  dsimp only
  have hD (j : ℕ) := (euclideanDerivative_tsupport j v₀).trans hB
  refine ⟨(eLpNorm_top_iterationCorrection_pair hm hr hΛ hinside hsep hB
    (hv.of_le (by simp)) k).1, ?_, ?_⟩
  · rw [euclideanDerivative_iterationCorrection hv]
    have hb : 0 ≤ (r⁻¹) ^ 1 * Λ := by positivity
    have H := (eLpNorm_top_iterationCorrection_pair (μ := volume) hm hr hb hinside hsep
      (hD 1) (euclideanDerivative_smooth hv 1) k).1
    simpa only [derivative_amplitude hr, Nat.cast_one, sub_self, Real.rpow_zero, one_mul] using H
  · intro q hq j
    rw [euclideanDerivative_iterationCorrection hv]
    have hb : 0 ≤ (r⁻¹) ^ j * Λ := by positivity
    have hd : Module.finrank ℝ Vec3 = 3 := by simp
    have H := lintegral_iteratedFDeriv_iterationCorrection_three (j := 0)
      volume hr hb hd hinside hsep (hD j) (euclideanDerivative_smooth hv j)
      (zero_lt_one.trans_le hq) k
    simpa only [← ofReal_norm, norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero,
      Real.rpow_one, derivative_amplitude hr] using H

end Arrays

namespace CellMap

open CellCutoff (center transitionScale)

set_option synthInstance.maxHeartbeats 100000 in
/-- The two equalities (sup) and the equality (sob) for the actual corrections
of Lemma 6.2 in the Euclidean tensor norms, including all $1 ≤ q < ∞$. -/
theorem euclidean_cellIteration_scaling (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    (k : ℕ) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let v₀ := firstReplacement l m R K γ T ε μ r Λ - initialProfile l m R K γ
    let v := iterationCorrection r (r * Λ) (center m) v₀ k
    eLpNorm v ⊤ volume = ENNReal.ofReal ((r * Λ) ^ k) * eLpNorm v₀ ⊤ volume ∧
    eLpNorm (euclideanDerivative 1 v) ⊤ volume =
      ENNReal.ofReal (Λ ^ k) * eLpNorm (euclideanDerivative 1 v₀) ⊤ volume ∧
    ∀ (q : ℝ), 1 ≤ q → ∀ j : ℕ, j ≤ 2 →
      (∫⁻ x, ‖euclideanDerivative j v x‖ₑ ^ q) =
        ENNReal.ofReal ((m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ q) ^ k *
          ∫⁻ x, ‖euclideanDerivative j v₀ x‖ₑ ^ q := by
  let _ : NormedSpace ℝ (CellQuadratic.Target l m) := inferInstance
  dsimp only
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < lengthScale s m := Real.rpow_pos_of_pos hm₀ _
  have hΛ : 0 ≤ gradientScale s α m := Real.rpow_nonneg hr.le _
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hfirst, hsep⟩ := iteration_first_cells _ he hm hR hchoice₁
  obtain ⟨h₁, _, hsupp⟩ := firstReplacement_at_iteration_scales l m (μ := μ)
    hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂
  have h₀ := contDiff_initialProfile l m (by linarith only [hR]) K (s / 2 + α)
  have h := euclidean_iteration_scaling (by omega : 0 < m) hr hΛ
    (fun i => (hfirst i).trans ((ball_subset_ball (by linarith only [hR] :
      (1 : ℝ) ≤ 4 * R)).trans ball_subset_closedBall))
    hsep (hsupp.trans (closedBall_subset_closedBall (by linarith only [hR]))) (h₁.sub h₀) k
  exact ⟨h.1, h.2.1, fun q hq j _ => h.2.2 q hq j⟩

end CellMap

end FatSingularSets

