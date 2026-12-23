module

public import FatSingularSets.MarkerComparison

@[expose] public section

/-!
# Uniform Lipschitz bound for the marker matrices

The estimates (lipM0) and (lipM) in Lemma 4.4, using the cutoff bounds (etabounds).
-/

open Set
open scoped BigOperators

namespace FatSingularSets.MarkerLipschitz

open CellCutoff (eta contDiff_eta)
open CellQuadratic (MarkerBlocks MarkerTarget scalarMatrix_apply)
open MarkerComparison (markerMatrix directionSquare_apply)
open ModelMap (Vec3)

private noncomputable def radialProduct (i j : Fin 3) (p : Vec3) : ℝ :=
  p i * p j / ‖p‖

private theorem abs_coord_le (p : Vec3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) p i

private theorem abs_radialProduct_le (i j : Fin 3) (p : Vec3) :
    |radialProduct i j p| ≤ ‖p‖ := by
  by_cases hp : p = 0
  · simp [hp, radialProduct]
  · have hn := norm_pos_iff.mpr hp
    rw [radialProduct, abs_div, abs_of_nonneg (norm_nonneg p), div_le_iff₀ hn, abs_mul]
    exact mul_le_mul (abs_coord_le p i) (abs_coord_le p j) (abs_nonneg _) (norm_nonneg _)

private theorem norm_mul_radialProduct (i j : Fin 3) (p : Vec3) :
    ‖p‖ * radialProduct i j p = p i * p j := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [radialProduct, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hp)]

private theorem abs_radialProduct_sub_le {p q : Vec3} (hpq : ‖q‖ ≤ ‖p‖) (i j : Fin 3) :
    |radialProduct i j p - radialProduct i j q| ≤ 3 * ‖p - q‖ := by
  by_cases hp : p = 0
  · rw [hp, norm_zero] at hpq
    have hq : q = 0 := norm_eq_zero.mp (hpq.antisymm (norm_nonneg q))
    simp [hp, hq]
  · have hn := norm_pos_iff.mpr hp
    have he : ‖p‖ * (radialProduct i j p - radialProduct i j q) =
        (p i - q i) * p j + q i * (p j - q j) + (‖q‖ - ‖p‖) * radialProduct i j q := by
      rw [mul_sub, norm_mul_radialProduct, sub_mul ‖q‖ ‖p‖, norm_mul_radialProduct]
      ring
    have hb (a : Fin 3) : |p a - q a| ≤ ‖p - q‖ := abs_coord_le (p - q) a
    have h₁ : |(p i - q i) * p j| ≤ ‖p - q‖ * ‖p‖ := by
      rw [abs_mul]
      exact mul_le_mul (hb i) (abs_coord_le p j) (abs_nonneg _) (norm_nonneg _)
    have h₂ : |q i * (p j - q j)| ≤ ‖p - q‖ * ‖p‖ := by
      rw [abs_mul, mul_comm ‖p - q‖]
      exact mul_le_mul ((abs_coord_le q i).trans hpq) (hb j) (abs_nonneg _) (norm_nonneg _)
    have h₃ : |(‖q‖ - ‖p‖) * radialProduct i j q| ≤ ‖p - q‖ * ‖p‖ := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (abs_norm_sub_norm_le p q) ((abs_radialProduct_le i j q).trans hpq)
        (abs_nonneg _) (norm_nonneg _)
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = |‖p‖ * (radialProduct i j p - radialProduct i j q)| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
      _ ≤ |(p i - q i) * p j| + |q i * (p j - q j)| + |(‖q‖ - ‖p‖) * radialProduct i j q| := by
        rw [he]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ‖p‖ * (3 * ‖p - q‖) := by linarith only [h₁, h₂, h₃]

private theorem abs_sub_le_of_deriv_bound {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {s r C : ℝ} (hsr : s ≤ r) (hC : ∀ t ∈ Ioo s r, |deriv f t| ≤ C) :
    |f r - f s| ≤ C * (r - s) := by
  rcases hsr.eq_or_lt with h | h
  · simp [h]
  · obtain ⟨t, ht, hd⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    have hd' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hd
    rw [← hd', abs_mul, abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact mul_le_mul_of_nonneg_right (hC t ht) (sub_nonneg.mpr hsr)

private theorem markerMatrix_apply_eq (S γ : ℝ) (p : Vec3) (i j : Fin 3) :
    markerMatrix S γ p (i, j) = (if i = j then eta S ‖p‖ else 0) -
      γ * (deriv (eta S) ‖p‖ * radialProduct i j p) := by
  by_cases hp : p = 0
  · simp only [hp, MarkerComparison.markerMatrix_zero, PiLp.zero_apply, norm_zero,
      CellCutoff.eta_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 2), ite_self, radialProduct,
      zero_div, mul_zero, sub_zero]
  · rw [markerMatrix, ite_eq_right hp]
    simp only [PiLp.sub_apply, PiLp.smul_apply, scalarMatrix_apply, directionSquare_apply,
      smul_eq_mul, radialProduct]
    field_simp [norm_ne_zero_iff.mpr hp]

private theorem abs_deriv_mul_radialProduct_sub_le {B S : ℝ} (hB : 0 ≤ B)
    (hη : ∀ r > 0, |deriv (eta S) r| + r * |deriv (deriv (eta S)) r| ≤ B)
    {p q : Vec3} (hpq : ‖q‖ ≤ ‖p‖) (i j : Fin 3) :
    |deriv (eta S) ‖p‖ * radialProduct i j p - deriv (eta S) ‖q‖ * radialProduct i j q| ≤
      (4 * B) * ‖p - q‖ := by
  by_cases hp : p = 0
  · rw [hp, norm_zero] at hpq
    have hq : q = 0 := norm_eq_zero.mp (hpq.antisymm (norm_nonneg q))
    simp [hp, hq]
  · have hn := norm_pos_iff.mpr hp
    let r := ‖p‖
    let s := ‖q‖
    let f := deriv (eta S)
    have hf : Differentiable ℝ f := ((contDiff_infty_iff_deriv.mp (contDiff_eta S)).2).differentiable (by simp)
    have hD₁ : |f r| ≤ B := (le_add_of_nonneg_right (by positivity)).trans (hη r hn)
    have hD₂ : s * |f r - f s| ≤ B * (r - s) := by
      have hd := abs_sub_le_of_deriv_bound (hf.const_mul s) hpq (C := B) (fun t ht => by
        rw [(hf t).hasDerivAt.const_mul s |>.deriv, abs_mul, abs_of_nonneg (norm_nonneg q)]
        exact (mul_le_mul_of_nonneg_right ht.1.le (abs_nonneg _)).trans
          ((le_add_of_nonneg_left (abs_nonneg _)).trans (hη t ((norm_nonneg q).trans_lt ht.1))))
      rwa [show s * f r - s * f s = s * (f r - f s) by ring, abs_mul,
        abs_of_nonneg (norm_nonneg q)] at hd
    change |f r * radialProduct i j p - f s * radialProduct i j q| ≤ _
    rw [show f r * radialProduct i j p - f s * radialProduct i j q =
      f r * (radialProduct i j p - radialProduct i j q) + (f r - f s) * radialProduct i j q by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul hD₁ (abs_radialProduct_sub_le hpq i j) (abs_nonneg _) hB
    have h₂ : |f r - f s| * |radialProduct i j q| ≤ B * ‖p - q‖ := by
      calc
        _ ≤ |f r - f s| * s := mul_le_mul_of_nonneg_left (abs_radialProduct_le i j q) (abs_nonneg _)
        _ ≤ B * (r - s) := by rw [mul_comm]; exact hD₂
        _ ≤ B * ‖p - q‖ := mul_le_mul_of_nonneg_left (norm_sub_norm_le p q) hB
    linarith only [h₁, h₂]

private theorem abs_markerMatrix_apply_sub_le {B S : ℝ} (hB : 0 ≤ B)
    (hη : ∀ r > 0, |deriv (eta S) r| + r * |deriv (deriv (eta S)) r| ≤ B)
    (γ : ℝ) {p q : Vec3} (hpq : ‖q‖ ≤ ‖p‖) (i j : Fin 3) :
    |markerMatrix S γ p (i, j) - markerMatrix S γ q (i, j)| ≤
      ((1 + 4 * |γ|) * B) * ‖p - q‖ := by
  have hηsub : |eta S ‖p‖ - eta S ‖q‖| ≤ B * ‖p - q‖ :=
    (abs_sub_le_of_deriv_bound ((contDiff_eta S).differentiable (by simp)) hpq (C := B)
      (fun r hr => by
        have hr₀ := (norm_nonneg q).trans_lt hr.1
        exact (le_add_of_nonneg_right (mul_nonneg hr₀.le (abs_nonneg _))).trans (hη r hr₀))).trans
      (mul_le_mul_of_nonneg_left (norm_sub_norm_le p q) hB)
  have h : |(if i = j then eta S ‖p‖ else 0) - (if i = j then eta S ‖q‖ else 0)| ≤ B * ‖p - q‖ := by
    split_ifs
    · exact hηsub
    · simpa only [sub_self, abs_zero] using mul_nonneg hB (norm_nonneg (p - q))
  rw [markerMatrix_apply_eq, markerMatrix_apply_eq, sub_sub_sub_comm, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hg := mul_le_mul_of_nonneg_left (abs_deriv_mul_radialProduct_sub_le hB hη hpq i j) (abs_nonneg γ)
  linarith only [h, hg]

/-- The uniform scalar marker bound (lipM0), for transition scales at least four. -/
theorem markerMatrix_lipschitz (γ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ S ≥ (4 : ℝ), ∀ p q : Vec3, ‖markerMatrix S γ p - markerMatrix S γ q‖ ≤ C * ‖p - q‖ := by
  obtain ⟨B, hB, hη⟩ := CellCutoff.eta_derivatives_bounded
  let A := (1 + 4 * |γ|) * B
  have hA : 0 ≤ A := by positivity
  refine ⟨max 1 (3 * A), le_max_left _ _, ?_⟩
  intro S hS p q
  suffices hh : ‖markerMatrix S γ p - markerMatrix S γ q‖ ≤ 3 * A * ‖p - q‖ from
    hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hc (p q : Vec3) (h : ‖q‖ ≤ ‖p‖) (ij : Fin 3 × Fin 3) :
      |markerMatrix S γ p ij - markerMatrix S γ q ij| ≤ A * ‖p - q‖ :=
    abs_markerMatrix_apply_sub_le hB (fun r hr => hη S r hS hr) γ h ij.1 ij.2
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 3 × Fin 3, (A * ‖p - q‖) ^ 2 := by
      refine Finset.sum_le_sum fun ij _ => ?_
      rw [PiLp.sub_apply, ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      rcases le_total ‖q‖ ‖p‖ with hpq | hqp
      · exact hc p q hpq ij
      · rw [abs_sub_comm, ← norm_sub_rev]
        exact hc q p hqp ij
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

/-- The marker bound (lipM) on the Euclidean direct sum, with a constant
independent of the number of branches and the transition scale. -/
theorem markerBlocks_lipschitz (γ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ S ≥ (4 : ℝ), ∀ {m : ℕ} (p q : MarkerTarget m),
      ‖(WithLp.toLp 2 (fun i : Fin m => markerMatrix S γ (p i)) : MarkerBlocks m) -
        WithLp.toLp 2 (fun i : Fin m => markerMatrix S γ (q i))‖ ≤ C * ‖p - q‖ := by
  obtain ⟨C, hC, h⟩ := markerMatrix_lipschitz γ
  refine ⟨C, hC, fun S hS m p q => ?_⟩
  have hc : 0 ≤ C := zero_le_one.trans hC
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [PiLp.sub_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h S hS (p i) (q i)) 2

end FatSingularSets.MarkerLipschitz
