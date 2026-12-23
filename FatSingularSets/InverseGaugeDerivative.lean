module

public import FatSingularSets.CellMap

@[expose] public section

/-!
# Derivative bounds for the inverse gauge

The angular and radial eigenvalue calculation used in (invgauge).
-/

open scoped InnerProductSpace NNReal

namespace FatSingularSets.InverseGaugeDerivative

open ModelMap (Vec3)

/-- The operator norm of the radial derivative when the radial parameter
is at least one, in particular for the inverse exponent `γ⁻¹`. -/
theorem norm_fderiv_radialGauge_le {c α : ℝ} (hc : 0 < c) (hα : 1 ≤ α)
    {y : Vec3} (hy : y ≠ 0) :
    ‖fderiv ℝ (radialGauge c α) y‖ ≤ α * (‖radialGauge c α y‖ / ‖y‖) := by
  have hy₀ := norm_pos_iff.mpr hy
  have hα₀ : 0 ≤ α := zero_le_one.trans hα
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fderiv_radialGauge_apply hc hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let t := ⟪y, v⟫_ℝ
  have hs : t ^ 2 / ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hy₀), ← mul_pow, mul_comm ‖v‖, ← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
  have hsq : ‖v - ((1 + α) * t / ‖y‖ ^ 2) • y‖ ^ 2 = ‖v‖ ^ 2 + (α ^ 2 - 1) * (t ^ 2 / ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm y v]
    change ‖v‖ ^ 2 - 2 * (((1 + α) * t / ‖y‖ ^ 2) * t) + (((1 + α) * t / ‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2) = _
    field_simp [hy₀.ne']
    ring
  have hv : ‖v - ((1 + α) * t / ‖y‖ ^ 2) • y‖ ≤ α * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hsq, mul_pow]
    have hα₂ : 0 ≤ α ^ 2 - 1 := by
      have h := pow_le_pow_left₀ zero_le_one hα 2
      linarith only [h]
    have hh := mul_le_mul_of_nonneg_left hs hα₂
    linarith only [hh]
  calc
    _ ≤ (‖radialGauge c α y‖ / ‖y‖) * (α * ‖v‖) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

/-- The inverse of a warped gauge, written via the explicit radial inverse. -/
noncomputable def inverseGauge (c γ : ℝ) (e : Vec3 ≃ Vec3) (p : Vec3) : Vec3 :=
  e.symm (radialGauge (c ^ γ⁻¹) γ⁻¹ p)

/-- The inverse-gauge gradient bound with the inverse warp's derivative
bound as an input. An inverse warp with constant two gives (invgauge). -/
theorem norm_fderiv_inverseGauge_le {c γ B : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hB : 0 ≤ B) (e : Vec3 ≃ Vec3) (he : Differentiable ℝ (e.symm : Vec3 → Vec3))
    (heB : ∀ z, ‖fderiv ℝ (e.symm : Vec3 → Vec3) z‖ ≤ B) {p : Vec3} (hp : p ≠ 0) :
    ‖fderiv ℝ (inverseGauge c γ e) p‖ ≤ B * γ⁻¹ * (‖e (inverseGauge c γ e p)‖ / ‖p‖) := by
  let r := radialGauge (c ^ γ⁻¹) γ⁻¹
  have hr := (hasFDerivAt_radialGauge (c ^ γ⁻¹) γ⁻¹ hp).differentiableAt
  have h := (he (r p)).hasFDerivAt.comp p hr.hasFDerivAt
  change ‖fderiv ℝ ((e.symm : Vec3 → Vec3) ∘ r) p‖ ≤ _
  rw [h.fderiv]
  have heq : e (inverseGauge c γ e p) = r p := by simp [inverseGauge, r]
  rw [heq]
  have hα : 1 ≤ γ⁻¹ := by
    rw [← one_div, le_div_iff₀ hγ]
    simpa only [one_mul] using hγ'
  calc
    _ ≤ ‖fderiv ℝ (e.symm : Vec3 → Vec3) (r p)‖ * ‖fderiv ℝ r p‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * (γ⁻¹ * (‖r p‖ / ‖p‖)) := mul_le_mul (heB _) (norm_fderiv_radialGauge_le
      (c := c ^ γ⁻¹) (by positivity) hα hp) (norm_nonneg _) hB
    _ = _ := by ring

/-- A fixed radius gives all branch warps smooth inverses of derivative
norm at most two, uniformly in the number of copies. -/
theorem exists_phi_inverse : ∃ R₀ : ℝ, 8 ≤ R₀ ∧ ∀ {R : ℝ}, R₀ ≤ R →
    ∀ {m : ℕ} (i : Fin m), ∃ e : Vec3 ≃ Vec3, (∀ x, e x = CellMap.phi R i x) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (e.symm : Vec3 → Vec3) ∧
      ∀ z, ‖fderiv ℝ (e.symm : Vec3 → Vec3) z‖ ≤ 2 := by
  obtain ⟨B, _, hB, _, hχ, _⟩ := CellCutoff.chi_derivatives_bounded
  let C : ℝ≥0 := ⟨B, hB⟩
  have hlip : LipschitzWith C CellCutoff.chi := by
    refine lipschitzWith_of_nnnorm_deriv_le (CellCutoff.contDiff_chi.differentiable (by simp)) ?_
    intro t
    exact_mod_cast (show ‖deriv CellCutoff.chi t‖ ≤ B by rw [Real.norm_eq_abs]; exact hχ t)
  refine ⟨max 8 B, le_max_left _ _, ?_⟩
  intro R hR m i
  have hR₈ : 8 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := by linarith only [hR₈]
  have hBR : B ≤ R := (le_max_right _ _).trans hR
  let f := fun x : Vec3 => CellCutoff.chi (‖x‖ / R) • CellCutoff.center m i
  have hf : LipschitzWith (1 / 2 : ℝ≥0) f := by
    apply lipschitz_warped_offset hR₀ hlip
    change B * ‖CellCutoff.center m i‖ / R ≤ 1 / 2
    apply (div_le_iff₀ hR₀).mpr
    exact (mul_le_mul_of_nonneg_left (CellCutoff.norm_center_le i) hB).trans (by linarith only [hBR])
  have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) f := by
    have h : (fun x : Vec3 => x - CellMap.phi R i x) = f := by
      funext x
      change x - (x - f x) = f x
      abel
    rw [← h]
    exact contDiff_id.sub (CellMap.contDiff_phi hR₀ i)
  obtain ⟨e, he, heS, heD⟩ := exists_smooth_inverse_sub_contraction
    (L := (1 / 2 : ℝ≥0)) (by norm_num) hf hsm
  exact ⟨e, he, heS, fun z => (heD z).trans (by norm_num)⟩

end FatSingularSets.InverseGaugeDerivative
