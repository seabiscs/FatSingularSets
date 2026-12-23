module

public import FatSingularSets.CampanatoRepresentative

@[expose] public section

/-!
# Hölder estimates for the Campanato representative
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem exists_adjacent_geometric_scales {d ρ θ : ℝ} (hd : 0 < d) (hdρ : d < ρ)
    (hθ₁ : θ < 1) :
    ∃ k : ℕ, θ ^ (k + 1) * ρ ≤ d ∧ d < θ ^ k * ρ := by
  have hρ : 0 < ρ := hd.trans hdρ
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hd hρ) hθ₁
  have hex : ∃ j : ℕ, θ ^ j * ρ ≤ d :=
    ⟨j, ((lt_div_iff₀ hρ).mp hj).le⟩
  have hp := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
      rw [he, pow_zero, one_mul] at hp
      exact (not_le_of_gt hdρ hp).elim
  | succ k =>
      exact ⟨k, he ▸ hp, lt_of_not_ge (Nat.find_min hex (he ▸ Nat.lt_succ_self k))⟩

set_option maxHeartbeats 1000000 in
/-- Uniform geometric decay with exponent `β` gives a representative with
the same Hölder exponent on the region of centers. -/
theorem exists_holderOn_ae_eq_of_ballExcess_power (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {U T : Set X} {r θ β ε : ℝ}
    (hT : MeasurableSet T) (hTfin : μ T ≠ ⊤) (hU : MeasurableSet U)
    (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ < 1) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hUT : ∀ x ∈ U, ball x r ⊆ T) (hf : MemLp f 2 (μ.restrict T))
    (hE : ∀ x ∈ U, ∀ k : ℕ, ballExcess μ f x (θ ^ k * r) ≤ ε * (θ ^ β) ^ k) :
    ∃ (g : X → Y) (C : ℝ), g =ᵐ[μ.restrict U] f ∧ 0 ≤ C ∧
      ∀ x ∈ U, ∀ y ∈ U, dist (g x) (g y) ≤ C * dist x y ^ β := by
  let κ := θ ^ β
  have hκ : 0 ≤ κ := Real.rpow_nonneg hθ.le β
  have hκ₁ : κ < 1 := Real.rpow_lt_one hθ.le hθ₁ hβ
  let K := θ⁻¹ ^ Module.finrank ℝ X
  let A := K * ε / (1 - κ)
  let s (k : ℕ) := θ ^ k * r
  let a (x : X) (k : ℕ) := ballAverage μ f x (s k)
  let ρ := (1 - θ) * r
  have hK : 0 ≤ K := pow_nonneg (inv_nonneg.mpr hθ.le) _
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hK hε) (sub_nonneg.mpr hκ₁.le)
  have hρ : 0 < ρ := mul_pos (sub_pos.mpr hθ₁) hr
  have hs (k : ℕ) : 0 < s k := mul_pos (pow_pos hθ _) hr
  have hs_le (k : ℕ) : s k ≤ r := mul_le_of_le_one_left hr.le (pow_le_one₀ hθ.le hθ₁.le)
  have hs_succ (k : ℕ) : s (k + 1) = θ * s k := by dsimp [s]; rw [pow_succ]; ring
  have hlocal (x : X) (hx : x ∈ U) (k : ℕ) : MemLp f 2 (μ.restrict (ball x (s k))) :=
    hf.mono_measure (Measure.restrict_mono ((ball_subset_ball (hs_le k)).trans (hUT x hx)) le_rfl)
  obtain ⟨g, _, hlim, htail⟩ := exists_continuousOn_of_ballExcess_decay μ hr hθ hθ₁ hκ hκ₁
    hε (fun x hx => hf.mono_measure (Measure.restrict_mono (hUT x hx) le_rfl)) hE
  have hge : g =ᵐ[μ.restrict U] f := by
    filter_upwards [ae_tendsto_ballAverage_of_memLp μ hT hTfin hr hθ hθ₁ hUT hU hf,
      ae_restrict_mem hU] with x hxf hxU
    exact tendsto_nhds_unique (hlim x hxU) hxf
  let V := μ.real (ball (0 : X) r)
  let B := V⁻¹ * (∫ z in T, ‖f z‖ ∂μ) + A
  have hV : 0 ≤ V := measureReal_nonneg
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hV) (integral_nonneg (fun _ => norm_nonneg _))) hA
  have hn (x : X) (hx : x ∈ U) : ‖g x‖ ≤ B := by
    have hfin : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr hTfin
    have hmean : ‖ballAverage μ f x r‖ ≤ V⁻¹ * (∫ z in T, ‖f z‖ ∂μ) := by
      rw [ballAverage, setAverage_eq, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr measureReal_nonneg)]
      have hball : μ.real (ball x r) = V := Measure.addHaar_real_ball_center μ x r
      rw [hball]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV)
      exact (norm_integral_le_integral_norm f).trans <|
        setIntegral_mono_set (hf.integrable (by norm_num)).norm
          (.of_forall fun _ => norm_nonneg _) (Eventually.of_forall (hUT x hx))
    have hdist : dist (ballAverage μ f x r) (g x) ≤ A := by
      simpa only [s, pow_zero, one_mul, mul_one] using htail x hx 0
    have htri := norm_le_norm_sub_add (g x) (ballAverage μ f x r)
    rw [← dist_eq_norm, dist_comm (g x) (ballAverage μ f x r)] at htri
    exact htri.trans (by dsimp [B]; linarith only [hmean, hdist])
  let C₁ := (2 * A + K * ε) / (θ * ρ) ^ β
  let C₂ := 2 * B / ρ ^ β
  let C := max C₁ C₂
  have hC₁ : 0 ≤ C₁ := div_nonneg (add_nonneg (by positivity) (mul_nonneg hK hε))
    (Real.rpow_nonneg (mul_pos hθ hρ).le _)
  refine ⟨g, C, hge, hC₁.trans (le_max_left _ _), ?_⟩
  intro x hx y hy
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hβ.ne']
  have hd₀ : 0 < d := dist_pos.mpr hxy
  by_cases hfar : ρ ≤ d
  · have hC₂ : 0 ≤ C₂ :=
      div_nonneg (by positivity) (Real.rpow_nonneg hρ.le _)
    calc
      dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * B := by linarith only [hn x hx, hn y hy]
      _ = C₂ * ρ ^ β := by
        dsimp [C₂]
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne']
      _ ≤ C₂ * d ^ β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hfar hβ.le) hC₂
      _ ≤ C * d ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd _)
  · obtain ⟨k, hk, hkd⟩ := exists_adjacent_geometric_scales hd₀ (lt_of_not_ge hfar) hθ₁
    have hsub : ball y (s (k + 1)) ⊆ ball x (s k) := by
      intro z hz
      have hz' := mem_ball.mp hz
      rw [hs_succ] at hz'
      have hdx : dist y x < (1 - θ) * s k := by
        rw [dist_comm y x]
        have he : θ ^ k * ρ = (1 - θ) * s k := by dsimp [ρ, s]; ring
        exact hkd.trans_eq he
      exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith only [hz', hdx]))
    have hcross : dist (a x k) (a y (k + 1)) ≤ K * ε * κ ^ k := by
      have ht := dist_ballAverage_le_of_subset μ (hs k) hθ
        (by rwa [← hs_succ]) (hlocal x hx k)
      rw [← hs_succ] at ht
      change dist (a x k) (a y (k + 1)) ≤ K * ballExcess μ f x (s k) at ht
      exact ht.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hE x hx k) hK)
    have hty : dist (a y (k + 1)) (g y) ≤ A * κ ^ k :=
      (htail y hy (k + 1)).trans
        (mul_le_mul_of_nonneg_left
          (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hκ _) hκ₁.le) hA)
    have hkpow : κ ^ k ≤ d ^ β / (θ * ρ) ^ β := by
      have hθρ : 0 < θ * ρ := mul_pos hθ hρ
      have ht : θ ^ k ≤ d / (θ * ρ) := (le_div_iff₀ hθρ).mpr (by
        convert hk using 1
        rw [pow_succ]
        ring)
      have ht' := Real.rpow_le_rpow (pow_nonneg hθ.le _) ht hβ.le
      rwa [← Real.rpow_natCast_mul hθ.le, mul_comm (k : ℝ) β,
        Real.rpow_mul_natCast hθ.le, Real.div_rpow hd hθρ.le] at ht'
    have hdist : dist (g x) (g y) ≤ (2 * A + K * ε) * κ ^ k := by
      have h₁ := dist_triangle (g x) (a x k) (g y)
      have h₂ := dist_triangle (a x k) (a y (k + 1)) (g y)
      rw [dist_comm (g x) (a x k)] at h₁
      linarith only [h₁, h₂, hcross, htail x hx k, hty]
    calc
      dist (g x) (g y) ≤ (2 * A + K * ε) * κ ^ k := hdist
      _ ≤ (2 * A + K * ε) * (d ^ β / (θ * ρ) ^ β) :=
        mul_le_mul_of_nonneg_left hkpow (by positivity)
      _ = C₁ * d ^ β := by dsimp [C₁]; ring
      _ ≤ C * d ^ β := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _)

/-- Geometric decay of root mean-square excess implies a Hölder representative. -/
theorem exists_holderOn_ae_eq_of_ballExcess_decay (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f : X → Y} {U T : Set X} {r θ κ ε : ℝ}
    (hT : MeasurableSet T) (hTfin : μ T ≠ ⊤) (hU : MeasurableSet U)
    (hr : 0 < r) (hθ : 0 < θ) (hθ₁ : θ < 1) (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hε : 0 ≤ ε) (hUT : ∀ x ∈ U, ball x r ⊆ T) (hf : MemLp f 2 (μ.restrict T))
    (hE : ∀ x ∈ U, ∀ k : ℕ, ballExcess μ f x (θ ^ k * r) ≤ ε * κ ^ k) :
    ∃ g : X → Y, g =ᵐ[μ.restrict U] f ∧ ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
      ∀ x ∈ U, ∀ y ∈ U, dist (g x) (g y) ≤ C * dist x y ^ β := by
  let τ := (1 + κ) / 2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτ₁ : τ < 1 := by dsimp [τ]; linarith
  have hκτ : κ ≤ τ := by dsimp [τ]; linarith
  let β := Real.log τ / Real.log θ
  have hlogθ := Real.log_neg hθ hθ₁
  have hβ : 0 < β := div_pos_of_neg_of_neg (Real.log_neg hτ hτ₁) hlogθ
  have he : θ ^ β = τ := by
    rw [Real.rpow_def_of_pos hθ, show Real.log θ * β = Real.log τ by
      dsimp [β]
      rw [mul_comm (Real.log θ), div_mul_cancel₀ _ hlogθ.ne], Real.exp_log hτ]
  obtain ⟨g, C, hg, hC, hbound⟩ := exists_holderOn_ae_eq_of_ballExcess_power μ hT hTfin hU
    hr hθ hθ₁ hβ hε hUT hf (fun x hx k => (hE x hx k).trans
      (by rw [he]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ hκτ _) hε))
  exact ⟨g, hg, β, C, hβ, hC, hbound⟩

end FatSingularSets
