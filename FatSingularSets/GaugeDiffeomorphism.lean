module

public import FatSingularSets.InverseGaugeDerivative

@[expose] public section

/-! # The punctured diffeomorphism and formulas of Lemma 4.3 -/

open Filter Metric Set
open scoped ContDiff Topology

namespace FatSingularSets.CellMap

open ModelMap (Vec3 Sym3 g H)
open CellCutoff (center)
open InverseGaugeDerivative

/-- Uniform in the branch count. The explicit two-sided inverse is smooth on
the punctured target. Both maps take values in the indicated punctured sets. -/
theorem exists_puncturedGauge_inverse :
    ∃ R₀ : ℝ, 8 ≤ R₀ ∧ ∀ {R : ℝ}, R₀ ≤ R → ∀ {m : ℕ} (i : Fin m)
      {K γ : ℝ}, 0 < K → 0 < γ → γ < 1 / 2 →
      let X := ({center m i}ᶜ : Set Vec3)
      let Y := ({0}ᶜ : Set Vec3)
      Function.Injective (phi R i) ∧ ContDiffOn ℝ ∞ (gauge R K γ i) X ∧
      MapsTo (gauge R K γ i) X Y ∧
      ∃ π : Vec3 → Vec3, ContDiffOn ℝ ∞ π Y ∧ MapsTo π Y X ∧
        LeftInvOn π (gauge R K γ i) X ∧ RightInvOn π (gauge R K γ i) Y ∧
        ∀ p ∈ Y, ‖fderiv ℝ π p‖ ≤ 2 * γ⁻¹ * (‖phi R i (π p)‖ / ‖p‖) := by
  obtain ⟨R₀, h₀, hinv⟩ := exists_phi_inverse
  refine ⟨R₀, h₀, ?_⟩
  intro R hR m i K γ hK hγ hγ' X Y
  obtain ⟨e, he, hs, hb⟩ := hinv hR i
  have hR' : 1 / 2 ≤ R := by linarith
  have hinj : Function.Injective (phi R i) := fun x y h =>
    e.injective (by rw [he, he, h])
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by unfold scale; positivity
  have hφ : MapsTo (phi R i) X Y := fun _ hx => phi_ne_zero hR' i hinj hx
  let π := inverseGauge (scale K m) γ e
  have hπ (p : Vec3) (hp : p ∈ Y) : gauge R K γ i (π p) = p := by
    rw [gauge, ← he]
    simp only [π, inverseGauge, Equiv.apply_symm_apply, radialGauge_inverse_right hc hγ
      (show p ≠ 0 from hp)]
  refine ⟨hinj, (contDiffOn_radialGauge _ _).comp
    (contDiff_phi (by linarith : 0 < R) i).contDiffOn hφ,
    fun x hx => radialGauge_ne_zero hc γ (hφ hx), π,
    hs.comp_contDiffOn (contDiffOn_radialGauge _ _), ?_, ?_, hπ, ?_⟩
  · intro p hp h
    change π p = center m i at h
    have hz := hπ p hp
    rw [h, gauge, phi_center hR', radialGauge, smul_zero] at hz
    exact hp hz.symm
  · intro x hx
    dsimp only [π, inverseGauge, gauge]
    rw [radialGauge_inverse_left hc hγ (hφ hx), ← he, e.symm_apply_apply]
  · intro p hp
    rw [← he]
    exact norm_fderiv_inverseGauge_le hc hγ (by linarith) (by norm_num) e
      (hs.differentiable (by simp)) hb hp

/-- The factor D in the chain rule is exactly H, specified by its three
columns. In the two unwarped regions the full derivative equals D. -/
theorem component_derivative_formula {m : ℕ} (l : ℕ) {R K γ : ℝ} (i : Fin m)
    (hR : 1 ≤ R) (hK : 0 < K) (hγ' : γ < 1 / 2)
    (hinj : Function.Injective (phi R i)) {x : Vec3} (hx : x ≠ center m i) :
    ∃ D : Vec3 →L[ℝ] Sym3 l,
      (∀ j, D (EuclideanSpace.single j 1) = H l (1 - γ) (gauge R K γ i x) j) ∧
      HasFDerivAt (component l R K γ i) (D.comp (fderiv ℝ (phi R i) x)) x ∧
      (‖x‖ < R ∨ 2 * R < ‖x‖ → fderiv ℝ (component l R K γ i) x = D) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hR' : 0 < R := by linarith
  have hc : 0 < scale K m := by unfold scale; positivity
  have hn := phi_ne_zero (by linarith : 1 / 2 ≤ R) i hinj hx
  have hd := hasFDerivAt_warped_model l (γ := γ) (scale K m)
    ((contDiff_phi hR' i).differentiable (by simp) x).hasFDerivAt hn
  refine ⟨_, fun j => congrArg (fun Z : PiLp 2 (fun _ : Fin 3 => Sym3 l) => Z j)
    (scaled_gradient_eq_H_radialGauge l hc hγ' hn), hd, ?_⟩
  intro h
  have heq : fderiv ℝ (phi R i) x = ContinuousLinearMap.id ℝ Vec3 := by
    rcases h with hi | ho
    · have hs : HasFDerivAt (fun z => z - center m i) (ContinuousLinearMap.id ℝ Vec3) x := by
        simpa only [sub_zero, Pi.sub_def, id_eq] using
          (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (center m i) x)
      apply HasFDerivAt.fderiv
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt (x := x) (Iio_mem_nhds hi)] with z hz
      exact warpedTranslation_of_norm_le hR' (fun _ ht => CellCutoff.chi_eq_one ht.2) _
        (mem_Iio.mp hz).le
    · have he : phi R i =ᶠ[𝓝 x] id := by
        filter_upwards [continuous_norm.continuousAt (x := x) (Ioi_mem_nhds ho)] with z hz
        exact warpedTranslation_of_le_norm hR' (fun _ ht => CellCutoff.chi_eq_zero ht) _
          (mem_Ioi.mp hz).le
      rw [he.fderiv_eq, fderiv_id]
  exact hd.fderiv.trans (by rw [heq]; rfl)

/-- The exact level ball, its radius and the two unwarped formulas on it. -/
theorem gauge_level_formulas {m : ℕ} (hm : 2 ≤ m) (i : Fin m) {R K γ t : ℝ}
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (ht : 1 / 2 ≤ t)
    (hinj : Function.Injective (phi R i)) :
    let r := (t * K * Real.sqrt m) ^ (-1 / γ)
    r ≤ 1 / (16 * m : ℝ) ∧
    {x | x ≠ center m i ∧ t ≤ rho R K γ i x} = closedBall (center m i) r \ {center m i} ∧
    ∀ x ∈ closedBall (center m i) r \ {center m i},
      gauge R K γ i x = radialGauge (scale K m) γ (x - center m i) ∧
      rho R K γ i x = ‖x - center m i‖ ^ (-γ) / (K * Real.sqrt m) := by
  intro r
  have hr := gauge_radius_le hm hK hγ hγ' ht
  refine ⟨hr, rho_superlevel_eq hm hR hK hγ hγ' ht i hinj, ?_⟩
  intro x hx
  have hn : ‖x‖ < 1 := mem_ball_zero_iff.mp (center_closedBall_subset_unit i hr hx.1)
  have he : phi R i x = x - center m i :=
    warpedTranslation_of_norm_le (by linarith : 0 < R)
      (fun _ ht => CellCutoff.chi_eq_one ht.2) _ (hn.le.trans hR)
  have hk : 0 < K := by linarith
  have hm' : 0 < m := by omega
  have hc : 0 < scale K m := by unfold scale; positivity
  rw [rho, gauge, he, norm_radialGauge hc γ (sub_ne_zero.mpr hx.2), scale, div_eq_mul_inv]
  exact ⟨rfl, mul_comm _ _⟩

/-- Geometry and the numerical separation bound at the threshold 1/2. -/
theorem gauge_half_level_separation {m : ℕ} (hm : 2 ≤ m)
    {K γ : ℝ} (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    let r := ((1 / 2 : ℝ) * K * Real.sqrt m) ^ (-1 / γ)
    (∀ i : Fin m, closedBall (center m i) r ⊆ ball 0 1) ∧
    Pairwise (fun i j : Fin m => Disjoint (closedBall (center m i) r)
      (closedBall (center m j) r)) ∧
    ∀ (i : Fin m) (x : Vec3), (x ∈ closedBall (center m i) r ∨
      ∀ j, dist x (center m i) ≤ dist x (center m j)) →
      (∀ j : Fin m, j ≠ i →
        |(i.val : ℝ) - (j.val : ℝ)| / (4 * m : ℝ) ≤ dist x (center m j)) ∧
      (1 / (m : ℝ)) * (∑ j ∈ Finset.univ.erase i, 1 / dist x (center m j) ^ (2 * γ)) ≤
        8 / (1 - 2 * γ) := by
  intro r
  have hr : r ≤ 1 / (16 * m : ℝ) := gauge_radius_le hm hK hγ hγ' le_rfl
  exact ⟨fun i => center_closedBall_subset_unit i hr,
    fun _ _ h => center_closedBall_disjoint h hr hr,
    fun i _ hx => gauge_separation i hγ hγ' (hx.imp_left (fun h => closedBall_subset_closedBall hr h))⟩

end FatSingularSets.CellMap
