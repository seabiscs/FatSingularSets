module

public import FatSingularSets.CellCutoff
public import FatSingularSets.CellQuadratic
public import FatSingularSets.GaugeGeometry
public import FatSingularSets.WarpedGauge

@[expose] public section

/-!
# The replacement-cell map

The model components, backgrounds and markers in (gauge2) and (defV).
Lean's zero-based index (i) represents the paper's index (i+1).
-/

open Filter Metric Set
open scoped BigOperators NNReal

namespace FatSingularSets.CellMap

open ModelMap (Vec3 g)
open CellCutoff
open CellQuadratic (ConeTarget MarkerTarget Target scalarBlocks)

variable {m : ℕ}

/-- The factor replacing division by the gauge denominator. -/
noncomputable def scale (K : ℝ) (m : ℕ) : ℝ := (K * Real.sqrt m)⁻¹

/-- The warped translation at centre i. -/
noncomputable def phi (R : ℝ) (i : Fin m) (x : Vec3) : Vec3 :=
  warpedTranslation chi R (CellCutoff.center m i) x

/-- The warped translations are smooth globally. -/
theorem contDiff_phi {R : ℝ} (hR : 0 < R) (i : Fin m) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (phi R i) :=
  contDiff_warpedTranslation hR contDiff_chi (fun _ ht => chi_eq_one ht.2) (CellCutoff.center m i)

theorem phi_center {R : ℝ} (hR : 1 / 2 ≤ R) (i : Fin m) :
    phi R i (CellCutoff.center m i) = 0 := by
  rw [phi, warpedTranslation_of_norm_le (by linarith only [hR])
      (fun _ ht => chi_eq_one ht.2) _ ((norm_center_le i).trans hR), sub_self]

/-- A fixed radius works for every number of centres in the bijectivity
argument for the warped translations. -/
theorem exists_warpRadius : ∃ R₀ : ℝ, 8 ≤ R₀ ∧
    ∀ (R : ℝ), R₀ ≤ R → ∀ {m : ℕ} (i : Fin m), Function.Bijective (phi R i) := by
  obtain ⟨B, _, hB, _, hb, _⟩ := chi_derivatives_bounded
  let C : ℝ≥0 := ⟨B, hB⟩
  have hc : LipschitzWith C chi := by
    refine lipschitzWith_of_nnnorm_deriv_le (contDiff_chi.differentiable (by simp)) ?_
    intro x
    exact_mod_cast (show ‖deriv chi x‖ ≤ B by rw [Real.norm_eq_abs]; exact hb x)
  refine ⟨max 8 B, le_max_left _ _, ?_⟩
  intro R hR m i
  have hR₈ : 8 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := by linarith only [hR₈]
  have hBR : B ≤ R := (le_max_right _ _).trans hR
  apply bijective_sub_contraction (L := (1 / 2 : ℝ≥0)) (by norm_num)
  apply lipschitz_warped_offset hR₀ hc
  change B * ‖CellCutoff.center m i‖ / R ≤ 1 / 2
  apply (div_le_iff₀ hR₀).mpr
  calc
    _ ≤ B * (1 / 2) := mul_le_mul_of_nonneg_left (norm_center_le i) hB
    _ ≤ _ := by linarith only [hBR]

theorem phi_ne_zero {R : ℝ} (hR : 1 / 2 ≤ R) (i : Fin m)
    (hφ : Function.Injective (phi R i)) {x : Vec3} (hx : x ≠ CellCutoff.center m i) :
    phi R i x ≠ 0 := by
  intro h
  exact hx (hφ (h.trans (phi_center hR i).symm))

noncomputable def gauge (R K γ : ℝ) (i : Fin m) (x : Vec3) : Vec3 :=
  radialGauge (scale K m) γ (phi R i x)

noncomputable def rho (R K γ : ℝ) (i : Fin m) (x : Vec3) : ℝ :=
  ‖gauge R K γ i x‖

/-- The gauge norm in (rhoi). -/
theorem rho_eq {R K γ : ℝ} (hR : 1 / 2 ≤ R) (hK : 0 < K) (i : Fin m)
    (hφ : Function.Injective (phi R i)) {x : Vec3} (hx : x ≠ CellCutoff.center m i) :
    rho R K γ i x = 1 / (K * Real.sqrt m * ‖phi R i x‖ ^ γ) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < scale K m := by dsimp only [scale]; positivity
  rw [rho, gauge, norm_radialGauge hc γ (phi_ne_zero hR i hφ hx), scale,
    Real.rpow_neg (norm_nonneg _), ← mul_inv, one_div]

/-- The superlevel sets in (balls) for the actual warped gauge. -/
theorem rho_superlevel_eq {R K γ t : ℝ} (hm : 2 ≤ m)
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (ht : 1 / 2 ≤ t)
    (i : Fin m) (hφ : Function.Injective (phi R i)) :
    {x | x ≠ CellCutoff.center m i ∧ t ≤ rho R K γ i x} =
      closedBall (CellCutoff.center m i) ((t * K * Real.sqrt m) ^ (-1 / γ)) \
        {CellCutoff.center m i} := by
  rw [← gauge_superlevel_eq_punctured_closedBall hm i (phi R i) hφ ?_ hK hγ hγ' ht]
  · ext x
    change x ≠ CellCutoff.center m i ∧ _ ↔ x ≠ CellCutoff.center m i ∧ _
    apply and_congr_right
    intro hx
    rw [rho_eq (by linarith only [hR]) (by linarith only [hK]) i hφ hx]
  · intro x hx
    have hn : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact warpedTranslation_of_norm_le (by linarith only [hR]) (fun _ ht => chi_eq_one ht.2)
      (CellCutoff.center m i) (hn.le.trans hR)

noncomputable def component (l : ℕ) (R K γ : ℝ) (i : Fin m) (x : Vec3) : ModelMap.Sym3 l :=
  scale K m • g l (1 - γ) (phi R i x)

/-- All model components other than the one at the indicated centre. -/
noncomputable def background (l : ℕ) (R K γ : ℝ) (i : Fin m) (x : Vec3) : ConeTarget l m :=
  ∑ j ∈ Finset.univ.erase i, scalarBlocks (branchBasis j) (component l R K γ j x)

noncomputable def coneSummand (l : ℕ) (R K γ T ε : ℝ) (i : Fin m) (x : Vec3) : ConeTarget l m :=
  scalarBlocks (directionClock i T ε (rho R K γ i x)) (component l R K γ i x) -
    zeta (rho R K γ i x) • (background l R K γ i x - background l R K γ i (CellCutoff.center m i))

noncomputable def markerSummand (R K γ T ε : ℝ) (i : Fin m) (x : Vec3) : MarkerTarget m :=
  eta (transitionScale T ε) (rho R K γ i x) • scalarBlocks (branchBasis i) (x - CellCutoff.center m i)

/-- The cell map on the complement of the centres. -/
noncomputable def V (l m : ℕ) (R K γ T ε μ : ℝ) (x : Vec3) : Target l m :=
  WithLp.toLp 2 ((∑ i : Fin m, coneSummand l R K γ T ε i x),
    μ • ∑ i : Fin m, markerSummand R K γ T ε i x)

theorem coneSummand_of_rho_le_half (l : ℕ) {R K γ T ε : ℝ} (hT : 1 / 2 ≤ T)
    (i : Fin m) (x : Vec3) (hx : rho R K γ i x ≤ 1 / 2) :
    coneSummand l R K γ T ε i x = scalarBlocks (branchBasis i) (component l R K γ i x) := by
  rw [coneSummand, directionClock_eq_basis i (hx.trans hT), zeta_eq_zero hx, zero_smul, sub_zero]

theorem markerSummand_of_rho_le_half {R K γ T ε : ℝ}
    (i : Fin m) (x : Vec3) (hx : rho R K γ i x ≤ 1 / 2) :
    markerSummand R K γ T ε i x = 0 := by
  rw [markerSummand, eta_eq_zero hx, zero_smul]

/-- The outside formula (Vout), including the boundaries of the cutoff balls. -/
theorem V_of_all_rho_le_half (l m : ℕ) {R K γ T ε μ : ℝ} (hT : 1 / 2 ≤ T) (x : Vec3)
    (hx : ∀ i : Fin m, rho R K γ i x ≤ 1 / 2) :
    V l m R K γ T ε μ x =
      WithLp.toLp 2 ((∑ j : Fin m, scalarBlocks (branchBasis j) (component l R K γ j x)), 0) := by
  simp only [V, coneSummand_of_rho_le_half l hT _ x (hx _),
    markerSummand_of_rho_le_half _ x (hx _), Finset.sum_const_zero, smul_zero]

/-- Formula (Vin) inside a single active cutoff ball. -/
theorem V_of_other_rho_le_half (l : ℕ) {R K γ T ε μ : ℝ} (hT : 1 / 2 ≤ T)
    (i : Fin m) (x : Vec3) (hx : ∀ j : Fin m, j ≠ i → rho R K γ j x ≤ 1 / 2) :
    V l m R K γ T ε μ x =
      WithLp.toLp 2 (coneSummand l R K γ T ε i x + background l R K γ i x,
        μ • markerSummand R K γ T ε i x) := by
  classical
  have hc : (∑ j ∈ Finset.univ.erase i, coneSummand l R K γ T ε j x) = background l R K γ i x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact coneSummand_of_rho_le_half l hT j x (hx j (Finset.ne_of_mem_erase hj))
  have hm : (∑ j : Fin m, markerSummand R K γ T ε j x) = markerSummand R K γ T ε i x := by
    refine Finset.sum_eq_single i (fun j _ hj => markerSummand_of_rho_le_half j x (hx j hj)) ?_
    simp
  rw [V, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hc, hm]

private theorem sum_basis_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (p : W) :
    (∑ i : Fin m, scalarBlocks (branchBasis i) p) = WithLp.toLp 2 (fun _ : Fin m => p) := by
  classical
  apply PiLp.ext
  intro j
  let e := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => W) j
  change e (∑ i : Fin m, scalarBlocks (branchBasis i) p) = p
  rw [map_sum, Finset.sum_eq_single j]
  · simp [e, scalarBlocks, branchBasis_apply]
  · intro i _ hi
    simp [e, scalarBlocks, branchBasis_apply, hi.symm]
  · simp

/-- The cell is smooth wherever none of its gauge denominators vanish. -/
theorem contDiffOn_V (l m : ℕ) {R K γ T ε μ : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hT : 0 < T) (hε : 0 ≤ ε) {s : Set Vec3}
    (hs : ∀ x ∈ s, ∀ i : Fin m, phi R i x ≠ 0) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (V l m R K γ T ε μ) s := by
  have hρ (i : Fin m) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (rho R K γ i) s := by
    have hc : 0 < scale K m := by
      have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
      dsimp only [scale]
      positivity
    have hφ := (contDiff_phi hR i).contDiffOn (s := s)
    have h := (hφ.norm ℝ fun x hx => hs x hx i).rpow_const_of_ne
      (p := -γ) fun x hx => norm_ne_zero_iff.mpr (hs x hx i)
    refine ((contDiffOn_const (c := scale K m)).mul h).congr fun x hx => ?_
    exact norm_radialGauge hc γ (hs x hx i)
  have hg (i : Fin m) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (component l R K γ i) s := by
    have h := (ModelMap.contDiffOn_g l (1 - γ)).comp (contDiff_phi hR i).contDiffOn
      (fun x hx => hs x hx i)
    exact (contDiffOn_const (c := scale K m)).smul h
  have hρpos (i : Fin m) : MapsTo (rho R K γ i) s (Ioi 0) := by
    intro x hx
    apply norm_pos_iff.mpr
    apply radialGauge_ne_zero _ γ (hs x hx i)
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    dsimp only [scale]
    positivity
  have hblocks {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {a : Vec3 → EuclideanSpace ℝ (Fin m)} {p : Vec3 → W}
      (ha : ContDiffOn ℝ (↑(⊤ : ℕ∞)) a s) (hp : ContDiffOn ℝ (↑(⊤ : ℕ∞)) p s) :
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => scalarBlocks (a x) (p x)) s := by
    apply contDiffOn_piLp' 2
    intro j
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) j).contDiff.comp_contDiffOn ha).smul hp
  have hb (i : Fin m) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (background l R K γ i) s :=
    ContDiffOn.sum fun j _ => hblocks (contDiffOn_const (c := branchBasis j)) (hg j)
  have hcone (i : Fin m) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (coneSummand l R K γ T ε i) s := by
    have hd := (contDiffOn_directionClock i hT hε).comp (hρ i) (hρpos i)
    exact (hblocks hd (hg i)).sub
      ((contDiff_zeta.comp_contDiffOn (hρ i)).smul ((hb i).sub (contDiffOn_const (c := background l R K γ i (CellCutoff.center m i)))))
  have hmarker (i : Fin m) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (markerSummand R K γ T ε i) s :=
    ((contDiff_eta _).comp_contDiffOn (hρ i)).smul
      (hblocks (contDiffOn_const (c := branchBasis i))
        (contDiffOn_id.sub (contDiffOn_const (c := CellCutoff.center m i))))
  have hv₁ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => ∑ i : Fin m, coneSummand l R K γ T ε i x) s :=
    ContDiffOn.sum fun i _ => hcone i
  have hv₂ : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => ∑ i : Fin m, markerSummand R K γ T ε i x) s :=
    ContDiffOn.sum fun i _ => hmarker i
  have hv := hv₁.prodMk ((contDiffOn_const (c := μ)).smul hv₂)
  exact WithLp.contDiff_toLp.comp_contDiffOn hv

/-- The exact exterior profile (outer). -/
theorem V_outer (l m : ℕ) {R K γ T ε μ : ℝ} (hR : 0 < R) (hK : 0 < K) (hγ : 0 ≤ γ)
    (hT : 1 / 2 ≤ T) {x : Vec3} (hx : 2 * R ≤ ‖x‖) (hx₁ : 1 ≤ ‖x‖)
    (hc : scale K m ≤ 1 / 2) :
    V l m R K γ T ε μ x =
      WithLp.toLp 2 (scalarBlocks (branchMean m) (K⁻¹ • g l (1 - γ) x), 0) := by
  have hp (i : Fin m) : phi R i x = x :=
    warpedTranslation_of_le_norm hR (fun _ ht => chi_eq_zero ht) (CellCutoff.center m i) hx
  have hr (i : Fin m) : rho R K γ i x ≤ 1 / 2 := by
    have hs : 0 < scale K m := by
      have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
      dsimp only [scale]
      positivity
    have hx₀ : x ≠ 0 := by intro h; rw [h, norm_zero] at hx₁; norm_num at hx₁
    rw [rho, gauge, hp, norm_radialGauge hs γ hx₀]
    exact (mul_le_of_le_one_right hs.le
      (Real.rpow_le_one_of_one_le_of_nonpos hx₁ (neg_nonpos.mpr hγ))).trans hc
  rw [V_of_all_rho_le_half l m hT x hr]
  simp only [component, hp, sum_basis_smul]
  congr 1
  apply Prod.ext
  · apply PiLp.ext
    intro i
    change scale K m • g l (1 - γ) x = branchMean m i • (K⁻¹ • g l (1 - γ) x)
    rw [branchMean_apply, smul_smul, scale, mul_inv, mul_comm K⁻¹]
  · rfl

/-- The exact terminal expression (inner), given the active-centre inequalities. -/
theorem V_inner (l : ℕ) {R K γ T ε μ : ℝ} (hR : 0 < R) (hT : 1 / 2 ≤ T)
    (hε : 0 < ε) (hS : 1 ≤ transitionScale T ε)
    (i : Fin m) {x : Vec3} (hx : ‖x‖ ≤ R)
    (hr : 2 * transitionScale T ε ≤ rho R K γ i x)
    (hother : ∀ j : Fin m, j ≠ i → rho R K γ j x ≤ 1 / 2) :
    V l m R K γ T ε μ x = WithLp.toLp 2
      (background l R K γ i (CellCutoff.center m i) + scalarBlocks (branchMean m)
        (scale K m • g l (1 - γ) (x - CellCutoff.center m i)),
        (μ * etaFrozen (transitionScale T ε)) • scalarBlocks (branchBasis i) (x - CellCutoff.center m i)) := by
  have hp : phi R i x = x - CellCutoff.center m i :=
    warpedTranslation_of_norm_le hR (fun _ ht => chi_eq_one ht.2) (CellCutoff.center m i) hx
  have hr₁ : 1 ≤ rho R K γ i x := by linarith only [hS, hr]
  have hrS : transitionScale T ε ≤ rho R K γ i x := by linarith only [hS, hr]
  rw [V_of_other_rho_le_half l hT i x hother, coneSummand,
    directionClock_eq_mean i (by linarith only [hT]) hε hrS, zeta_eq_one hr₁,
    one_smul, component, hp, markerSummand, eta_eq_frozen hS hr, smul_smul]
  congr 2
  abel

/-- The terminal cell expression under the parameter and gauge hypotheses
of Lemma 4.3. -/
theorem V_inner_of_gauge (l : ℕ) {R K γ T ε μ : ℝ} (hm : 2 ≤ m) (hR : 1 ≤ R)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hT : 1 / 2 ≤ T)
    (hε : 0 < ε) (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ j : Fin m, Function.Injective (phi R j)) (i : Fin m) {x : Vec3}
    (hx : ∀ j : Fin m, x ≠ CellCutoff.center m j)
    (hr : 2 * transitionScale T ε ≤ rho R K γ i x) :
    V l m R K γ T ε μ x = WithLp.toLp 2
      (background l R K γ i (CellCutoff.center m i) + scalarBlocks (branchMean m)
        (scale K m • g l (1 - γ) (x - CellCutoff.center m i)),
        (μ * etaFrozen (transitionScale T ε)) •
          scalarBlocks (branchBasis i) (x - CellCutoff.center m i)) := by
  have ht : (1 / 2 : ℝ) ≤ rho R K γ i x := by linarith only [hS, hr]
  let r := ((1 / 2 : ℝ) * K * Real.sqrt m) ^ (-1 / γ)
  have hr₀ : r ≤ 1 / (16 * m : ℝ) := gauge_radius_le hm hK hγ hγ' le_rfl
  have hball (j : Fin m) (hj : 1 / 2 ≤ rho R K γ j x) :
      x ∈ closedBall (CellCutoff.center m j) r := by
    have h : x ∈ {y | y ≠ CellCutoff.center m j ∧ 1 / 2 ≤ rho R K γ j y} := ⟨hx j, hj⟩
    rw [rho_superlevel_eq hm hR hK hγ hγ' le_rfl j (hφ j)] at h
    exact h.1
  have hi := hball i ht
  have hxball := center_closedBall_subset_unit i hr₀ hi
  have hnorm : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hxball
  refine V_inner l (by linarith only [hR]) hT hε hS i (hnorm.le.trans hR) hr ?_
  intro j hj
  by_contra! h
  have hd := center_closedBall_disjoint hj.symm hr₀ hr₀
  exact Set.disjoint_left.mp hd hi (hball j h.le)


end FatSingularSets.CellMap
