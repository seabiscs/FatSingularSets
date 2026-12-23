module

public import FatSingularSets.CellMap
public import FatSingularSets.CellGluing
public import FatSingularSets.GaugeIteration
public import FatSingularSets.IterationSeries

@[expose] public section

/-!
# The collar identity for insertion of rescaled cells

The equality (collar) follows from the interior and exterior formulas for V
and the homogeneity of the model map.
-/

open Filter Metric Set
open scoped ENNReal Topology

namespace FatSingularSets.CellMap

open ModelMap (Vec3 g)
open CellCutoff (center branchBasis branchMean transitionScale etaFrozen)
open CellQuadratic (Target scalarBlocks)

variable {m : ℕ}

/-- The affine correction (affine) contributed by the frozen background and marker. -/
noncomputable def affineCorrection (l : ℕ) (R K γ T ε μ r : ℝ) (i : Fin m) (y : Vec3) :
    Target l m :=
  WithLp.toLp 2 (background l R K γ i (center m i),
    (μ * etaFrozen (transitionScale T ε) * r) • scalarBlocks (branchBasis i) y)

/-- The collar equality when the original point is in the exterior regime
and the displaced point lies in the terminal regime of its centre. -/
theorem V_collar (l : ℕ) {R K γ T ε μ r Λ : ℝ} (hm : 2 ≤ m)
    (hR : 1 ≤ R) (hK : 8 ≤ K) (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hT : 1 / 2 ≤ T) (hε : 0 < ε) (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ j : Fin m, Function.Injective (phi R j)) (i : Fin m) {y : Vec3}
    (hr₀ : 0 < r) (hscale : r ^ (1 - γ) * (Real.sqrt m)⁻¹ = r * Λ)
    (hy : 2 * R ≤ ‖y‖)
    (hpoint : ∀ j : Fin m, center m i + r • y ≠ center m j)
    (hr : 2 * transitionScale T ε ≤ rho R K γ i (center m i + r • y)) :
    V l m R K γ T ε μ (center m i + r • y) =
      affineCorrection l R K γ T ε μ r i y + (r * Λ) • V l m R K γ T ε μ y := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hc : scale K m ≤ 1 / 2 := by
    have hsq : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
    have hmul : 2 ≤ K * Real.sqrt m := by nlinarith only [hK, hsq]
    rw [scale]
    exact (inv_le_comm₀ (by positivity) (by linarith only [hmul])).2 (by simpa using hmul)
  have hK₀ : 0 < K := by linarith only [hK]
  have hR₀ : 0 < R := by linarith only [hR]
  have hy₀ : 1 ≤ ‖y‖ := by linarith only [hR, hy]
  have hβ : 0 < 1 - γ := by linarith only [hγ']
  rw [V_inner_of_gauge l hm hR hK hγ hγ' hT hε hS hφ i hpoint hr,
    V_outer l m hR₀ hK₀ hγ.le hT hy hy₀ hc, affineCorrection,
    add_sub_cancel_left, ModelMap.g_smul l hβ hr₀.le, smul_smul]
  apply (WithLp.ofLp_injective (p := 2))
  apply Prod.ext
  · change background l R K γ i (center m i) + _ = background l R K γ i (center m i) + _
    congr 1
    apply PiLp.ext
    intro j
    change branchMean m j • ((scale K m * r ^ (1 - γ)) • g l (1 - γ) y) =
      (r * Λ) • (branchMean m j • (K⁻¹ • g l (1 - γ) y))
    have h : scale K m * r ^ (1 - γ) = r * Λ * K⁻¹ := by
      rw [scale, mul_inv]
      calc
        _ = (r ^ (1 - γ) * (Real.sqrt m)⁻¹) * K⁻¹ := by ring
        _ = _ := by rw [hscale]
    simp only [h, smul_smul]
    congr 1
    ring
  · change (μ * etaFrozen (transitionScale T ε)) • scalarBlocks (branchBasis i) (r • y) =
      (μ * etaFrozen (transitionScale T ε) * r) • scalarBlocks (branchBasis i) y +
        (r * Λ) • 0
    rw [smul_zero, add_zero]
    apply PiLp.ext
    intro j
    simp only [scalarBlocks, PiLp.smul_apply, smul_smul]
    ring_nf

/-- The smooth model with its singularity cut off, U₀ in Section 6. -/
noncomputable def initialProfile (l m : ℕ) (R K γ : ℝ) (x : Vec3) : Target l m :=
  WithLp.toLp 2 ((1 - CellCutoff.chi (‖x‖ / R)) •
    scalarBlocks (branchMean m) (K⁻¹ • g l (1 - γ) x), 0)

theorem initialProfile_eq_zero {l m : ℕ} {R K γ : ℝ} (hR : 0 < R)
    {x : Vec3} (hx : ‖x‖ ≤ R) : initialProfile l m R K γ x = 0 := by
  have hc : ‖x‖ / R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using hx)
  rw [initialProfile, CellCutoff.chi_eq_one hc, sub_self, zero_smul]
  rfl

theorem initialProfile_eq_V_outer (l m : ℕ) {R K γ T ε μ : ℝ} (hR : 0 < R)
    (hK : 0 < K) (hγ : 0 ≤ γ) (hT : 1 / 2 ≤ T) {x : Vec3} (hx : 2 * R ≤ ‖x‖)
    (hx₁ : 1 ≤ ‖x‖) (hc : scale K m ≤ 1 / 2) :
    initialProfile l m R K γ x = V l m R K γ T ε μ x := by
  rw [initialProfile, CellCutoff.chi_eq_zero ((le_div_iff₀ hR).mpr hx), sub_zero,
    one_smul, V_outer l m hR hK hγ hT hx hx₁ hc]

theorem contDiff_initialProfile (l m : ℕ) {R : ℝ} (hR : 0 < R) (K γ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (initialProfile l m R K γ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : Target l m))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hR] with y hy
    exact initialProfile_eq_zero hR (by
      simpa only [Metric.mem_ball, dist_zero_right] using (show dist y 0 < R from hy).le)
  · have hg := (ModelMap.contDiffOn_g l (1 - γ) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)
    have hnorm : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : Vec3 => ‖y‖ / R) x :=
      (contDiffAt_id.norm ℝ hx).div_const R
    have hc := (contDiffAt_const (c := (1 : ℝ))).sub
      (CellCutoff.contDiff_chi.contDiffAt.comp x hnorm)
    have hp : ContDiffAt ℝ (↑(⊤ : ℕ∞))
        (fun y => scalarBlocks (branchMean m) (K⁻¹ • g l (1 - γ) y)) x := by
      rw [← contDiffWithinAt_univ]
      apply contDiffWithinAt_piLp' 2
      intro i
      exact ((hg.const_smul K⁻¹).const_smul (branchMean m i)).contDiffWithinAt
    exact WithLp.contDiff_toLp.contDiffAt.comp x
      ((hc.smul hp).prodMk (contDiffAt_const (c := (0 : CellQuadratic.MarkerTarget m))))

/-- The preimage coordinates in the i-th replacement ball. -/
noncomputable def replacementCoordinate (r : ℝ) (i : Fin m) (x : Vec3) : Vec3 :=
  r⁻¹ • (x - center m i)

theorem replacementCoordinate_image {r : ℝ} (hr : 0 < r) (i : Fin m) (y : Vec3) :
    replacementCoordinate r i (center m i + r • y) = y := by
  rw [replacementCoordinate, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem contDiff_replacementCoordinate {n : WithTop ℕ∞} (r : ℝ) (i : Fin m) :
    ContDiff ℝ n (replacementCoordinate r i) :=
  (contDiff_id.sub (contDiff_const (c := center m i))).const_smul _

private theorem contDiff_affineCorrection (l : ℕ) {n : WithTop ℕ∞}
    (R K γ T ε μ r : ℝ) (i : Fin m) :
    ContDiff ℝ n (affineCorrection l R K γ T ε μ r i) := by
  have h : ContDiff ℝ n (fun y : Vec3 => scalarBlocks (branchBasis i) y) := by
    apply contDiff_piLp' 2
    intro j
    exact contDiff_id.const_smul _
  exact WithLp.contDiff_toLp.comp
    (contDiff_const.prodMk (h.const_smul (μ * etaFrozen (transitionScale T ε) * r)))

/-- The first replacement U₁ from (defU1). -/
noncomputable def firstReplacement (l m : ℕ) (R K γ T ε μ r Λ : ℝ) : Vec3 → Target l m :=
  replaceOnCells (fun i : Fin m => {x | ‖replacementCoordinate r i x‖ < 4 * R})
    (V l m R K γ T ε μ) (fun i x =>
      affineCorrection l R K γ T ε μ r i (replacementCoordinate r i x) +
        (r * Λ) • initialProfile l m R K γ (replacementCoordinate r i x))

/-- The first replacement is globally smooth and agrees with V on the
complement of the smaller closed balls, using the collar equality. -/
theorem firstReplacement_smooth (l m : ℕ) {R K γ T ε μ r Λ : ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hγ : 0 ≤ γ) (hT : 1 / 2 ≤ T) (hε : 0 ≤ ε)
    (hr : 0 < r) (hc : scale K m ≤ 1 / 2)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hdisj : Pairwise fun i j : Fin m =>
      Disjoint {x | ‖replacementCoordinate r i x‖ < 4 * R}
        {x | ‖replacementCoordinate r j x‖ < 4 * R})
    (hcollar : ∀ i : Fin m, ∀ y : Vec3, 2 * R ≤ ‖y‖ → ‖y‖ < 4 * R →
      V l m R K γ T ε μ (center m i + r • y) =
        affineCorrection l R K γ T ε μ r i y + (r * Λ) • V l m R K γ T ε μ y) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (firstReplacement l m R K γ T ε μ r Λ) ∧
      EqOn (firstReplacement l m R K γ T ε μ r Λ) (V l m R K γ T ε μ)
        (⋃ i : Fin m, {x | ‖replacementCoordinate r i x‖ ≤ 2 * R})ᶜ := by
  let U (i : Fin m) : Set Vec3 := {x | ‖replacementCoordinate r i x‖ < 4 * R}
  let C (i : Fin m) : Set Vec3 := {x | ‖replacementCoordinate r i x‖ ≤ 2 * R}
  have hR₀ : 0 < R := by linarith only [hR]
  have hcoord (i : Fin m) : Continuous (replacementCoordinate r i) :=
    (contDiff_replacementCoordinate (n := 0) r i).continuous
  have hU (i : Fin m) : IsOpen (U i) := isOpen_lt (hcoord i).norm continuous_const
  have hC : IsClosed (⋃ i, C i) :=
    isClosed_iUnion_of_finite fun i => isClosed_le (hcoord i).norm continuous_const
  have hsub (i : Fin m) : C i ⊆ U i := by
    intro x hx
    exact (show ‖replacementCoordinate r i x‖ ≤ 2 * R from hx).trans_lt (by linarith)
  have hV : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (V l m R K γ T ε μ) (⋃ i, C i)ᶜ := by
    apply contDiffOn_V l m hR₀ hK (by linarith only [hT]) hε
    intro x hx i
    apply phi_ne_zero (by linarith only [hR]) i (hφ i)
    intro he
    apply hx (mem_iUnion_of_mem i ?_)
    change ‖replacementCoordinate r i x‖ ≤ 2 * R
    rw [he, replacementCoordinate, sub_self, smul_zero, norm_zero]
    positivity
  refine contDiff_replaceOnCells hU hC hsub hdisj hV (fun i => ?_) (fun i x hx => ?_)
  · exact (((contDiff_affineCorrection l R K γ T ε μ r i).add
      ((contDiff_initialProfile l m hR₀ K γ).const_smul (r * Λ))).comp
        (contDiff_replacementCoordinate r i)).contDiffOn
  · let y := replacementCoordinate r i x
    have hy : 2 * R ≤ ‖y‖ := le_of_lt (lt_of_not_ge hx.2)
    have hy' : ‖y‖ < 4 * R := hx.1
    have heq : center m i + r • y = x := by
      dsimp only [y, replacementCoordinate]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have h := hcollar i y hy hy'
    rw [heq] at h
    change affineCorrection l R K γ T ε μ r i y + (r * Λ) • initialProfile l m R K γ y = _
    rw [initialProfile_eq_V_outer l m hR₀ hK hγ hT hy (by linarith only [hR, hy]) hc, ← h]

/-- The first replacement at the paper's exact scaling parameters. -/
theorem firstReplacement_at_iteration_scales (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    ContDiff ℝ (↑(⊤ : ℕ∞)) U₁ ∧
      (∀ i : Fin m, ∀ y ∈ ball (0 : Vec3) (4 * R),
        U₁ (center m i + r • y) = affineCorrection l R K γ T ε μ r i y +
          (r * Λ) • U₀ y) ∧
      tsupport (U₁ - U₀) ⊆ closedBall (0 : Vec3) (2 * R) := by
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  have hr : 0 < r := by
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact Real.rpow_pos_of_pos hm₀ _
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hs, hα]
  have hγ' : γ < 1 / 2 := by dsimp only [γ]; linarith only [hα']
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hc : scale K m ≤ 1 / 2 := by
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hsq : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
    have hmul : 2 ≤ K * Real.sqrt m := by nlinarith only [hK, hsq]
    rw [scale]
    exact (inv_le_comm₀ (by positivity) (by linarith only [hmul])).2 (by simpa using hmul)
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hsmall, hsep⟩ := iteration_first_cells _ he hm hR hchoice₁
  let U (i : Fin m) : Set Vec3 := {x | ‖replacementCoordinate r i x‖ < 4 * R}
  have hU (i : Fin m) : U i ⊆ iterationCellMap r (center m) i '' closedBall 0 (4 * R) := by
    intro x hx
    refine ⟨replacementCoordinate r i x, ?_, ?_⟩
    · exact mem_closedBall_zero_iff.mpr (show ‖replacementCoordinate r i x‖ < 4 * R from hx).le
    · dsimp only [iterationCellMap, replacementCoordinate]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
  have hd : Pairwise fun i j : Fin m => Disjoint (U i) (U j) :=
    fun i j hij => (hsep hij).mono (hU i) (hU j)
  have hscale : r ^ (1 - γ) * (Real.sqrt m)⁻¹ = r * Λ := by
    rw [← div_eq_mul_inv]
    exact (iteration_scales hs hα' hm).2.2.1.symm
  have hrad := four_mul_lt_iterationGaugeRadius hK₀ (by linarith only [hS]) hγ hR₀ hchoice₂
  have hcollar (i : Fin m) (y : Vec3) (hy : 2 * R ≤ ‖y‖) (hy' : ‖y‖ < 4 * R) :
      V l m R K γ T ε μ (center m i + r • y) =
        affineCorrection l R K γ T ε μ r i y + (r * Λ) • V l m R K γ T ε μ y := by
    have hρ := rho_self hs hα hα' hm hR₁ hK (by linarith only [hS]) i (hφ i)
      (by linarith only [hR, hy]) (hy'.trans hrad).le
    exact V_collar l hm hR₁ hK hγ hγ' hT hε hS hφ i hr hscale hy hρ.2.2 hρ.2.1
  have h₁ := firstReplacement_smooth l m hR₁ hK₀ hγ.le hT hε.le hr hc hφ hd hcollar
  refine ⟨h₁.1, ?_, ?_⟩
  · intro i y hy
    change replaceOnCells U _ _ _ = _
    have hUmem : center m i + r • y ∈ U i := by
      change ‖replacementCoordinate r i (center m i + r • y)‖ < 4 * R
      rw [replacementCoordinate_image hr i]
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    rw [replaceOnCells_of_mem hd hUmem, replacementCoordinate_image hr i]
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    by_contra! h
    have h₀ : 1 ≤ ‖x‖ := by linarith only [hR, h]
    have hOut : x ∉ ⋃ i, U i := by
      rintro hxU
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      have hh : ‖x‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hsmall i (hU i hi)
      linarith only [hh, h₀]
    have hR₂ : 2 * R ≤ ‖x‖ := h.le
    have heq := replaceOnCells_of_notMem
      (V := V l m R K γ T ε μ)
      (W := fun i z => affineCorrection l R K γ T ε μ r i (replacementCoordinate r i z) +
        (r * Λ) • initialProfile l m R K γ (replacementCoordinate r i z)) hOut
    apply hx
    change firstReplacement l m R K γ T ε μ r Λ x - initialProfile l m R K γ x = 0
    rw [initialProfile_eq_V_outer l m hR₀ hK₀ hγ.le hT hR₂ h₀ hc]
    exact sub_eq_zero.mpr heq

/-- The actual series of cell corrections belongs to W²ᵠ in the sufficient
range of Proposition 6.3. -/
theorem memW2p_cell_corrections (l m : ℕ) {s α R K T ε μ q : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    (hq : 1 ≤ q) (hq' : q < (3 - s) / (1 + α)) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let v₀ := firstReplacement l m R K γ T ε μ r Λ - initialProfile l m R K γ
    MemW2p (ENNReal.ofReal q) univ
      (fun x => ∑' k, iterationCorrection r (r * Λ) (center m) v₀ k x) := by
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg hm₁
    (div_neg_of_neg_of_pos (by norm_num) hs)).le
  have hΛ : 0 ≤ Λ := Real.rpow_nonneg hr.le _
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hsmall, hsep⟩ := iteration_first_cells _ he hm hR hchoice₁
  let B := closedBall (0 : Vec3) (2 * R)
  have hB (i : Fin m) : iterationCellMap r (center m) i '' B ⊆
      iterationCellMap r (center m) i '' closedBall 0 (4 * R) :=
    Set.image_mono (closedBall_subset_closedBall (by linarith only [hR]))
  have hinside (i : Fin m) : iterationCellMap r (center m) i '' B ⊆ B :=
    ((hB i).trans (hsmall i)).trans
      ((ball_subset_ball (by linarith only [hR] : (1 : ℝ) ≤ 2 * R)).trans ball_subset_closedBall)
  have hdisj : Pairwise fun i j : Fin m => Disjoint (iterationCellMap r (center m) i '' B)
      (iterationCellMap r (center m) j '' B) :=
    fun i j hij => (hsep hij).mono (hB i) (hB j)
  obtain ⟨h₁, _, hsupp⟩ := firstReplacement_at_iteration_scales l m hs hα hα' hm hR hK hT hε
    hS hφ hchoice₁ hchoice₂
  have h₀ := contDiff_initialProfile l m (by linarith only [hR]) K (s / 2 + α)
  have hv := (h₁.sub h₀).of_le (show (3 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from
    WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ ⊤ from le_top))
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hh₂ := (second_derivative_scale_lt_one_iff hs hα hm).mpr hq'
  apply memW2p_tsum_iterationCorrection_three hr hΛ (by simp) hinside hdisj hsupp
    (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure hsupp) hv hp ENNReal.ofReal_ne_top
  intro j hj
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hq)]
  have he : -(1 : ℝ) ≤ 1 - (j : ℝ) := by exact_mod_cast (show (-1 : ℤ) ≤ 1 - (j : ℤ) by omega)
  have hpow : r ^ (1 - (j : ℝ)) ≤ r⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ he
  apply lt_of_le_of_lt _ hh₂
  gcongr

end FatSingularSets.CellMap
