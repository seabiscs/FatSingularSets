module

public import DeGiorgi.SobolevPoincare
public import FatSingularSets.LowerBallIntegral
public import FatSingularSets.EnergyGap
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-! The Armstrong–Kempe Poincaré estimate on balls, connected to the vector
Sobolev predicates and the sharp exponent argument of this project. -/

/-!
Trial adapter between the distributional-gradient predicate of FatSingularSets
and the scalar Euclidean Sobolev witnesses used in Armstrong–Kempe.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace ContDiff

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The coordinate witness carries the same weak gradient as the supplied
continuous-linear-map-valued derivative. -/
noncomputable def MemW1pWitness.ofFatHasW1pGradient
    {p : ℝ≥0∞} {U : Set E} {u : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hu : FatSingularSets.HasW1pGradient p U u D) : MemW1pWitness p u U := by
  let G (x : E) : E := WithLp.toLp 2 (fun i => D x (EuclideanSpace.single i 1))
  refine ⟨hu.1, G, ?_, ?_⟩
  · intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp_memLp' hu.2.1
  · intro i φ hφs hφc hφU
    let v : E := EuclideanSpace.single i 1
    have h := hu.2.2.2.2 φ ⟨hφs, hφc, hφU⟩ v
    change (∫ x in U, u x * fderiv ℝ φ x v) = -(∫ x in U, D x v * φ x)
    have hleft : (∫ x in U, u x * fderiv ℝ φ x v) = ∫ x, fderiv ℝ φ x v • u x := by
      simp_rw [smul_eq_mul, mul_comm (fderiv ℝ φ _ v)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz := image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v)
        (fun h => hx (hφU (tsupport_fderiv_apply_subset ℝ v h)))
      change u x * fderiv ℝ φ x v = 0
      rw [hz, mul_zero]
    have hright : (∫ x in U, D x v * φ x) = ∫ x, φ x • D x v := by
      simp_rw [smul_eq_mul, mul_comm (φ _)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      change D x v * φ x = 0
      rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφU h)), mul_zero]
    rw [hleft, hright]
    linarith

omit [NeZero d] in
/-- The witness has exactly the operator norm of the original scalar derivative. -/
theorem MemW1pWitness.norm_ofFatHasW1pGradient
    {p : ℝ≥0∞} {U : Set E} {u : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hu : FatSingularSets.HasW1pGradient p U u D) (x : E) :
    ‖(MemW1pWitness.ofFatHasW1pGradient hu).weakGrad x‖ = ‖D x‖ := by
  let v : E := (InnerProductSpace.toDual ℝ E).symm (D x)
  have heq : (MemW1pWitness.ofFatHasW1pGradient hu).weakGrad x = v := by
    apply PiLp.ext
    intro i
    change D x (EuclideanSpace.single i 1) = v i
    have h : ⟪v, EuclideanSpace.single i 1⟫_ℝ = D x (EuclideanSpace.single i 1) :=
      InnerProductSpace.toDual_symm_apply
    simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using h.symm
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.norm_map (D x)


/-- For scalar functions, the unit-ball result gives the standard scale-correct
Poincaré bound on every Euclidean ball with the supplied weak derivative. -/
theorem poincare_ball_ofFatHasW1pGradient
    {p : ℝ} (hp : 1 ≤ p) {x₀ : E} {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hu : FatSingularSets.HasW1pGradient (ENNReal.ofReal p) (ball x₀ r) u D) :
    ∃ a : ℝ,
      eLpNorm (fun x => u x - a) (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) ≤
        ENNReal.ofReal (C_poinc_val d) * ENNReal.ofReal r *
          eLpNorm (fun x => ‖D x‖) (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) := by
  let B₁ := ball (0 : E) 1
  let T (z : E) := x₀ + r • z
  let a := ⨍ y in B₁, u (T y) ∂volume
  let w := MemW1pWitness.ofFatHasW1pGradient hu
  let w₁ := w.rescale_to_unitBall hr
  refine ⟨a, ?_⟩
  let q := ENNReal.ofReal p
  let k := ENNReal.ofReal (r⁻¹ ^ (d / q.toReal))
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hr) _)).ne'
  have scale (f : E → ℝ) :
      eLpNorm (fun z => f (T z)) q (volume.restrict B₁) =
        k * eLpNorm f q (volume.restrict (ball x₀ r)) :=
    eLpNorm_rescale_to_unitBall hr (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top
  have hg (z : E) : ‖w₁.weakGrad z‖ = r • ‖D (T z)‖ := by
    change ‖r • w.weakGrad (T z)‖ = _
    rw [norm_smul, MemW1pWitness.norm_ofFatHasW1pGradient hu, Real.norm_of_nonneg hr.le, smul_eq_mul]
  have h := poincare_unitBall_W1p_public_of_one_le hp w₁
  change eLpNorm (fun z => (fun x => u x - a) (T z)) q (volume.restrict B₁) ≤
    ENNReal.ofReal (C_poinc_val d) * eLpNorm (fun z => ‖w₁.weakGrad z‖) q (volume.restrict B₁) at h
  simp_rw [hg] at h
  rw [show (fun z => r • ‖D (T z)‖) = r • (fun z => ‖D (T z)‖) from rfl,
    eLpNorm_const_smul, scale (fun x => u x - a), scale (fun x => ‖D x‖)] at h
  apply (ENNReal.mul_le_mul_iff_right hk ENNReal.ofReal_ne_top).1
  rw [Real.enorm_eq_ofReal hr.le] at h
  exact h.trans_eq (by ac_rfl)


set_option maxHeartbeats 1000000 in
/-- The same ball estimate for finite-dimensional vector-valued maps, including
the continuous-linear-map carrier of the manuscript's gradients. -/
theorem poincare_ball_vector_ofFatHasW1pGradient
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {p : ℝ}, 1 ≤ p → ∀ {x₀ : E} {r : ℝ}, 0 < r →
      ∀ {u : E → Y} {D : E → E →L[ℝ] Y},
        FatSingularSets.HasW1pGradient (ENNReal.ofReal p) (ball x₀ r) u D →
        ∃ a : Y,
          eLpNorm (fun x => u x - a) (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) ≤
            C * ENNReal.ofReal r * eLpNorm D (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) := by
  let ι := Fin (Module.finrank ℝ Y)
  let b := Module.finBasis ℝ Y
  let L (j : ι) := (b.coord j).toContinuousLinearMap
  let C₀ := ENNReal.ofReal (C_poinc_val d)
  let Cj (j : ι) : ℝ≥0∞ := ‖b j‖ₑ * C₀ * ‖L j‖ₑ
  let C := ∑ j, Cj j
  have hC : C ≠ ⊤ :=
    ((ENNReal.sum_lt_top).2 fun j _ => (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top) enorm_ne_top).lt_top).ne
  refine ⟨C, hC, ?_⟩
  intro p hp x₀ r hr u D hu
  let U := ball x₀ r
  let μ : Measure E := volume.restrict U
  let q := ENNReal.ofReal p
  let u' (j : ι) (x : E) := L j (u x)
  let D' (j : ι) (x : E) := (L j).comp (D x)
  have hu' (j : ι) : FatSingularSets.HasW1pGradient q U (u' j) (D' j) := by
    refine ⟨(L j).comp_memLp' hu.1, ?_, hu.2.2.clm_comp (L j)⟩
    exact (ContinuousLinearMap.compL ℝ E Y ℝ (L j)).comp_memLp' hu.2.1
  have hex (j : ι) :=
    poincare_ball_ofFatHasW1pGradient hp hr (hu' j)
  choose a ha using hex
  refine ⟨∑ j, a j • b j, ?_⟩
  let f (j : ι) (x : E) := (u' j x - a j) • b j
  have heq : (fun x => u x - ∑ j, a j • b j) = ∑ j, f j := by
    funext x
    rw [Finset.sum_apply]
    have hx : u x = ∑ j, u' j x • b j := (b.sum_repr (u x)).symm
    rw [hx, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (sub_smul _ _ _).symm
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf (j : ι) : MemLp (f j) q μ := by
    let B : ℝ →L[ℝ] Y := ContinuousLinearMap.toSpanSingleton ℝ (b j)
    exact B.comp_memLp' ((hu' j).1.sub (memLp_const (a j)))
  have hq : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hDj (j : ι) : eLpNorm (fun x => ‖D' j x‖) q μ ≤ ‖L j‖ₑ * eLpNorm D q μ := by
    calc
      _ ≤ eLpNorm (‖L j‖ • (fun x => ‖D x‖)) q μ := by
        apply eLpNorm_mono_ae_real (hu' j).2.1.aestronglyMeasurable.norm
        apply Eventually.of_forall
        intro x
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (L j).opNorm_comp_le (D x)
      _ = _ := by rw [eLpNorm_const_smul, enorm_norm, eLpNorm_norm D hu.2.1.aestronglyMeasurable]
  have hfj (j : ι) : eLpNorm (f j) q μ ≤ Cj j * ENNReal.ofReal r * eLpNorm D q μ := by
    have hfnorm (x : E) : ‖f j x‖ = ‖b j‖ * ‖u' j x - a j‖ := by
      rw [show f j x = (u' j x - a j) • b j from rfl, norm_smul, mul_comm]
    have hmeas : AEStronglyMeasurable (fun x => u' j x - a j) μ :=
      (hu' j).1.aestronglyMeasurable.sub aestronglyMeasurable_const
    calc
      eLpNorm (f j) q μ = ‖b j‖ₑ * eLpNorm (fun x => u' j x - a j) q μ := by
        rw [← eLpNorm_norm (f j) (hf j).aestronglyMeasurable, show (fun x => ‖f j x‖) =
          ‖b j‖ • (fun x => ‖u' j x - a j‖) from funext hfnorm,
          eLpNorm_const_smul, enorm_norm, eLpNorm_norm _ hmeas]
      _ ≤ ‖b j‖ₑ * (C₀ * ENNReal.ofReal r * eLpNorm (fun x => ‖D' j x‖) q μ) := by
        gcongr
        exact ha j
      _ ≤ ‖b j‖ₑ * (C₀ * ENNReal.ofReal r * (‖L j‖ₑ * eLpNorm D q μ)) := by
        gcongr
        exact hDj j
      _ = _ := by dsimp only [Cj]; ac_rfl
  change eLpNorm _ q μ ≤ C * ENNReal.ofReal r * eLpNorm D q μ
  rw [heq]
  calc
    _ ≤ ∑ j, eLpNorm (f j) q μ :=
      eLpNorm_sum_le (μ := μ) (f := f) hq
    _ ≤ ∑ j, Cj j * ENNReal.ofReal r * eLpNorm D q μ :=
      Finset.sum_le_sum fun j _ => hfj j
    _ = _ := by simp only [C, Finset.sum_mul]


private theorem integral_norm_rpow_eq_eLpNorm_toReal_rpow
    {X Z : Type*} [MeasurableSpace X] [NormedAddCommGroup Z]
    {μ : Measure X} {p : ℝ} (hp : 0 < p) {f : X → Z}
    (hf : AEStronglyMeasurable f μ) :
    (∫ x, ‖f x‖ ^ p ∂μ) = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
    ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hf.norm)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [lintegral_rpow_norm_eq_eLpNorm_pow hp hf, ENNReal.toReal_rpow]

/-- Integral version of the trial ball Poincaré bridge, with a positive real
constant independent of the ball and of the input Sobolev map. -/
theorem poincare_ball_vector_integral_ofFatHasW1pGradient
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : E} {r : ℝ}, 0 < r →
      ∀ {u : E → Y} {D : E → E →L[ℝ] Y},
        FatSingularSets.HasW1pGradient (ENNReal.ofReal p) (ball x₀ r) u D →
        ∃ a : Y,
          (∫ x in ball x₀ r, ‖u x - a‖ ^ p) ≤
            C * r ^ p * (∫ x in ball x₀ r, ‖D x‖ ^ p) := by
  obtain ⟨C, hC, h⟩ := poincare_ball_vector_ofFatHasW1pGradient (d := d) Y
  let C' := max 1 (C.toReal ^ p)
  refine ⟨C', zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x₀ r hr u D hu
  obtain ⟨a, ha⟩ := h hp hr hu
  let μ : Measure E := volume.restrict (ball x₀ r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu_a : MemLp (fun x => u x - a) (ENNReal.ofReal p) μ := hu.1.sub (memLp_const a)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hD := hu.2.1
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hD.eLpNorm_ne_top) ha
  refine ⟨a, ?_⟩
  rw [integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hu_a.aestronglyMeasurable,
    integral_norm_rpow_eq_eLpNorm_toReal_rpow hp0 hD.aestronglyMeasurable]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] at hbound
  calc
    _ ≤ (C.toReal * r * (eLpNorm D (ENNReal.ofReal p) μ).toReal) ^ p :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hbound hp0.le
    _ = C.toReal ^ p * r ^ p * (eLpNorm D (ENNReal.ofReal p) μ).toReal ^ p := by
      rw [Real.mul_rpow (mul_nonneg ENNReal.toReal_nonneg hr.le) ENNReal.toReal_nonneg,
        Real.mul_rpow ENNReal.toReal_nonneg hr.le]
    _ ≤ _ := by
      dsimp only [C']
      gcongr
      exact le_max_right _ _


end DeGiorgi

namespace FatSingularSets

/-- The trial Poincaré port supplies the ball hypothesis of Proposition 8.3
from the actual second weak derivative on the ambient ball. -/
theorem poincare_premise_of_hasW1pGradient {n : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] (hn : 0 < n)
    {q : ℝ} (hq : 1 ≤ q)
    {G : Euclidean n → Y}
    {H : Euclidean n → Euclidean n →L[ℝ] Y}
    (hH : HasW1pGradient (ENNReal.ofReal q) (ball 0 2) G H) :
    ∃ P₀ : ℝ, 0 < P₀ ∧
      ∀ (y : Euclidean n) (R : ℝ), 0 < R → ball y R ⊆ ball 0 2 →
        ∃ a : Y,
          (∫ x in ball y R, ‖G x - a‖ ^ q) ≤ P₀ * R ^ q * (∫ x in ball y R, ‖H x‖ ^ q) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨P₀, hP₀, hP⟩ :=
    DeGiorgi.poincare_ball_vector_integral_ofFatHasW1pGradient (d := n)
      Y hq
  refine ⟨P₀, hP₀, fun y R hr hsub => hP hr ?_⟩
  refine ⟨hH.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    hH.2.1.mono_measure (Measure.restrict_mono hsub le_rfl), hH.2.2.mono hsub⟩

set_option synthInstance.maxHeartbeats 100000 in
private theorem sharp_exponent_of_cantor_cylinder_linear_image_memW2p
    {n N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] (M : (Euclidean n →L[ℝ] Euclidean N) →L[ℝ] Y)
    (hn : 3 ≤ n) {C : Set (Euclidean 3)}
    (hC : C ⊆ closedBall (0 : Euclidean 3) (2 / 3))
    (hline : C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))))
    {s c α d₀ q : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hα : 0 < α)
    (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ 1) (hq : 1 ≤ q)
    {A : Set (Euclidean n)} (hA : IsCompact A) (hnul : volume A = 0)
    (hpos : 0 < μH[(n - 3 : ℕ) + s] A)
    (hgeom : ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1)
    {u : Euclidean n → Euclidean N} {S : Set (Euclidean n)}
    (hOpen : IsOpen (ball 0 2 \ S)) (hSnull : volume S = 0)
    (hsmooth : ContDiffOn ℝ 1 u (ball 0 2 \ S))
    (hu : MemW2p (ENNReal.ofReal q) (ball 0 2) u)
    (hblow : ∀ x ∈ ball (0 : Euclidean n) 2,
      0 < infDist (firstThree hn x) C → infDist (firstThree hn x) C ≤ d₀ →
      1 / (c * infDist (firstThree hn x) C ^ α) ≤ ‖M (fderiv ℝ u x)‖ ∧
        ‖M (fderiv ℝ u x)‖ ≤ c * infDist (firstThree hn x) C ^ (-α)) :
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  obtain ⟨G, H, hG, hH⟩ := hu
  let F (x : Euclidean n) := M (G x)
  let K (x : Euclidean n) := M.comp (H x)
  have hK : HasW1pGradient (ENNReal.ofReal q) (ball 0 2) F K := by
    refine ⟨M.comp_memLp' hH.1, ?_, hH.2.2.clm_comp M⟩
    exact (ContinuousLinearMap.compL ℝ (Euclidean n) (Euclidean n →L[ℝ] Euclidean N) Y M)
      |>.comp_memLp' hH.2.1
  obtain ⟨P₀, hP₀, hP⟩ := poincare_premise_of_hasW1pGradient (by omega : 0 < n) hq hK
  let B : Set (Euclidean n) := ball 0 2
  have hSae : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using hSnull)
  have heq : volume.restrict (B \ S) = (volume : Measure (Euclidean n)).restrict B := by
    apply Measure.restrict_congr_set
    filter_upwards [hSae] with x hx
    -- Outside the null set, membership in the two sets agrees.
    simp [hx]
  have hGclass := hG.2.2.ae_eq_fderiv_on hOpen sdiff_subset hsmooth
  change G =ᵐ[volume.restrict (B \ S)] fderiv ℝ u at hGclass
  rw [heq] at hGclass
  have hFclass : F =ᵐ[volume.restrict B] (fun x => M (fderiv ℝ u x)) := hGclass.fun_comp M
  have hp0 : 0 < q := zero_lt_one.trans_le hq
  have hf : IntegrableOn (fun x => ‖K x‖ ^ q) B := by
    change Integrable (fun x => ‖K x‖ ^ q) (volume.restrict (ball 0 2))
    simpa only [ENNReal.toReal_ofReal hp0.le] using hK.2.1.integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hf₀ : 0 ≤ᵐ[volume.restrict B] (fun x => ‖K x‖ ^ q) := by
    apply Eventually.of_forall
    intro x
    change 0 ≤ ‖K x‖ ^ q
    exact Real.rpow_nonneg (norm_nonneg (K x)) q
  refine sharp_exponent_of_cantor_cylinder_poincare hn hC hline hs hc hα hd₀ hd₁ hq
    hP₀ hA hnul hpos hgeom (hK.1.ae_eq hFclass) hf hf₀ hblow ?_
  intro y R hr hsub
  obtain ⟨a, ha⟩ := hP y R hr hsub
  refine ⟨a, ?_⟩
  have hlocal := hFclass.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hi : (∫ x in ball y R, ‖M (fderiv ℝ u x) - a‖ ^ q) =
      ∫ x in ball y R, ‖F x - a‖ ^ q := by
    apply integral_congr_ae
    filter_upwards [hlocal] with x hx
    rw [hx]
  exact hi.le.trans ha

set_option synthInstance.maxHeartbeats 100000 in
/-- Sharp exponent deduction from two actual weak derivatives and the
geometric and pointwise blow-up data of the manuscript's construction. -/
theorem sharp_exponent_of_cantor_cylinder_memW2p
    {n N : ℕ} (hn : 3 ≤ n) {C : Set (Euclidean 3)}
    (hC : C ⊆ closedBall (0 : Euclidean 3) (2 / 3))
    (hline : C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))))
    {s c α d₀ q : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hα : 0 < α)
    (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ 1) (hq : 1 ≤ q)
    {A : Set (Euclidean n)} (hA : IsCompact A) (hnul : volume A = 0)
    (hpos : 0 < μH[(n - 3 : ℕ) + s] A)
    (hgeom : ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1)
    {u : Euclidean n → Euclidean N} {S : Set (Euclidean n)}
    (hS : IsClosed S) (hSnull : volume S = 0)
    (hsmooth : ContDiffOn ℝ 1 u (ball 0 2 \ S))
    (hu : MemW2p (ENNReal.ofReal q) (ball 0 2) u)
    (hblow : ∀ x ∈ ball (0 : Euclidean n) 2,
      0 < infDist (firstThree hn x) C → infDist (firstThree hn x) C ≤ d₀ →
      1 / (c * infDist (firstThree hn x) C ^ α) ≤ ‖fderiv ℝ u x‖ ∧
        ‖fderiv ℝ u x‖ ≤ c * infDist (firstThree hn x) C ^ (-α)) :
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  exact sharp_exponent_of_cantor_cylinder_linear_image_memW2p (ContinuousLinearMap.id ℝ _)
    hn hC hline hs hc hα hd₀ hd₁ hq hA hnul hpos hgeom (isOpen_ball.sdiff hS) hSnull hsmooth hu hblow

/-- The manuscript's Frobenius-norm version of the sharp exponent deduction. -/
theorem sharp_exponent_matrix_of_cantor_cylinder_memW2p
    {n N : ℕ} (hn : 3 ≤ n) {C : Set (Euclidean 3)}
    (hC : C ⊆ closedBall (0 : Euclidean 3) (2 / 3))
    (hline : C ⊆ range (fun t : ℝ => t • (PiLp.single 2 (2 : Fin 3) (1 : ℝ))))
    {s c α d₀ q : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hα : 0 < α)
    (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ 1) (hq : 1 ≤ q)
    {A : Set (Euclidean n)} (hA : IsCompact A) (hnul : volume A = 0)
    (hpos : 0 < μH[(n - 3 : ℕ) + s] A)
    (hgeom : ∀ y ∈ A, firstThree hn y ∈ C ∧ ‖(splitEuclideanAtThree hn y).snd‖ ≤ 1)
    {u : Euclidean n → Euclidean N} {S : Set (Euclidean n)}
    (hOpen : IsOpen (ball 0 2 \ S)) (hSnull : volume S = 0)
    (hsmooth : ContDiffOn ℝ 1 u (ball 0 2 \ S))
    (hu : MemW2p (ENNReal.ofReal q) (ball 0 2) u)
    (hblow : ∀ x ∈ ball (0 : Euclidean n) 2,
      0 < infDist (firstThree hn x) C → infDist (firstThree hn x) C ≤ d₀ →
      1 / (c * infDist (firstThree hn x) C ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
        ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c * infDist (firstThree hn x) C ^ (-α)) :
    q < (3 - s) / (1 + α) ∧ (q = 2 → s + 2 * α < 1) := by
  exact sharp_exponent_of_cantor_cylinder_linear_image_memW2p (gradientMatrixCLM n N)
    hn hC hline hs hc hα hd₀ hd₁ hq hA hnul hpos hgeom hOpen hSnull hsmooth hu hblow


end FatSingularSets
