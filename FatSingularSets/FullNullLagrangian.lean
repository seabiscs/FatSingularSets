module

public import FatSingularSets.NullLagrangian
public import FatSingularSets.StationarityDensity
public import FatSingularSets.DifferenceQuotient
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Quadratic null Lagrangians and Sobolev variations

The first variation in Lemma 2.3 vanishes for locally Sobolev maps and
Sobolev variations whose essential support is compact in the open domain.
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace FatSingularSets

private theorem weakFDerivOn_ae_zero {n N : ℕ} {U : Set (Euclidean n)} (hU : IsOpen U)
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hφ : HasWeakFDerivOn U φ H)
    (hzero : φ =ᵐ[volume.restrict U] 0) : H =ᵐ[volume.restrict U] 0 := by
  have hφ₀ : HasWeakFDerivOn U φ 0 := by
    refine ⟨hφ.1, ?_, ?_⟩
    · change LocallyIntegrableOn (fun _ : Euclidean n => (0 : Euclidean n →L[ℝ] Euclidean N)) U
      exact locallyIntegrableOn_const (0 : Euclidean n →L[ℝ] Euclidean N)
    intro ψ hψ v
    have hvanishes (x : Euclidean n) (hx : x ∉ U) : fderiv ℝ ψ x v • φ x = 0 := by
      simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hψ.2.2 h)]
    have hI : (∫ x, fderiv ℝ ψ x v • φ x) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanishes]
      have heq : (fun x => fderiv ℝ ψ x v • φ x) =ᵐ[volume.restrict U] 0 := by
        filter_upwards [hzero] with x hx
        simp [hx]
      exact (integral_congr_ae heq).trans (integral_zero (Euclidean n) (Euclidean N))
    simp [hI]
  exact hφ.ae_eq hU hφ₀

private theorem exists_smooth_test_one_near_compact {n : ℕ} {K U : Set (Euclidean n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : Euclidean n → ℝ, SmoothCompactlySupportedIn U η ∧
      ∀ x ∈ K, η =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨η, hη, _, hηsupp, hηone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := thickening r K) (t := cthickening (r / 2) K)
      isOpen_thickening isClosed_cthickening (cthickening_subset_thickening' hr (half_lt_self hr) K)
  have hηsub : tsupport η ⊆ cthickening r K := by
    rw [tsupport, hηsupp]
    exact closure_thickening_subset_cthickening r K
  refine ⟨η, ⟨hη, (hK.cthickening (r := r)).of_isClosed_subset (isClosed_tsupport _) hηsub,
    hηsub.trans hrU⟩, ?_⟩
  intro x hx
  have hδ : 0 < r / 2 := half_pos hr
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)] with y hy
  exact (hηone y).mp (thickening_subset_cthickening (r / 2) K hy)

/-- Extend cancellation of a bilinear first variation from smooth tests to
Sobolev variations with essential compact support in the domain. -/
private theorem stationary_on_compact_W12_of_smooth {n N : ℕ} {Ω : Set (Euclidean n)}
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {φ : Euclidean n → Euclidean N} {H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hΩ : IsOpen Ω) (hu : HasLocalW12Gradient Ω u G) (hφ : HasW1pGradient 2 Ω φ H)
    {K : Set (Euclidean n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hφK : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → φ x = 0)
    (B : GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ)
    (hs : ∀ U : Set (Euclidean n), U ⊆ Ω →
      ∀ ψ, SmoothCompactlySupportedIn U ψ →
        (∫ x in U, B (gradientMatrix (G x)) (gradientMatrix (fderiv ℝ ψ x))) = 0) :
    IntegrableOn (fun x => B (gradientMatrix (G x)) (gradientMatrix (H x))) Ω ∧
      (∫ x in Ω, B (gradientMatrix (G x)) (gradientMatrix (H x))) = 0 := by
  let E := Euclidean n
  have hdiff : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
  have hφoff : φ =ᵐ[volume.restrict (Ω \ K)] 0 :=
    (ae_restrict_iff' hdiff.measurableSet).mpr <| by
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hφK] with x hx hxmem
      exact hx hxmem.1 hxmem.2
  have hHoff₀ := weakFDerivOn_ae_zero hdiff (hφ.2.2.mono sdiff_subset) hφoff
  have hHoff : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → H x = 0 :=
    (ae_restrict_iff' hΩ.measurableSet).mpr <| by
      filter_upwards [(ae_restrict_iff' hdiff.measurableSet).mp hHoff₀] with x hx hxΩ hxK
      exact hx ⟨hxΩ, hxK⟩
  obtain ⟨W, hW, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨U, hU, hKU, hUc⟩ := hK.exists_isOpen_closure_subset
    ((hΩ.inter hW).mem_nhdsSet.2 (subset_inter hKΩ hKW))
  have hUcomp : IsCompact (closure U) := hWc.of_isClosed_subset isClosed_closure
    (hUc.trans (inter_subset_right.trans subset_closure))
  have hUcΩ : closure U ⊆ Ω := hUc.trans inter_subset_left
  have hUΩ : U ⊆ Ω := subset_closure.trans hUcΩ
  have hμ : volume.restrict U ≤ volume.restrict Ω := Measure.restrict_mono hUΩ le_rfl
  have hφU : HasW1pGradient 2 U φ H :=
    ⟨hφ.1.mono_measure hμ, hφ.2.1.mono_measure hμ, hφ.2.2.mono hUΩ⟩
  obtain ⟨η, hη, hηK⟩ := exists_smooth_test_one_near_compact hK hU hKU
  let w (x : E) := η x • φ x
  let J (x : E) := η x • H x + (fderiv ℝ η x).smulRight (φ x)
  have hw : HasW1pGradient 2 univ w J := hφU.smooth_cutoff_smul_global hU hη
  have hwU : tsupport w ⊆ U := (tsupport_smul_subset_left η φ).trans hη.2.2
  have hwc : HasCompactSupport w :=
    hUcomp.of_isClosed_subset (isClosed_tsupport _) (hwU.trans subset_closure)
  have hw0 : HasW1pZeroGradient 2 U w J := hw.hasW12ZeroGradient_of_hasCompactSupport hU hwc hwU
  have hJ : J =ᵐ[volume.restrict Ω] H := by
    filter_upwards [hφK, hHoff] with x hφx hHx
    by_cases hx : x ∈ K
    · have hηx : η x = 1 := (hηK x hx).eq_of_nhds
      have hdηx : fderiv ℝ η x = 0 := by
        rw [(hηK x hx).fderiv_eq]
        exact fderiv_const_apply 1
      simp [J, hηx, hdηx]
    · ext v
      simp [J, hφx hx, hHx hx]
  have hGU : MemLp G 2 (volume.restrict U) := (hu.2 _ hUcomp hUcΩ).2.mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  let M := gradientMatrixCLM n N
  have hQ : MemLp (fun x => B (gradientMatrix (G x))) 2 (volume.restrict U) :=
    hGU.continuousLinearMap_comp (B.comp M)
  let f (x : E) := B (gradientMatrix (G x)) (gradientMatrix (H x))
  have hIntU : IntegrableOn f U := by
    let : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 :=
      ENNReal.HolderConjugate.of_toReal (p := 2) (q := 2)
        (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
    exact memLp_one_iff_integrable.mp
      (B.memLp_of_bilin 1 (hGU.continuousLinearMap_comp M) (hφU.2.1.continuousLinearMap_comp M))
  have hOff : ∀ᵐ x ∂(volume : Measure E), x ∈ Ω \ U → f x = 0 := by
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hHoff] with x hx hxmem
    have hz : H x = 0 := hx hxmem.1 (fun h => hxmem.2 (hKU h))
    change B (M (G x)) (M (H x)) = 0
    rw [hz, map_zero, map_zero]
  refine ⟨hIntU.of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hOff, ?_⟩
  change (∫ x in Ω, f x) = 0
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hUΩ hOff]
  have hzero := stationary_on_W12Zero_of_smooth hQ (hs U hUΩ) hw0
  rw [← hzero]
  apply integral_congr_ae
  filter_upwards [ae_mono hμ hJ] with x hx
  rw [hx]

/-- The continuous bilinear form giving the first variation of an ordered minor. -/
private def minorVariation {n N : ℕ} (a b : Fin N) (i j : Fin n) :
    GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ :=
  let e (ij : Fin N × Fin n) : GradientMatrix N n →L[ℝ] ℝ := PiLp.proj _ _ ij
  ((e (a, i)).smulRight (e (b, j)) - (e (a, j)).smulRight (e (b, i))) +
    ((e (b, j)).smulRight (e (a, i)) - (e (b, i)).smulRight (e (a, j)))

private theorem minorVariation_apply {n N : ℕ} (a b : Fin N) (i j : Fin n)
    (Z H : GradientMatrix N n) :
    minorVariation a b i j Z H = fderiv ℝ (twoByTwoMinor a b i j) Z H := by
  rw [fderiv_twoByTwoMinor_apply]
  rfl

private theorem minorSumVariation_apply {n N : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Fin N) (i j : ι → Fin n) (c : ι → ℝ) (Z H : GradientMatrix N n) :
    (∑ t, c t • minorVariation (a t) (b t) (i t) (j t)) Z H =
      fderiv ℝ (fun Y => ∑ t, c t * twoByTwoMinor (a t) (b t) (i t) (j t) Y) Z H := by
  have hd (t : ι) := differentiable_twoByTwoMinor (a t) (b t) (i t) (j t) Z
  rw [fderiv_fun_sum (fun t _ => (hd t).const_mul (c t))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [fderiv_const_mul (hd t), smul_apply, smul_apply, minorVariation_apply, smul_apply]

/-- Lemma 2.3 for a quadratic null Lagrangian expressed as a finite linear
combination of minors. The gradients and the support of the Sobolev test are
specified up to almost-everywhere equality on the open domain. -/
theorem integral_fderiv_minor_sum_W12_eq_zero {n N : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Fin N) (i j : ι → Fin n) (c : ι → ℝ)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u φ : Euclidean n → Euclidean N}
    {G H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) (hφ : HasW1pGradient 2 Ω φ H)
    {K : Set (Euclidean n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hφK : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → φ x = 0) :
    let dQ := fun x => fderiv ℝ (fun Y => ∑ t, c t * twoByTwoMinor (a t) (b t) (i t) (j t) Y)
      (gradientMatrix (G x)) (gradientMatrix (H x))
    IntegrableOn dQ Ω ∧ (∫ x in Ω, dQ x) = 0 := by
  let B := ∑ t, c t • minorVariation (a t) (b t) (i t) (j t)
  have h := stationary_on_compact_W12_of_smooth hΩ hu hφ hK hKΩ hφK B
  have heq (Z W : GradientMatrix N n) :=
    minorSumVariation_apply a b i j c Z W
  simp_rw [B, heq] at h
  apply h
  intro U hU ψ hψ
  exact (integral_fderiv_minor_sum_eq_zero a b i j c (hu.1.mono hU) hψ).2

private theorem sum_strict_upper_and_transpose {d : ℕ} (f : Fin d → Fin d → ℝ)
    (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have hsplit (i j : Fin d) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp [hdiag]
    · simp [hji, hji.not_gt]
  calc
    (∑ i, ∑ j, f i j) =
        (∑ i, ∑ j, if i < j then f i j else 0) +
          (∑ i, ∑ j, if j < i then f i j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = _ := by
      rw [show (∑ i, ∑ j, if j < i then f i j else 0) =
        (∑ i, ∑ j, if i < j then f j i else 0) from Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hij : i < j <;> simp [hij]

/-- In orthonormal coordinates a skew pairing is the strictly ordered sum
of row minors appearing after Definition 2.2 in the manuscript. -/
theorem skewPairing_eq_ordered_minor_sum {N : ℕ} (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b, A a b = -A b a) (z w : Fin N → ℝ) :
    (∑ a, ∑ b, A a b * z a * w b) =
      ∑ a, ∑ b, if a < b then A a b * (z a * w b - z b * w a) else 0 := by
  rw [sum_strict_upper_and_transpose (fun a b => A a b * z a * w b)]
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : a < b
    · simp only [hab, ite_true]
      rw [hA b a]
      ring
    · simp [hab]
  · intro a
    have hzero : A a a = 0 := by linarith [hA a a]
    simp [hzero]

private theorem minorSum_eq_antisymmetric_pairing {N : ℕ} (c : Fin N → Fin N → ℝ)
    (z w : Fin N → ℝ) :
    (∑ a, ∑ b, c a b * (z a * w b - z b * w a)) =
      ∑ a, ∑ b, (c a b - c b a) * (z a * w b) := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ a, ∑ b, c a b * (z b * w a)) =
    (∑ a, ∑ b, c b a * (z a * w b)) from Finset.sum_comm]

/-- Quadratic forms given by linear combinations of two-by-two minors. -/
def IsQuadraticNullLagrangian {n N : ℕ} (Q : GradientMatrix N n → ℝ) : Prop :=
  ∃ c : Fin n → Fin n → Fin N → Fin N → ℝ,
    ∀ Z, Q Z = ∑ i, ∑ j, ∑ a, ∑ b, c i j a b * twoByTwoMinor a b i j Z

/-- The skew-column formula in orthonormal coordinates. Here A i j a b
is the entry in row b and column a of the map for the column pair i,j. -/
def HasSkewColumnMatrixRepresentation {n N : ℕ} (Q : GradientMatrix N n → ℝ) : Prop :=
  ∃ A : Fin n → Fin n → Fin N → Fin N → ℝ,
    (∀ i j a b, A i j a b = -A i j b a) ∧
    ∀ Z, Q Z = ∑ i, ∑ j, if i < j then
      ∑ a, ∑ b, A i j a b * Z (a, i) * Z (b, j) else 0

/-- Definition 2.2 in orthonormal coordinates is equivalent to being a
linear combination of minors. No rank or dimension assumption is needed. -/
theorem hasSkewColumnMatrixRepresentation_iff {n N : ℕ} {Q : GradientMatrix N n → ℝ} :
    HasSkewColumnMatrixRepresentation Q ↔ IsQuadraticNullLagrangian Q := by
  constructor
  · rintro ⟨A, hA, hQ⟩
    refine ⟨fun i j a b => if i < j ∧ a < b then A i j a b else 0, ?_⟩
    intro Z
    rw [hQ]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [hij, true_and, ite_true]
      rw [skewPairing_eq_ordered_minor_sum (A i j) (hA i j)]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases hab : a < b
      · simp only [twoByTwoMinor, hab, ite_true]
        ring
      · simp [hab]
    · simp [hij]
  · rintro ⟨c, hQ⟩
    let d (i j : Fin n) (a b : Fin N) := c i j a b - c j i a b
    let A (i j : Fin n) (a b : Fin N) := d i j a b - d i j b a
    refine ⟨A, fun i j a b => by dsimp [A]; ring, ?_⟩
    intro Z
    rw [hQ, sum_strict_upper_and_transpose
      (fun i j => ∑ a, ∑ b, c i j a b * twoByTwoMinor a b i j Z)]
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · simp only [hij, ite_true, ← Finset.sum_add_distrib]
        calc
          _ = ∑ a, ∑ b, d i j a b * (Z (a, i) * Z (b, j) - Z (b, i) * Z (a, j)) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            simp only [d, twoByTwoMinor]
            ring
          _ = ∑ a, ∑ b, A i j a b * Z (a, i) * Z (b, j) := by
            rw [minorSum_eq_antisymmetric_pairing]
            simp only [A, mul_assoc]
      · simp [hij]
    · intro i
      simp [twoByTwoMinor]

private theorem inner_toEuclideanLin_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x y : Euclidean N) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ∑ a, ∑ b, M b a * x a * y b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (WithLp.ofLp y) (star (M.mulVec (WithLp.ofLp x))) = _
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change y b * (M b a * x a) = M b a * x a * y b
  ring

private theorem inner_toEuclideanLin_single {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (a b : Fin N) :
    ⟪M.toEuclideanLin (EuclideanSpace.single a 1), EuclideanSpace.single b 1⟫_ℝ = M b a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (Pi.single b (1 : ℝ)) (star (M.mulVec (Pi.single a (1 : ℝ)))) = _
  rw [star_trivial, single_dotProduct, Matrix.mulVec_single_one]
  simp

local notation "column" Z "," i =>
  WithLp.toLp 2 (fun a => Z (a, i))

/-- Quadratic null Lagrangians in the skew-symmetric linear-map formulation of
Definition 2.2, with each matrix written as a tuple of Euclidean columns. -/
def HasSkewColumnRepresentation {n N : ℕ} (Q : GradientMatrix N n → ℝ) : Prop :=
  ∃ J : Fin n → Fin n → Euclidean N →ₗ[ℝ] Euclidean N,
    (∀ i j x y, ⟪J i j x, y⟫_ℝ = -⟪x, J i j y⟫_ℝ) ∧
    ∀ Z, Q Z = ∑ i, ∑ j, if i < j then ⟪J i j (column Z, i), (column Z, j)⟫_ℝ else 0

/-- The coordinate and linear-map descriptions of the skew-column formula
are equivalent by the standard Euclidean matrix representation. -/
theorem hasSkewColumnRepresentation_iff_matrix {n N : ℕ}
    {Q : GradientMatrix N n → ℝ} :
    HasSkewColumnRepresentation Q ↔ HasSkewColumnMatrixRepresentation Q := by
  constructor
  · rintro ⟨J, hJ, hQ⟩
    let M (i j : Fin n) : Matrix (Fin N) (Fin N) ℝ := Matrix.toEuclideanLin.symm (J i j)
    have hM (i j : Fin n) : (M i j).toEuclideanLin = J i j :=
      Matrix.toEuclideanLin.apply_symm_apply _
    refine ⟨fun i j a b => M i j b a, ?_, ?_⟩
    · intro i j a b
      have h := hJ i j (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
      rw [← real_inner_comm (EuclideanSpace.single a (1 : ℝ)), ← hM i j,
        inner_toEuclideanLin_single, inner_toEuclideanLin_single] at h
      exact h
    · intro Z
      rw [hQ]
      simp_rw [← hM, inner_toEuclideanLin_eq_sum]
  · rintro ⟨A, hA, hQ⟩
    let M (i j : Fin n) : Matrix (Fin N) (Fin N) ℝ := fun b a => A i j a b
    have hPair (i j : Fin n) (x y : Euclidean N) :
        ⟪(M i j).toEuclideanLin x, y⟫_ℝ = ∑ a, ∑ b, A i j a b * x a * y b :=
      inner_toEuclideanLin_eq_sum _ _ _
    refine ⟨fun i j => (M i j).toEuclideanLin, ?_, ?_⟩
    · intro i j x y
      change ⟪(M i j).toEuclideanLin x, y⟫_ℝ = -⟪x, (M i j).toEuclideanLin y⟫_ℝ
      rw [← real_inner_comm x, hPair, hPair]
      simp only [← Finset.sum_neg_distrib]
      rw [show (∑ a, ∑ b, -(A i j a b * y a * x b)) =
        (∑ a, ∑ b, -(A i j b a * y b * x a)) from Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hA i j b a]
      ring
    · intro Z
      rw [hQ]
      simp_rw [hPair]

/-- A quadratic null Lagrangian is exactly a skew-column sum, equivalently a
linear combination of two-by-two minors. -/
theorem hasSkewColumnRepresentation_iff {n N : ℕ} {Q : GradientMatrix N n → ℝ} :
    HasSkewColumnRepresentation Q ↔ IsQuadraticNullLagrangian Q :=
  hasSkewColumnRepresentation_iff_matrix.trans hasSkewColumnMatrixRepresentation_iff

/-- The first variation of any quadratic null Lagrangian against a compactly
supported Sobolev test is integrable and vanishes on the open domain. -/
theorem integral_fderiv_quadraticNullLagrangian_eq_zero {n N : ℕ}
    {Q : GradientMatrix N n → ℝ} (hQ : IsQuadraticNullLagrangian Q)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω) {u φ : Euclidean n → Euclidean N}
    {G H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) (hφ : HasW1pGradient 2 Ω φ H)
    {K : Set (Euclidean n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hφK : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → φ x = 0) :
    let dQ := fun x => fderiv ℝ Q (gradientMatrix (G x)) (gradientMatrix (H x))
    IntegrableOn dQ Ω ∧ (∫ x in Ω, dQ x) = 0 := by
  obtain ⟨c, hc⟩ := hQ
  let T := Fin n × Fin n × Fin N × Fin N
  have heq : Q = fun Z => ∑ t : T,
      c t.1 t.2.1 t.2.2.1 t.2.2.2 * twoByTwoMinor t.2.2.1 t.2.2.2 t.1 t.2.1 Z := by
    funext Z
    simpa only [T, Fintype.sum_prod_type] using hc Z
  rw [heq]
  exact integral_fderiv_minor_sum_W12_eq_zero
    (fun t : T => t.2.2.1) (fun t : T => t.2.2.2) (fun t : T => t.1) (fun t : T => t.2.1)
    (fun t : T => c t.1 t.2.1 t.2.2.1 t.2.2.2) hΩ hu hφ hK hKΩ hφK

end FatSingularSets
