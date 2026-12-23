module

public import FatSingularSets.WeakDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Perfect

@[expose] public section

/-!
# Vectorial variational integrals

The matrix norm, ellipticity, Dirichlet class, local minimality,
and singular set from the introduction.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace FatSingularSets

/-- Euclidean space with its Euclidean norm and Lebesgue measure. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real matrices with the Frobenius norm. The first index is the row index. -/
abbrev GradientMatrix (N n : ℕ) := EuclideanSpace ℝ (Fin N × Fin n)

/-- The matrix of a continuous linear map in standard Euclidean coordinates. -/
noncomputable def gradientMatrix {n N : ℕ}
    (A : Euclidean n →L[ℝ] Euclidean N) : GradientMatrix N n :=
  WithLp.toLp 2 (fun ij => (A (PiLp.single 2 ij.2 1)) ij.1)

/-- The entry at row `i` and column `j` is the `i`th component of the image
of the `j`th standard basis vector. -/
theorem gradientMatrix_apply {n N : ℕ} (A : Euclidean n →L[ℝ] Euclidean N)
    (i : Fin N) (j : Fin n) : gradientMatrix A (i, j) = A (PiLp.single 2 j 1) i := rfl

/-- The first three coordinates in the decomposition of the source domain. -/
noncomputable def firstThree {n : ℕ} (hn : 3 ≤ n) (x : Euclidean n) : Euclidean 3 :=
  WithLp.toLp 2 (fun i => x (Fin.castLE hn i))

/-- The smoothness and Hessian inequalities of (ell). -/
def IsUniformlyConvexIntegrand {n N : ℕ} (ν L : ℝ)
    (F : GradientMatrix N n → ℝ) : Prop :=
  0 < ν ∧ ν ≤ L ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) F ∧
    ∀ z ξ,
      ν * ‖ξ‖ ^ 2 ≤ iteratedFDeriv ℝ 2 F z (fun _ => ξ) ∧
      iteratedFDeriv ℝ 2 F z (fun _ => ξ) ≤ L * ‖ξ‖ ^ 2

/-- The integral of the autonomous integrand evaluated on the gradient. -/
noncomputable def energy {n N : ℕ} (F : GradientMatrix N n → ℝ)
    (Ω : Set (Euclidean n)) (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : ℝ :=
  ∫ x in Ω, F (gradientMatrix (G x))

/-- The identity on the real scalars preserves the norm. -/
theorem real_id_ringHomIsometric : RingHomIsometric (RingHom.id ℝ) := inferInstance

/-- Euclidean addition and negation are continuous. -/
theorem euclidean_isTopologicalAddGroup {N : ℕ} : IsTopologicalAddGroup (Euclidean N) :=
  inferInstance

section LocalSobolevInstances

attribute [local instance 100000] real_id_ringHomIsometric euclidean_isTopologicalAddGroup

/-- Local `W^{1,2}` membership with the weak gradient supplied. -/
def HasLocalW12Gradient {n N : ℕ} (Ω : Set (Euclidean n)) (u : Euclidean n → Euclidean N)
    (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Prop :=
  HasWeakFDerivOn Ω u G ∧
    ∀ K : Set (Euclidean n), IsCompact K → K ⊆ Ω →
      MemLp u 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K)

end LocalSobolevInstances

/-- Minimality on every open relatively compact subdomain, against zero-trace
Sobolev variations as in the introduction. -/
def IsLocalMinimizer {n N : ℕ} (F : GradientMatrix N n → ℝ)
    (Ω : Set (Euclidean n)) (u : Euclidean n → Euclidean N)
    (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Prop :=
  HasLocalW12Gradient Ω u G ∧
    ∀ U : Set (Euclidean n), IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ∀ φ H, HasW1pZeroGradient 2 U φ H → energy F U G ≤ energy F U (G + H)

/-- Unique minimality in the Dirichlet class. Equality of Sobolev functions is
equality almost everywhere on the open domain. -/
def IsUniqueDirichletMinimizer {n N : ℕ} (F : GradientMatrix N n → ℝ)
    (Ω : Set (Euclidean n)) (u : Euclidean n → Euclidean N)
    (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Prop :=
  HasW1pGradient 2 Ω u G ∧
    ∀ φ H, HasW1pZeroGradient 2 Ω φ H →
      energy F Ω G ≤ energy F Ω (G + H) ∧
      (energy F Ω (G + H) = energy F Ω G → φ =ᵐ[volume.restrict Ω] 0)

section RegularSetInstances

attribute [local instance 100000] euclidean_isTopologicalAddGroup

/-- Points having a neighborhood in the domain on which the weak gradient
admits a continuous representative. -/
def regularSet {n N : ℕ} (Ω : Set (Euclidean n))
    (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Set (Euclidean n) :=
  {x | ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
    ∃ Gc, ContinuousOn Gc U ∧ Gc =ᵐ[volume.restrict U] G}

end RegularSetInstances

/-- The complement of the regular set relative to the domain. -/
def singularSet {n N : ℕ} (Ω : Set (Euclidean n))
    (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Set (Euclidean n) :=
  Ω \ regularSet Ω G

/-- The regular set is open, including when it is empty. -/
theorem isOpen_regularSet {n N : ℕ} (Ω : Set (Euclidean n))
    (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : IsOpen (regularSet Ω G) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨U, hU, hx, hUΩ, Gc, hc, hg⟩
  refine mem_of_superset (hU.mem_nhds hx) ?_
  intro y hy
  exact ⟨U, hU, hy, hUΩ, Gc, hc, hg⟩

/-- The singular set in (singset) only depends on the almost-everywhere class
of the weak gradient on the domain. -/
theorem singularSet_congr {n N : ℕ} {Ω : Set (Euclidean n)}
    {G H : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (h : G =ᵐ[volume.restrict Ω] H) : singularSet Ω G = singularSet Ω H := by
  have heq : regularSet Ω G = regularSet Ω H := by
    ext x
    constructor
    · rintro ⟨U, hU, hx, hUΩ, Gc, hc, hg⟩
      exact ⟨U, hU, hx, hUΩ, Gc, hc, hg.trans (h.filter_mono
        (ae_mono (Measure.restrict_mono hUΩ le_rfl)))⟩
    · rintro ⟨U, hU, hx, hUΩ, Hc, hc, hh⟩
      exact ⟨U, hU, hx, hUΩ, Hc, hc, hh.trans (h.symm.filter_mono
        (ae_mono (Measure.restrict_mono hUΩ le_rfl)))⟩
  rw [singularSet, singularSet, heq]

/-- Where a Sobolev map is continuously differentiable in the complement
of a closed singularity candidate, its weak gradient has a continuous representative. -/
theorem singularSet_subset_of_contDiffOn {n N : ℕ} {Ω S : Set (Euclidean n)}
    (hU : IsOpen (Ω \ S)) {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hG : HasWeakFDerivOn Ω u G) (hu : ContDiffOn ℝ 1 u (Ω \ S)) :
    singularSet Ω G ⊆ S := by
  intro x hx
  by_contra hn
  have hGc : ContinuousOn (fderiv ℝ u) (Ω \ S) :=
    (hu.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
      (fun y hy => (fderivWithin_of_isOpen hU hy).symm)
  exact hx.2 ⟨Ω \ S, hU, ⟨hx.1, hn⟩, sdiff_subset, fderiv ℝ u, hGc,
    (hG.ae_eq_fderiv_on hU sdiff_subset hu).symm⟩

end FatSingularSets
