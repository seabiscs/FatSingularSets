module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!
# Fat singular sets of minima of uniformly convex integrals

Theorem 1.1 and Corollary 1.2 of Cristiana De Filippis, Jan Kristensen and
Giuseppe Mingione concern local minimizers of autonomous integral functionals.
In each dimension `n ≥ 3`, examples with a Cantor set in the first three
coordinates realize every singular set dimension strictly between `n - 3` and
`n - 2`. In particular, `n - 3` fails as a universal upper bound.

We use ambient maps and restrict integration to the indicated domains.
Regularity of a weak gradient means that it has a continuous representative
locally. All pointwise assertions in Theorem 1.1 concern the same Hölder map.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

namespace FatSingularSets

section TestFunctions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function with compact support in the domain. -/
def SmoothCompactlySupportedIn (Ω : Set E) (φ : E → F) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

end TestFunctions

section Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Distributional gradient, tested against scalar smooth test functions in each direction.
The Bochner integrals over the ambient space only see the support of the test function. -/
def HasWeakFDerivOn (Ω : Set E) (u : E → F) (G : E → E →L[ℝ] F) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn G Ω ∧
  ∀ (φ : E → ℝ), SmoothCompactlySupportedIn Ω φ → ∀ v : E,
    (∫ x, φ x • G x v) = -(∫ x, (fderiv ℝ φ x v) • u x)

/-- A map in `W^{1,p}` with weak gradient `G`. Both the map and `G` lie in `L^p`. -/
def HasW1pGradient (p : ℝ≥0∞) (Ω : Set E) (u : E → F) (G : E → E →L[ℝ] F) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp G p (volume.restrict Ω) ∧ HasWeakFDerivOn Ω u G

/-- `W^{2,p}` membership, expressed using two successive weak derivatives. -/
def MemW2p (p : ℝ≥0∞) (Ω : Set E) (u : E → F) : Prop :=
  ∃ (G : E → E →L[ℝ] F) (H : E → E →L[ℝ] (E →L[ℝ] F)),
    HasW1pGradient p Ω u G ∧ HasW1pGradient p Ω G H

/-- Membership of `W^{1,p}_0` with the weak gradient supplied. Smooth compactly
supported tests approximate the function and its gradient in the Sobolev norm. -/
def HasW1pZeroGradient (p : ℝ≥0∞) (Ω : Set E) (u : E → F)
    (G : E → E →L[ℝ] F) : Prop :=
  HasW1pGradient p Ω u G ∧
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ φ : E → F, SmoothCompactlySupportedIn Ω φ ∧
        eLpNorm (φ - u) p (volume.restrict Ω) < ε ∧
        eLpNorm (fderiv ℝ φ - G) p (volume.restrict Ω) < ε

end Sobolev

/-- Euclidean space with its Euclidean norm and Lebesgue measure. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real matrices with the Frobenius norm. The first index is the row index. -/
abbrev GradientMatrix (N n : ℕ) := EuclideanSpace ℝ (Fin N × Fin n)

/-- The matrix of a continuous linear map in standard Euclidean coordinates. -/
noncomputable def gradientMatrix {n N : ℕ}
    (A : Euclidean n →L[ℝ] Euclidean N) : GradientMatrix N n :=
  WithLp.toLp 2 (fun ij => (A (PiLp.single 2 ij.2 1)) ij.1)

/-- The first three coordinates in the decomposition of the source domain. -/
noncomputable def firstThree {n : ℕ} (hn : 3 ≤ n) (x : Euclidean n) : Euclidean 3 :=
  WithLp.toLp 2 (fun i => x (Fin.castLE hn i))

/-- A smooth integrand whose Hessian at every matrix lies between
`ν` and `L` times the identity in the sense of quadratic forms, with `ν > 0`. -/
def IsUniformlyConvexIntegrand {n N : ℕ} (ν L : ℝ)
    (F : GradientMatrix N n → ℝ) : Prop :=
  0 < ν ∧ ν ≤ L ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) F ∧
    ∀ z ξ,
      ν * ‖ξ‖ ^ 2 ≤ iteratedFDeriv ℝ 2 F z (fun _ => ξ) ∧
      iteratedFDeriv ℝ 2 F z (fun _ => ξ) ≤ L * ‖ξ‖ ^ 2

/-- Integral of `F` evaluated on the matrix of the gradient field `G`.
For the comparisons below, bounded Hessian gives at most quadratic growth,
the tested domains have finite measure and the gradients are square integrable. -/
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

/-- A map with weak gradient `G`, both square integrable on each compact subset of `Ω`. -/
def HasLocalW12Gradient {n N : ℕ} (Ω : Set (Euclidean n)) (u : Euclidean n → Euclidean N)
    (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) : Prop :=
  HasWeakFDerivOn Ω u G ∧
    ∀ K : Set (Euclidean n), IsCompact K → K ⊆ Ω →
      MemLp u 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K)

end LocalSobolevInstances

/-- Minimality on every open relatively compact subdomain, against zero-trace
Sobolev variations on that subdomain. -/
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

/-- Theorem 1.1. Given `0 < s < 1` and `0 < α < (1 - s) / 2`, the target dimension,
ellipticity bounds and constants in the gradient estimate are uniform in `n ≥ 3`.
A unique Dirichlet minimizer in the ball of radius two has a singular cylinder
over a Cantor set on a line. Its Hausdorff measure in dimension `n - 3 + s` is
positive and finite. The gradient grows like the inverse `α` power of the distance
of the first three coordinates to the Cantor set. For finite real `q ≥ 1`,
membership in `W^{2,q}` holds exactly when `q < (3 - s) / (1 + α)`. -/
theorem exists_fat_singular_minimizer :
  ∀ (s α : ℝ), 0 < s → s < 1 → 0 < α → α < (1 - s) / 2 →
  ∃ (N : ℕ) (ν L c d₀ : ℝ), 0 < N ∧ 0 < ν ∧ ν ≤ L ∧ 1 ≤ c ∧ 0 < d₀ ∧ d₀ < 1 ∧
    ∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (F : GradientMatrix N n → ℝ) (C : Set (Euclidean 3))
        (u : Euclidean n → Euclidean N)
        (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) (M : ℝ≥0),
        let Ω := ball (0 : Euclidean n) 2
        let S := Ω ∩ firstThree hn ⁻¹' C
        let d := (n : ℝ) - 3 + s
        IsUniformlyConvexIntegrand ν L F ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
        C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
        C ⊆ ball (0 : Euclidean 3) 1 ∧
        (∃ (a b : Euclidean 3), b ≠ 0 ∧ C ⊆ range (fun t : ℝ => a + t • b)) ∧
        HolderOnWith M (Real.toNNReal (1 - α)) u (closedBall 0 2) ∧
        IsUniqueDirichletMinimizer F Ω u G ∧
        singularSet Ω G = S ∧ 0 < μH[d] S ∧ μH[d] S < ⊤ ∧
        dimH S = ENNReal.ofReal d ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) u (Ω \ S) ∧ (∀ x ∈ S, ¬ DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Ω, let r := infDist (firstThree hn x) C
          0 < r → r ≤ d₀ →
          1 / (c * r ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
          ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c / r ^ α) ∧
        (∀ q : ℝ, 1 ≤ q → (MemW2p (ENNReal.ofReal q) Ω u ↔ q < (3 - s) / (1 + α))) := by
  sorry

/-- Corollary 1.2. For each `n ≥ 3`, the Hausdorff dimensions of singular sets
of local minimizers have supremum `n - 2`, and no minimizer attains it.
The open domain, positive target dimension, integrand and ellipticity
constants may all vary. The supremum is taken in the extended nonnegative reals. -/
theorem singular_set_dimension_supremum :
  ∀ n : ℕ, 3 ≤ n →
  let dimensions : Set ℝ≥0∞ :=
    {d | ∃ (N : ℕ) (Ω : Set (Euclidean n)) (ν L : ℝ) (F : GradientMatrix N n → ℝ)
      (u : Euclidean n → Euclidean N) (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      0 < N ∧ IsOpen Ω ∧ IsUniformlyConvexIntegrand ν L F ∧ IsLocalMinimizer F Ω u G ∧
      d = dimH (singularSet Ω G)}
  @sSup ℝ≥0∞
      (ENNReal.instCompleteLinearOrder.toConditionallyCompleteLinearOrderBot
        |>.toConditionallyCompleteLinearOrder
        |>.toConditionallyCompleteLattice
        |>.toConditionallyCompletePartialOrder
        |>.toConditionallyCompletePartialOrderSup
        |>.toSupSet)
      dimensions = ENNReal.ofReal ((n : ℝ) - 2) ∧
    ENNReal.ofReal ((n : ℝ) - 2) ∉ dimensions := by
  sorry

end FatSingularSets
