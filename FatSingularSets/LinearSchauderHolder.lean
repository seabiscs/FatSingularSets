module

public import FatSingularSets.CampanatoHolder
public import FatSingularSets.LinearSchauder
public import FatSingularSets.SchauderIteration

@[expose] public section

/-!
# A Hölder gradient representative from the linear Schauder estimate
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FatSingularSets

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- The matrix single-scale Schauder bound gives a local Hölder representative
of the weak gradient at every interior point. -/
theorem exists_holder_linear_solution_of_schauder_step {n N : ℕ}
    {Ω : Set (Euclidean n)} {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) {θ R K β : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hR : 0 < R) (hK : 0 ≤ K) (hβ : 0 < β)
    (hstep : ∀ x : Euclidean n, ∀ r : ℝ, 0 < r → r ≤ R → closedBall x r ⊆ Ω →
      let Z := fun y => gradientMatrix (G y)
      ballExcess volume Z x (θ * r) ≤ (1 / 4) * ballExcess volume Z x r +
        K * r ^ β * (1 + ‖ballAverage volume Z x r‖))
    {x : Euclidean n} (hx : x ∈ interior Ω) :
    ∃ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ H =ᵐ[volume.restrict U] G ∧
      ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
        ∀ y ∈ U, ∀ z ∈ U, dist (H y) (H z) ≤ C * dist y z ^ γ := by
  obtain ⟨d, hd, hdsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let R' := min R (d / 4)
  let U := ball x (R' / 2)
  let T := ball x (2 * R')
  let M := gradientMatrixCLM n N
  let f (z : Euclidean n) := M (G z)
  have hR' : 0 < R' := lt_min hR (by positivity)
  have hR'R : R' ≤ R := min_le_left _ _
  have hR'd : R' ≤ d / 4 := min_le_right _ _
  have hclosed : closedBall x (2 * R') ⊆ Ω :=
    ((closedBall_subset_ball (by linarith)).trans hdsub).trans interior_subset
  have hf : MemLp f 2 (volume.restrict T) :=
    ((hu.2 _ (isCompact_closedBall _ _) hclosed).2.mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).continuousLinearMap_comp M
  have hstep' (y : Euclidean n) (hy : y ∈ ball x R') (s : ℝ)
      (hs : 0 < s) (hsR : s ≤ R') :
      ballExcess volume f y (θ * s) ≤ 1 / 4 * ballExcess volume f y s +
        K * s ^ β * (1 + ‖ballAverage volume f y s‖) := by
    have hsub : closedBall y s ⊆ closedBall x (2 * R') := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      exact (dist_triangle z y x).trans (by linarith only [hz, mem_ball.mp hy, hsR])
    exact hstep y s hs (hsR.trans hR'R) (hsub.trans hclosed)
  obtain ⟨r, hr, hrR, B, hB, κ, hκ, hκ₁, hdecay⟩ :=
    ballExcess_geometric_decay_of_schauder_step hR' hθ hθ₁ hβ hK hf hstep'
  have hUT (y : Euclidean n) (hy : y ∈ U) : ball y r ⊆ T := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt
      (by linarith only [mem_ball.mp hz, mem_ball.mp hy, hR', hrR]))
  obtain ⟨g, hg, γ, C, hγ, hC, hbound⟩ := exists_holderOn_ae_eq_of_ballExcess_decay volume
    measurableSet_ball measure_ball_ne_top measurableSet_ball hr hθ hθ₁ hκ.le hκ₁ hB hUT hf hdecay
  obtain ⟨J, hJ⟩ := M.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr gradientMatrix_injective)
  let P := J.toContinuousLinearMap
  have hP₀ : 0 ≤ ‖P‖ := norm_nonneg P
  let H := P ∘ g
  have hH : H =ᵐ[volume.restrict U] G := by
    filter_upwards [hg] with y hy
    change P (g y) = G y
    rw [hy]
    exact LinearMap.congr_fun hJ (G y)
  refine ⟨U, H, isOpen_ball, mem_ball_self (by positivity),
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hclosed,
    hH, γ, ‖P‖ * C, hγ, mul_nonneg hP₀ hC, ?_⟩
  intro y hy z hz
  have hP : dist (P (g y)) (P (g z)) ≤ ‖P‖ * dist (g y) (g z) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact P.le_opNorm _
  exact hP.trans ((mul_le_mul_of_nonneg_left (hbound y hy z hz) hP₀).trans_eq
    (by rw [mul_assoc]))

/-- The weak gradient of a linear solution with Hölder coefficients and
Hölder right-hand-side flux has a local Hölder representative. -/
theorem exists_holder_linear_solution {n N : ℕ} (hn : 2 ≤ n)
    {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {A : Euclidean n → GradientMatrix N n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    {f : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    {u : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    (hu : HasLocalW12Gradient Ω u G) (hsol : SolvesVariableLinearSystem A f Ω G)
    {ν L β C : ℝ} (hν : 0 < ν) (hβ : 0 < β) (hC : 0 ≤ C)
    (hL : ∀ x ∈ Ω, ‖A x‖ ≤ L)
    (hell : ∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    (hAβ : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (A x) (A y) ≤ C * dist x y ^ β)
    (hfβ : ∀ x ∈ Ω, ∀ y ∈ Ω, dist (f x) (f y) ≤ C * dist x y ^ β)
    {x : Euclidean n} (hx : x ∈ Ω) :
    ∃ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ H =ᵐ[volume.restrict U] G ∧
      ∃ γ C' : ℝ, 0 < γ ∧ 0 ≤ C' ∧
        ∀ y ∈ U, ∀ z ∈ U, dist (H y) (H z) ≤ C' * dist y z ^ γ := by
  obtain ⟨θ, R, K, hθ, hθ₁, hR, hK, hstep⟩ :=
    exists_linearSchauder_oneScale hn hu hsol hν hβ hC hL hell hAβ hfβ
  exact exists_holder_linear_solution_of_schauder_step hu hθ (hθ₁.trans_lt (by norm_num))
    hR hK hβ hstep (by rwa [hΩ.interior_eq])

end FatSingularSets
