module

public import FatSingularSets.InteriorBootstrap
public import FatSingularSets.HessianRemainder

@[expose] public section

/-! # Smoothness from the differentiated autonomous Euler equation -/

open Filter MeasureTheory Metric Function Set
open scoped ENNReal ContDiff Topology

namespace FatSingularSets
namespace InteriorBootstrap

variable {n N : ℕ} {Ω : Set (Euclidean n)}
    {w : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {ν L : ℝ} {F : GradientMatrix N n → ℝ}

set_option maxHeartbeats 800000 in
theorem autonomous (hS : Schauder n N)
    (hF : IsUniformlyConvexIntegrand ν L F) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ 1 w Ω) (hbase : ∀ x ∈ Ω, LocalHolder (fderiv ℝ w) x)
    (hs : StationaryFlux Ω (fun x => fderiv ℝ F (gradientMatrix (fderiv ℝ w x))))
    (hsecond : ∀ x ∈ Ω, ∃ R : ℝ, 0 < R ∧ closedBall x R ⊆ Ω ∧
      ∃ H, HasW1pGradient 2 (ball x R) (fderiv ℝ w) H) :
    ContDiffOn ℝ ∞ w Ω := by
  let A (x : Euclidean n) := fderiv ℝ (fderiv ℝ F) (gradientMatrix (fderiv ℝ w x))
  let f : Euclidean n → FluxValue n N := fun _ => 0
  have he (x) (Z) : ν * ‖Z‖ ^ 2 ≤ A x Z Z := hF.frozenHessian_coercive _ _
  have hD (k : ℕ) : ∀ x ∈ Ω, HolderDerivatives k (fderiv ℝ w) x := by
    induction k with
    | zero => exact fun x hx => HolderDerivatives.zero_iff.mpr (hbase x hx)
    | succ k ih =>
      have hA (y) (hy : y ∈ Ω) : HolderDerivatives k A y :=
        ((ih y hy).post (gradientMatrixCLM n N).contDiff).post
          ((hF.2.2.1.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp))
      intro x hx
      obtain ⟨R, hR, hsub, H, hH⟩ := hsecond x hx
      let U := ball x (R / 2)
      have hU : U ⊆ Ω := (ball_subset_ball (half_lt_self hR).le).trans
        (ball_subset_closedBall.trans hsub)
      have hB : U ⊆ ball x R := ball_subset_ball (half_lt_self hR).le
      apply HolderDerivatives.of_eval
      intro d
      have hstat : StationaryFlux U (fun y => A y (gradientMatrix (H y d)) - f y) := by
        simp only [f, sub_zero]
        exact autonomous_stationary_directional hF.2.2.1 hΩ hw hs hsub (half_lt_self hR) hH d
      have hv := HasW1pGradient.directional
        ((HasWeakFDerivOn.of_contDiffOn hΩ hw).mono (ball_subset_closedBall.trans hsub)) hH d
      have hvU : HasW1pGradient 2 U (fun y => fderiv ℝ w y d) (fun y => H y d) :=
        ⟨hv.1.mono_measure (Measure.restrict_mono hB le_rfl),
          hv.2.1.mono_measure (Measure.restrict_mono hB le_rfl), hv.2.2.mono hB⟩
      have hc : ContinuousOn (fun y => fderiv ℝ w y d) U :=
        (ContinuousLinearMap.apply ℝ (Euclidean N) d).continuous.comp_continuousOn
          ((hw.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn.mono hU)
      have hAU := fun y hy => hA y (hU hy)
      have hf (y : Euclidean n) : HolderDerivatives k f y :=
        HolderDerivatives.of_smooth contDiff_const
      have hell := fun y (_ : y ∈ U) => he y
      obtain ⟨hcv, hβ, heq⟩ := weak_to_classical hS isOpen_ball hvU hc hstat hF.1 hell
        (fun y hy => zero_of_order (hAU y hy)) (fun y _ => zero_of_order (hf y))
      have hxU : x ∈ U := mem_ball_self (half_pos hR)
      exact of_derivative (hcv.contDiffAt (isOpen_ball.mem_nhds hxU))
        (linear hS k isOpen_ball hcv hβ heq hF.1 hell hAU (fun y _ => hf y) x hxU)
  apply contDiffOn_infty.mpr
  intro k
  cases k with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hw.continuousOn
  | succ k =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    exact ⟨hw.differentiableOn (by norm_num), by simp, HolderDerivatives.contDiffOn hΩ (hD k)⟩

/-- The second weak derivative is unchanged by replacing the first weak
derivative by its continuous representative on a smaller open ball. -/
theorem local_second {S : Set (Euclidean n)} (hS : IsOpen S)
    (hw : ContDiffOn ℝ 1 w S) (he : fderiv ℝ w =ᵐ[volume.restrict S] G)
    {x : Euclidean n} (hx : x ∈ S) {R : ℝ} (hR : 0 < R)
    {H : Euclidean n → Euclidean n →L[ℝ] Euclidean n →L[ℝ] Euclidean N}
    (hH : HasW1pGradient 2 (ball x R) G H) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ S ∧
      ∃ K, HasW1pGradient 2 (ball x r) (fderiv ℝ w) K := by
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hS.mem_nhds hx) (ball_mem_nhds x hR))
  have hs := ball_subset_closedBall.trans (hB.trans inter_subset_left)
  have ht := ball_subset_closedBall.trans (hB.trans inter_subset_right)
  have hc := (hw.fderiv_of_isOpen hS (m := 0) (by simp)).continuousOn
  have hG := hH.2.2.mono ht
  refine ⟨r, hr, hB.trans inter_subset_left, H,
    WeakChain.memLp_ball_of_continuousOn (hc.mono (hB.trans inter_subset_left)),
    hH.2.1.mono_measure (Measure.restrict_mono ht le_rfl),
    (hc.mono hs).locallyIntegrableOn measurableSet_ball, hG.2.1, ?_⟩
  intro φ hφ d
  rw [hG.2.2 φ hφ d]
  congr 1
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hS.measurableSet).mp he] with y hy
  by_cases hyS : y ∈ S
  · rw [hy hyS]
  · have hz : fderiv ℝ φ y = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hyS (hs (hφ.2.2 (tsupport_fderiv_subset ℝ hh))))
    apply ContinuousLinearMap.ext
    intro z
    simp [hz]

end InteriorBootstrap
end FatSingularSets
