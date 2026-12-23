module

public import FatSingularSets.LinearInteriorW22
public import FatSingularSets.Linearization
public import FatSingularSets.HolderDerivatives
public import FatSingularSets.RegularRepresentative

@[expose] public section

/-! # Interior bootstrapping for divergence systems

We apply the same local Schauder estimate to each differentiated equation.
The differentiated forcing contains one derivative of the coefficients and
the previous derivative of the solution.
-/

open Filter MeasureTheory Metric Function Set
open scoped ENNReal ContDiff Topology

namespace FatSingularSets

/-- Stationarity is invariant under changes of the flux on a null set. -/
theorem StationaryFlux.congr {n N : ℕ} {Ω : Set (Euclidean n)} (hΩ : IsOpen Ω)
    {Q P : Euclidean n → FluxValue n N} (h : StationaryFlux Ω Q)
    (he : P =ᵐ[volume.restrict Ω] Q) : StationaryFlux Ω P := by
  intro φ hφ
  refine (integral_congr_ae ?_).trans (h φ hφ)
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp he] with x hx
  by_cases hmem : x ∈ Ω
  · rw [hx hmem]
  · have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hmem (hφ.2.2 (tsupport_fderiv_subset ℝ hh)))
    rw [hz, ← gradientMatrixCLM_apply, map_zero, map_zero, map_zero]

namespace InteriorBootstrap

variable {n N : ℕ} {Ω : Set (Euclidean n)}
    {A : Euclidean n → SystemTensor n N} {f : Euclidean n → FluxValue n N}
    {w : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {ν : ℝ}

/-- The local Schauder conclusion used at each stage. -/
def Schauder (n N : ℕ) : Prop :=
  ∀ {Ω : Set (Euclidean n)}, IsOpen Ω →
    ∀ {A : Euclidean n → SystemTensor n N} {f : Euclidean n → FluxValue n N}
      {w : Euclidean n → Euclidean N} {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N},
      HasW1pGradient 2 Ω w G →
      StationaryFlux Ω (fun x => A x (gradientMatrix (G x)) - f x) →
      ∀ {ν : ℝ}, 0 < ν → (∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z) →
      ∀ {x : Euclidean n}, x ∈ Ω → LocalHolder A x → LocalHolder f x →
      ∃ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
        IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ H =ᵐ[volume.restrict U] G ∧ ContinuousOn H U ∧ LocalHolder H x

theorem weak_to_classical (hS : Schauder n N) (hΩ : IsOpen Ω)
    (hw : HasW1pGradient 2 Ω w G) (hc : ContinuousOn w Ω)
    (hs : StationaryFlux Ω (fun x => A x (gradientMatrix (G x)) - f x))
    (hν : 0 < ν) (hell : ∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    (hA : ∀ x ∈ Ω, LocalHolder A x) (hf : ∀ x ∈ Ω, LocalHolder f x) :
    ContDiffOn ℝ 1 w Ω ∧ (∀ x ∈ Ω, LocalHolder (fderiv ℝ w) x) ∧
      StationaryFlux Ω (fun x => A x (gradientMatrix (fderiv ℝ w x)) - f x) := by
  have hpt (x : Euclidean n) (hx : x ∈ Ω) :
      ContDiffAt ℝ 1 w x ∧ LocalHolder (fderiv ℝ w) x := by
    obtain ⟨U, H, ho, hxU, hU, he, hH, hβ⟩ :=
      hS hΩ hw hs hν hell hx (hA x hx) (hf x hx)
    obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hxU)
    have hsub := ball_subset_closedBall.trans hB
    have hb := hsub.trans hU
    have hW : HasW1pGradient 2 (ball x R) w G :=
      ⟨hw.1.mono_measure (Measure.restrict_mono hb le_rfl),
       hw.2.1.mono_measure (Measure.restrict_mono hb le_rfl), hw.2.2.mono hb⟩
    obtain ⟨v, hv, hC, hD⟩ := RegularRepresentative.on_ball (half_pos hR)
      (half_lt_self hR) hW (hH.mono hB) (ae_restrict_of_ae_restrict_of_subset hsub he)
    have hEq := Measure.eqOn_open_of_ae_eq hv isOpen_ball hC.continuousOn
      (hc.mono ((ball_subset_ball (half_lt_self hR).le).trans hb))
    have hnb := ball_mem_nhds x (half_pos hR)
    have heq : w =ᶠ[𝓝 x] v := eventually_of_mem hnb hEq.symm
    have hder : fderiv ℝ w =ᶠ[𝓝 x] H := heq.fderiv.trans (eventually_of_mem hnb hD)
    exact ⟨(hC.contDiffAt hnb).congr_of_eventuallyEq heq,
      HolderDerivatives.zero_iff.mp ((HolderDerivatives.zero_iff.mpr hβ).congr hder)⟩
  have hd : ContDiffOn ℝ 1 w Ω := fun x hx => (hpt x hx).1.contDiffWithinAt
  refine ⟨hd, fun x hx => (hpt x hx).2, hs.congr hΩ ?_⟩
  filter_upwards [(hw.2.2.ae_eq_fderiv_on hΩ Subset.rfl hd)] with x hx
  rw [hx]

theorem of_derivative {k : ℕ} {x : Euclidean n} (hw : ContDiffAt ℝ 1 w x)
    (hd : HolderDerivatives k (fderiv ℝ w) x) : HolderDerivatives (k + 1) w x :=
  HolderDerivatives.succ_iff.mpr ⟨hw, fun d =>
    hd.post (ContinuousLinearMap.apply ℝ (Euclidean N) d).contDiff⟩

theorem zero_of_order {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {u : Euclidean n → Y} {x : Euclidean n} (h : HolderDerivatives k u x) :
    LocalHolder u x := by
  cases k with
  | zero => exact HolderDerivatives.zero_iff.mp h
  | succ k => exact LocalHolder.of_one (HolderDerivatives.succ_iff.mp h).1

set_option maxHeartbeats 800000 in
theorem linear (hS : Schauder n N) (k : ℕ)
    (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 1 w Ω)
    (hbase : ∀ x ∈ Ω, LocalHolder (fderiv ℝ w) x)
    (hs : StationaryFlux Ω (fun x => A x (gradientMatrix (fderiv ℝ w x)) - f x))
    (hν : 0 < ν) (hell : ∀ x ∈ Ω, ∀ Z, ν * ‖Z‖ ^ 2 ≤ A x Z Z)
    (hA : ∀ x ∈ Ω, HolderDerivatives k A x) (hf : ∀ x ∈ Ω, HolderDerivatives k f x) :
    ∀ x ∈ Ω, HolderDerivatives k (fderiv ℝ w) x := by
  induction k generalizing Ω w f with
  | zero => exact fun x hx => HolderDerivatives.zero_iff.mpr (hbase x hx)
  | succ k ih =>
    have hAk := fun x hx => (hA x hx).lower
    have hfk := fun x hx => (hf x hx).lower
    have hprev := ih hΩ hw hbase hs hell hAk hfk
    have hA₁ : ContDiffOn ℝ 1 A Ω := fun x hx =>
      (HolderDerivatives.succ_iff.mp (hA x hx)).1.contDiffWithinAt
    have hf₁ : ContDiffOn ℝ 1 f Ω := fun x hx =>
      (HolderDerivatives.succ_iff.mp (hf x hx)).1.contDiffWithinAt
    intro x hx
    obtain ⟨R, hR, hsub, H, hH⟩ := linear_exists_ball_hasW22Gradient hΩ hw hA₁ hf₁ hν hell hs hx
    let B := ball x (R / 2)
    let U := ball x (R / 2 / 2)
    have hB : closedBall x (R / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hR)).trans hsub
    have hUB : U ⊆ B := ball_subset_ball (half_lt_self (half_pos hR)).le
    have hU : U ⊆ Ω := hUB.trans (ball_subset_closedBall.trans hB)
    have hH' : HasW1pGradient 2 B (fderiv ℝ w) H := by
      have h := ball_subset_ball (x := x) (half_lt_self hR).le
      exact ⟨hH.1.mono_measure (Measure.restrict_mono h le_rfl),
        hH.2.1.mono_measure (Measure.restrict_mono h le_rfl), hH.2.2.mono h⟩
    apply HolderDerivatives.of_eval
    intro d
    let g := differentiatedForcing A f w d
    have hg (y) (hy : y ∈ U) : HolderDerivatives k g y := by
      have h₁ := (HolderDerivatives.succ_iff.mp (hf y (hU hy))).2 d
      have h₂ := (HolderDerivatives.succ_iff.mp (hA y (hU hy))).2 d
      exact h₁.sub (h₂.apply ((hprev y (hU hy)).post (gradientMatrixCLM n N).contDiff))
    have hstat := linear_stationary_directional hΩ hw hA₁ hf₁ hs hB
      (half_lt_self (half_pos hR)) hH' d
    have hv := HasW1pGradient.directional
      ((HasWeakFDerivOn.of_contDiffOn hΩ hw).mono (ball_subset_closedBall.trans hB)) hH' d
    have hvU : HasW1pGradient 2 U (fun y => fderiv ℝ w y d) (fun y => H y d) :=
      ⟨hv.1.mono_measure (Measure.restrict_mono hUB le_rfl),
        hv.2.1.mono_measure (Measure.restrict_mono hUB le_rfl), hv.2.2.mono hUB⟩
    have hvc : ContinuousOn (fun y => fderiv ℝ w y d) U :=
      (ContinuousLinearMap.apply ℝ (Euclidean N) d).continuous.comp_continuousOn
        ((hw.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn.mono hU)
    have he := fun y hy => hell y (hU hy)
    have hk := fun y hy => hAk y (hU hy)
    obtain ⟨hcv, hβ, heq⟩ := weak_to_classical hS isOpen_ball hvU hvc hstat hν he
      (fun y hy => zero_of_order (hk y hy)) (fun y hy => zero_of_order (hg y hy))
    have hxU : x ∈ U := mem_ball_self (half_pos (half_pos hR))
    exact of_derivative (hcv.contDiffAt (isOpen_ball.mem_nhds hxU))
      (ih isOpen_ball hcv hβ heq he hk hg x hxU)

end InteriorBootstrap
end FatSingularSets
