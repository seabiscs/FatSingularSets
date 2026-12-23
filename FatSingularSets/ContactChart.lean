module

public import FatSingularSets.ContactEnvelope
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Smoothness of the contact envelope in embedded coordinates

The translated quadratic minimizers converge to the contact point.
The equation for a minimizing parameter has an invertible derivative by
secant positivity and injectivity of the chart derivative.
-/

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The polar form bundled as a continuous bilinear map. -/
noncomputable def continuousPolar (P : QuadraticForm ℝ V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp P.polarBilin).toContinuousLinearMap

@[simp] theorem continuousPolar_apply (P : QuadraticForm ℝ V) (x v : V) :
    continuousPolar P x v = P.polarBilin x v := rfl

theorem continuousPolar_diag (P : QuadraticForm ℝ V) (v : V) :
    continuousPolar P v v = 2 * P v := by
  rw [continuousPolar_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, two_mul]

theorem contDiff_quadraticForm (P : QuadraticForm ℝ V) {n : WithTop ℕ∞} :
    ContDiff ℝ n P := by
  have he : (fun x => (1 / 2 : ℝ) * continuousPolar P x x) = P := by
    funext x
    rw [continuousPolar_diag]
    ring
  rw [← he]
  exact contDiff_const.mul ((continuousPolar P).contDiff.clm_apply contDiff_id)

theorem hasFDerivAt_quadraticForm (P : QuadraticForm ℝ V) (x : V) :
    HasFDerivAt P (continuousPolar P x) x := by
  let B := continuousPolar P
  have hb := ((B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)).const_mul (1 / 2)
  have he : (fun z => (1 / 2 : ℝ) * B z z) = P := by
    funext z
    rw [continuousPolar_diag P z]
    ring
  have hb' := hb.congr_of_eventuallyEq (.of_forall fun z => (congrFun he z).symm)
  refine hb'.congr_fderiv ?_
  ext v
  change (1 / 2 : ℝ) * (B x v + B v x) = B x v
  have hs : B v x = B x v := by
    simp only [B, continuousPolar_apply, QuadraticMap.polarBilin_apply_apply]
    exact QuadraticMap.polar_comm P v x
  rw [hs]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The secant inequality passes to the differential of a local parametrization. -/
theorem contact_tangent_coercivity (P : QuadraticForm ℝ V) {σ : ℝ} {K : Set V}
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    {w : E → V} (hK : ∀ᶠ z in 𝓝 (0 : E), w z ∈ K)
    {D : E →L[ℝ] V} (hD : HasFDerivAt w D 0) (v : E) :
    σ * ‖D v‖ ^ 2 ≤ P (D v) := by
  let a := fun t : ℝ => w (t • v)
  have hline : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hline.tendsto 0
  have ha : HasDerivAt a (D v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hd : HasFDerivAt w D ((0 : ℝ) • v) := by simpa only [zero_smul] using hD
    exact hd.comp_hasDerivAt 0 hl
  have hlim := ha.tendsto_slope_zero
  have hp := (contDiff_quadraticForm P (n := 0)).continuous.continuousAt.tendsto.comp hlim
  have hn := (continuous_const.mul (continuous_norm.pow 2) :
      Continuous (fun z : V => σ * ‖z‖ ^ 2)).continuousAt.tendsto.comp hlim
  apply le_of_tendsto_of_tendsto hn hp
  have hK0 : w (0 : E) ∈ K := hK.self_of_nhds
  filter_upwards [(ht.eventually hK).filter_mono nhdsWithin_le_nhds] with t hs
  have he := hsec _ hs _ hK0
  change σ * ‖t⁻¹ • (a (0 + t) - a 0)‖ ^ 2 ≤ P (t⁻¹ • (a (0 + t) - a 0))
  simp only [zero_add, a, zero_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    QuadraticMap.map_smul, smul_eq_mul]
  calc
    _ = (t⁻¹) ^ 2 * (σ * ‖w (t • v) - w 0‖ ^ 2) := by ring
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left he (mul_self_nonneg _)

private theorem contactStationarity_right_derivative (P : QuadraticForm ℝ V)
    {w : E → V} (hw : ContDiffAt ℝ (↑(⊤ : ℕ∞)) w 0) :
    let B := continuousPolar P
    let D := fderiv ℝ w (0 : E)
    let F : V × E → E →L[ℝ] ℝ := fun q => (B (w q.2 - q.1)).comp (fderiv ℝ w q.2)
    ∀ v, (fderiv ℝ F (w 0, 0) ∘L ContinuousLinearMap.inr ℝ V E) v =
      (B (D v)).comp D := by
  dsimp only
  intro v
  let B := continuousPolar P
  let D := fderiv ℝ w (0 : E)
  let F : V × E → E →L[ℝ] ℝ := fun q => (B (w q.2 - q.1)).comp (fderiv ℝ w q.2)
  have hw' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ w) (0 : E) := hw.fderiv_right (by simp)
  have hd : HasFDerivAt w D 0 := (hw.differentiableAt (by simp)).hasFDerivAt
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) F (w 0, 0) := by
    have h₁ := (hw.comp (w 0, (0 : E)) contDiffAt_snd).sub contDiffAt_fst
    exact (B.contDiff.contDiffAt.comp (w 0, (0 : E)) h₁).clm_comp
      (hw'.comp (w 0, (0 : E)) contDiffAt_snd)
  let L := ContinuousLinearMap.inr ℝ V E
  let b := fun z : E => (w 0, z)
  have hb : HasFDerivAt b L 0 := (hasFDerivAt_const (w 0) (0 : E)).prodMk (hasFDerivAt_id (0 : E))
  have hf₁ := ((hf.differentiableAt (by simp)).hasFDerivAt).comp (0 : E) hb
  have hB := B.hasFDerivAt.comp (0 : E) (hd.sub (hasFDerivAt_const (w 0) (0 : E)))
  have hf₂ := hB.clm_comp (hw'.differentiableAt (by simp)).hasFDerivAt
  have hval := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v) (hf₁.unique hf₂)
  simpa only [F, b, L, ContinuousLinearMap.comp_apply, add_apply, map_zero, sub_self,
    sub_zero, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, zero_apply,
    zero_add, Function.comp_apply, Pi.sub_apply] using hval

variable [FiniteDimensional ℝ E]

private theorem eventually_contDiffAt_implicit
    {F : V × E → E →L[ℝ] ℝ} {a : V} {b : E}
    (hF : ∀ᶠ p in 𝓝 (a, b), ContDiffAt ℝ (↑(⊤ : ℕ∞)) F p)
    (hInv : (fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ V E).IsInvertible) :
    let hh := hF.self_of_nhds
    let hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    let u := hh.implicitFunction hn hInv
    ∀ᶠ y in 𝓝 a, ContDiffAt ℝ (↑(⊤ : ℕ∞)) u y := by
  dsimp only
  have hh := hF.self_of_nhds
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let u := hh.implicitFunction hn hInv
  have hu₀ : u a = b := hh.implicitFunction_apply_self hn hInv
  have hu := hh.contDiffAt_implicitFunction hn hInv
  have hu₁ : ContDiffAt ℝ 1 u a := hu.of_le (by simp)
  have htu : Tendsto (fun y => (y, u y)) (𝓝 a) (𝓝 (a, b)) := by
    rw [← hu₀]
    exact tendsto_id.prodMk_nhds hu.continuousAt
  have hcom : ContinuousAt (fun p => fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ V E) (a, b) :=
    (hh.continuousAt_fderiv hn).clm_comp continuousAt_const
  have hI : ∀ᶠ p in 𝓝 (a, b), (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ V E).IsInvertible :=
    hcom.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hInv)
  have hsol : ∀ᶠ y in 𝓝 a, F (y, u y) = F (a, b) := hh.eventually_apply_implicitFunction hn hInv
  filter_upwards [htu.eventually hF, htu.eventually hI, hu₁.eventually (by simp),
    eventually_eventually_nhds.mpr hsol, hsol] with y hy hIy huy hloc hval
  have he := hy.eventually_apply_eq_iff_implicitFunction hn hIy
  have hyu : Tendsto (fun t => (t, u t)) (𝓝 y) (𝓝 (y, u y)) :=
    tendsto_id.prodMk_nhds huy.continuousAt
  refine (hy.contDiffAt_implicitFunction hn hIy).congr_of_eventuallyEq ?_
  filter_upwards [hyu.eventually he, hloc] with t ht ht'
  exact (ht.mp (ht'.trans hval.symm)).symm

/-- Smoothness of the translated infimum at a point with an embedded chart.
The local parametrization and its continuous inverse are used only near the
contact point. -/
theorem eventually_contDiffAt_translatedQuadraticInf_of_chart (P : QuadraticForm ℝ V)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2)
    {K : Set V} (hK : IsClosed K)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    {w : E → V} {c : V → E} (hws : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℝ (↑(⊤ : ℕ∞)) w z)
    (hwK : ∀ᶠ z in 𝓝 (0 : E), w z ∈ K) (hi : Function.Injective (fderiv ℝ w 0))
    (hc : ContinuousWithinAt c K (w 0)) (hc₀ : c (w 0) = 0)
    (hchart : ∀ᶠ y in 𝓝[K] (w 0), w (c y) = y) :
    ∀ᶠ y in 𝓝 (w 0), ContDiffAt ℝ (↑(⊤ : ℕ∞)) (translatedQuadraticInf P K) y := by
  classical
  have hw := hws.self_of_nhds
  let B := continuousPolar P
  let F : V × E → E →L[ℝ] ℝ := fun q => (B (w q.2 - q.1)).comp (fderiv ℝ w q.2)
  have hw0 : w (0 : E) ∈ K := hwK.self_of_nhds
  have hfN : ∀ᶠ p in 𝓝 (w 0, (0 : E)), ContDiffAt ℝ (↑(⊤ : ℕ∞)) F p := by
    have ht : Tendsto Prod.snd (𝓝 (w 0, (0 : E))) (𝓝 (0 : E)) := continuous_snd.continuousAt
    filter_upwards [ht.eventually hws] with p hp
    have h₁ := (hp.comp p contDiffAt_snd).sub contDiffAt_fst
    have h₂ : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ w) p.2 := hp.fderiv_right (by simp)
    exact (B.contDiff.contDiffAt.comp p h₁).clm_comp (h₂.comp p contDiffAt_snd)
  have hf := hfN.self_of_nhds
  have hF0 : F (w 0, 0) = 0 := by simp [F, B]
  let L := fderiv ℝ F (w 0, 0) ∘L ContinuousLinearMap.inr ℝ V E
  have hD (v : E) : L v = (B (fderiv ℝ w 0 v)).comp (fderiv ℝ w 0) :=
    contactStationarity_right_derivative P hw v
  have hpos (v : E) (hv : v ≠ 0) : 0 < L v v := by
    have hz : fderiv ℝ w 0 v ≠ 0 := fun h => hv (hi (h.trans (map_zero _).symm))
    have ht := contact_tangent_coercivity P hsec hwK (hw.differentiableAt (by simp)).hasFDerivAt v
    rw [hD, ContinuousLinearMap.comp_apply, continuousPolar_diag]
    exact mul_pos (by norm_num) ((by positivity : 0 < σ * ‖fderiv ℝ w 0 v‖ ^ 2).trans_le ht)
  have hLi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro v hv
    by_contra hn
    have hh := hpos v hn
    rw [hv, zero_apply] at hh
    exact (lt_irrefl _) hh
  let R := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := R.toLinearEquiv.finrank_eq
  have hLs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hd).mp hLi
  have hLin : L.IsInvertible := by
    let E' := (LinearEquiv.ofBijective L.toLinearMap ⟨hLi, hLs⟩).toContinuousLinearEquiv
    exact ⟨E', rfl⟩
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let u := hf.implicitFunction hn hLin
  have hu : ContDiffAt ℝ (↑(⊤ : ℕ∞)) u (w 0) := hf.contDiffAt_implicitFunction hn hLin
  have hu0 : u (w 0) = 0 := hf.implicitFunction_apply_self hn hLin
  have hchoose (y : V) : ∃ z ∈ K, IsMinOn (fun z => P (y - z)) K z :=
    exists_isMinOn_quadratic_contact P (contDiff_quadraticForm P (n := 0)).continuous hM hσ hP hK
      ⟨_, hw0⟩ hsec y
  choose z hzK hz using hchoose
  have htz : Tendsto z (𝓝 (w 0)) (𝓝[K] (w 0)) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨tendsto_quadratic_minimizers P hM hσ hP hsec hw0 hzK hz,
      tendsto_principal.mpr (Eventually.of_forall hzK)⟩
  have hcv : Tendsto (fun y => c (z y)) (𝓝 (w 0)) (𝓝 (0 : E)) := by
    have hct : Tendsto c (𝓝[K] (w 0)) (𝓝 (c (w 0))) := hc
    simpa only [hc₀, Function.comp_def] using hct.comp htz
  have htc : Tendsto (fun y => (y, c (z y))) (𝓝 (w 0)) (𝓝 (w 0, 0)) :=
    tendsto_id.prodMk_nhds hcv
  have hw₁ : ContDiffAt ℝ 1 w (0 : E) := hw.of_le (by simp)
  have hwK' : ∀ᶠ v in 𝓝 (0 : E), ∀ᶠ t in 𝓝 v, w t ∈ K := eventually_eventually_nhds.mpr hwK
  have hevent : translatedQuadraticInf P K =ᶠ[𝓝 (w 0)] fun y => P (y - w (u y)) := by
    filter_upwards [htz.eventually hchart, hcv.eventually hwK', hcv.eventually
      (hw₁.eventually (by simp)), htc.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hLin)] with
      y hy hwKloc hwloc hEq
    have hmin : IsLocalMin (fun v => P (y - w v)) (c (z y)) := by
      filter_upwards [hwKloc] with v hv
      rw [hy]
      exact hz y hv
    have hdV : HasFDerivAt (fun v => P (y - w v)) (F (y, c (z y))) (c (z y)) := by
      have hh := (hasFDerivAt_quadraticForm P (y - w (c (z y)))).comp (c (z y))
        ((hasFDerivAt_const y (c (z y))).sub (hwloc.differentiableAt (by simp)).hasFDerivAt)
      refine hh.congr_fderiv ?_
      ext v
      simp only [F, ContinuousLinearMap.comp_apply, zero_sub, neg_apply]
      change B (y - w (c (z y))) (-_) = B (w (c (z y)) - y) _
      rw [map_neg, show w (c (z y)) - y = -(y - w (c (z y))) by abel,
        map_neg, neg_apply]
    have hzF := hmin.fderiv_eq_zero
    rw [hdV.fderiv] at hzF
    have hu' : u y = c (z y) := hEq.mp (hzF.trans hF0.symm)
    rw [hu', hy, translatedQuadraticInf]
    exact IsLeast.csInf_eq ⟨⟨z y, hzK y, rfl⟩, by
      rintro _ ⟨x, hx, rfl⟩
      exact hz y hx⟩
  have huN : ∀ᶠ y in 𝓝 (w 0), ContDiffAt ℝ (↑(⊤ : ℕ∞)) u y :=
    eventually_contDiffAt_implicit hfN hLin
  have hut : Tendsto u (𝓝 (w 0)) (𝓝 (0 : E)) := by
    simpa only [hu0] using hu.continuousAt.tendsto
  filter_upwards [huN, hut.eventually hws, eventually_eventually_nhds.mpr hevent] with y huy hwy hyEq
  have hwu := hwy.comp y huy
  exact ((contDiff_quadraticForm P).contDiffAt.comp y
    (contDiffAt_id.sub hwu)).congr_of_eventuallyEq hyEq

/-- Local embedded coordinates in a Euclidean space, including the immersion
condition and a continuous inverse on the relative neighborhood. -/
def HasSmoothContactChart (K : Set V) (x : V) : Prop :=
  ∃ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → V) (c : V → EuclideanSpace ℝ (Fin d)),
    w 0 = x ∧ c x = 0 ∧
    (∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ContDiffAt ℝ (↑(⊤ : ℕ∞)) w z) ∧
    (∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), w z ∈ K) ∧
    Function.Injective (fderiv ℝ w 0) ∧ ContinuousWithinAt c K x ∧
    ∀ᶠ y in 𝓝[K] x, w (c y) = y

omit [FiniteDimensional ℝ V] in
/-- Invertible linear changes of coordinates carry embedded charts to charts. -/
theorem HasSmoothContactChart.image {K : Set V} {x : V} (h : HasSmoothContactChart K x)
    (e : V ≃L[ℝ] V) : HasSmoothContactChart (e '' K) (e x) := by
  obtain ⟨d, w, c, hw0, hc0, hws, hwK, hi, hc, hchart⟩ := h
  have ht : Tendsto e.symm (𝓝[e '' K] (e x)) (𝓝[K] x) := by
    have hh := e.symm.continuous.continuousWithinAt (s := e '' K) (x := e x)
    have hmap : MapsTo e.symm (e '' K) K :=
      fun _ ⟨y, hy, he⟩ => he ▸ (e.symm_apply_apply y).symm ▸ hy
    simpa only [e.symm_apply_apply] using hh.tendsto_nhdsWithin hmap
  refine ⟨d, e ∘ w, c ∘ e.symm, by simp [hw0], by simp [hc0], ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hws] with z hz
    exact e.contDiff.contDiffAt.comp z hz
  · filter_upwards [hwK] with z hz
    exact mem_image_of_mem _ hz
  · have hD := ((hws.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
    change Function.Injective ⇑(fderiv ℝ ((e : V →L[ℝ] V) ∘ w) 0)
    rw [((e : V →L[ℝ] V).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin d)) hD).fderiv]
    exact e.injective.comp hi
  · change Tendsto (c ∘ e.symm) _ (𝓝 ((c ∘ e.symm) (e x)))
    simpa only [Function.comp_apply, e.symm_apply_apply] using
      (show Tendsto c (𝓝[K] x) (𝓝 (c x)) from hc).comp ht
  · filter_upwards [ht.eventually hchart] with y hy
    simp only [Function.comp_apply, hy, e.apply_symm_apply]

/-- At every embedded contact point the envelope is smooth on a neighborhood. -/
theorem eventually_contDiffAt_contactEnvelope (P : QuadraticForm ℝ V)
    {M σ : ℝ} (hM : 0 ≤ M) (hσ : 0 < σ) (hP : ∀ x, |P x| ≤ M * ‖x‖ ^ 2)
    {K : Set V} (hK : IsClosed K)
    (hsec : ∀ x ∈ K, ∀ y ∈ K, σ * ‖x - y‖ ^ 2 ≤ P (x - y))
    {x : V} (hw : HasSmoothContactChart K x) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ (↑(⊤ : ℕ∞)) (contactEnvelope P K σ) z := by
  obtain ⟨d, w, c, hw0, hc0, hws, hwK, hi, hc, hchart⟩ := hw
  subst x
  filter_upwards [eventually_contDiffAt_translatedQuadraticInf_of_chart P hM hσ hP hK hsec
    hws hwK hi hc hc0 hchart] with z hz
  exact ((contDiff_quadraticForm P).contDiffAt.add
    ((contDiff_const (c := σ)).mul (contDiff_norm_sq ℝ)).contDiffAt).sub hz

end FatSingularSets
