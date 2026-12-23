module

public import FatSingularSets.WeakFluxDerivative

@[expose] public section

/-! # The equations for directional derivatives of classical solutions -/

open Filter MeasureTheory Metric Function Set
open scoped ENNReal ContDiff Topology

namespace FatSingularSets

variable {n N : ℕ} {a : Euclidean n} {R r : ℝ} {Ω : Set (Euclidean n)}

theorem HasW1pGradient.prod_fields {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {u : Euclidean n → Y} {v : Euclidean n → Z}
    {G : Euclidean n → Euclidean n →L[ℝ] Y} {H : Euclidean n → Euclidean n →L[ℝ] Z}
    (hu : HasW1pGradient 2 Ω u G) (hv : HasW1pGradient 2 Ω v H) :
    HasW1pGradient 2 Ω (fun x => (u x, v x)) (fun x => (G x).prod (H x)) := by
  let L := ContinuousLinearMap.inl ℝ Y Z
  let P := ContinuousLinearMap.inr ℝ Y Z
  have hU : (fun x => (u x, v x)) = (L ∘ u) + (P ∘ v) := by ext <;> simp [L, P]
  have hG : (fun x => (G x).prod (H x)) =
      (fun x => L.comp (G x)) + (fun x => P.comp (H x)) := by ext <;> simp [L, P]
  refine ⟨?_, ?_, hu.2.2.prod_fields hv.2.2⟩
  · rw [hU]
    exact (hu.1.continuousLinearMap_comp L).add (hv.1.continuousLinearMap_comp P)
  · rw [hG]
    exact (hu.2.1.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ _ _ _ L)).add
      (hv.2.1.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ _ _ _ P))

theorem HasW1pGradient.postcompose {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {u : Euclidean n → Y} {G : Euclidean n → Euclidean n →L[ℝ] Y}
    (hu : HasW1pGradient 2 Ω u G) (A : Y →L[ℝ] Z) :
    HasW1pGradient 2 Ω (A ∘ u) (fun x => A.comp (G x)) :=
  ⟨hu.1.continuousLinearMap_comp A,
    hu.2.1.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ _ _ _ A),
    hu.2.2.clm_comp A⟩

theorem hasW12_on_ball_of_contDiffOn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : Euclidean n → Y} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hsub : closedBall a R ⊆ Ω) :
    HasW1pGradient 2 (ball a R) u (fderiv ℝ u) :=
  ⟨WeakChain.memLp_ball_of_continuousOn (hu.continuousOn.mono hsub),
    WeakChain.memLp_ball_of_continuousOn
      ((hu.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn.mono hsub),
    (HasWeakFDerivOn.of_contDiffOn hΩ hu).mono (ball_subset_closedBall.trans hsub)⟩

theorem HasW1pGradient.directional {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {H : Euclidean n → Euclidean n →L[ℝ] Euclidean n →L[ℝ] Euclidean N}
    (hu : HasWeakFDerivOn Ω u G) (hg : HasW1pGradient 2 Ω G H) (d : Euclidean n) :
    HasW1pGradient 2 Ω (fun x => G x d) (fun x => H x d) :=
  ⟨hg.1.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Euclidean N) d),
    hg.2.1.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Euclidean n →L[ℝ] Euclidean N) d),
    hu.directional hg.2.2 d⟩

abbrev FluxValue (n N : ℕ) := GradientMatrix N n →L[ℝ] ℝ
abbrev SystemTensor (n N : ℕ) := GradientMatrix N n →L[ℝ] FluxValue n N

variable {w : Euclidean n → Euclidean N}
    {H : Euclidean n → Euclidean n →L[ℝ] Euclidean n →L[ℝ] Euclidean N}
    {A : Euclidean n → SystemTensor n N} {f : Euclidean n → FluxValue n N}

noncomputable def differentiatedForcing (A : Euclidean n → SystemTensor n N)
    (f : Euclidean n → FluxValue n N) (w : Euclidean n → Euclidean N)
    (d x : Euclidean n) : FluxValue n N :=
  fderiv ℝ f x d - fderiv ℝ A x d (gradientMatrix (fderiv ℝ w x))

private theorem linearEvaluation {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] :
    let B := E →L[ℝ] V
    let P (p : (B × V) × E) := p.1.1 p.2 - p.1.2
    ContDiff ℝ 1 P ∧ ∀ p q : (B × V) × E, fderiv ℝ P p q = p.1.1 q.2 + q.1.1 p.2 - q.1.2 := by
  intro B P
  refine ⟨(contDiff_fst.fst.clm_apply contDiff_snd).sub contDiff_fst.snd, ?_⟩
  intro p q
  let l := ContinuousLinearMap.fst ℝ (B × V) E
  let j := ContinuousLinearMap.snd ℝ (B × V) E
  let b := (ContinuousLinearMap.fst ℝ B V).comp l
  let c := (ContinuousLinearMap.snd ℝ B V).comp l
  have hh := (b.hasFDerivAt (x := p)).clm_apply j.hasFDerivAt
  change fderiv ℝ (fun y => b y (j y) - c y) p q = _
  exact congrArg (fun D : ((B × V) × E) →L[ℝ] V => D q) (hh.sub c.hasFDerivAt).fderiv

set_option maxHeartbeats 600000 in
theorem linear_stationary_directional (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 1 w Ω)
    (hA : ContDiffOn ℝ 1 A Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hs : StationaryFlux Ω (fun x => A x (gradientMatrix (fderiv ℝ w x)) - f x))
    (hsub : closedBall a R ⊆ Ω) (hr : r < R)
    (hH : HasW1pGradient 2 (ball a R) (fderiv ℝ w) H) (d : Euclidean n) :
    StationaryFlux (ball a r) (fun x =>
      A x (gradientMatrix (H x d)) - differentiatedForcing A f w d x) := by
  let E := GradientMatrix N n
  let V := FluxValue n N
  let B := SystemTensor n N
  let M := gradientMatrixCLM n N
  let P (p : (B × V) × E) := p.1.1 p.2 - p.1.2
  obtain ⟨hp, hp'⟩ := linearEvaluation (E := E) (V := V)
  change ContDiff ℝ 1 P at hp
  have hpair := ((hasW12_on_ball_of_contDiffOn hΩ hA hsub).prod_fields
    (hasW12_on_ball_of_contDiffOn hΩ hf hsub)).prod_fields (hH.postcompose M)
  have hc := (hA.continuousOn.prodMk hf.continuousOn).prodMk
    (M.continuous.comp_continuousOn ((hw.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn))
  have hchain := WeakChain.comp hr hpair (hc.mono hsub) hp
  have hQ := (hs.mono ((ball_subset_ball hr.le).trans (ball_subset_closedBall.trans hsub))).weakDerivative
    hchain.2.2 d
  intro φ hφ
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hQ φ hφ)
  simp only [ContinuousLinearMap.comp_apply]
  simp only [differentiatedForcing, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, M, gradientMatrixCLM_apply]
  refine Eq.trans ?_ (congrArg (fun Q : V => Q (gradientMatrix (fderiv ℝ φ x)))
    (hp' ((A x, f x), gradientMatrix (fderiv ℝ w x))
      ((fderiv ℝ A x d, fderiv ℝ f x d), gradientMatrix (H x d))).symm)
  simp only [add_apply, sub_apply]
  abel

theorem autonomous_stationary_directional {F : GradientMatrix N n → ℝ}
    (hF : ContDiff ℝ ∞ F) (hΩ : IsOpen Ω) (hw : ContDiffOn ℝ 1 w Ω)
    (hs : StationaryFlux Ω (fun x => fderiv ℝ F (gradientMatrix (fderiv ℝ w x))))
    (hsub : closedBall a R ⊆ Ω) (hr : r < R)
    (hH : HasW1pGradient 2 (ball a R) (fderiv ℝ w) H) (d : Euclidean n) :
    StationaryFlux (ball a r) (fun x =>
      fderiv ℝ (fderiv ℝ F) (gradientMatrix (fderiv ℝ w x)) (gradientMatrix (H x d))) := by
  let M := gradientMatrixCLM n N
  have hm := hH.postcompose M
  have hc := M.continuous.comp_continuousOn
    ((hw.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn)
  have hchain := WeakChain.comp hr hm (hc.mono hsub)
    (hF.fderiv_right (m := 1) (by simp))
  exact (hs.mono ((ball_subset_ball hr.le).trans (ball_subset_closedBall.trans hsub))).weakDerivative
    hchain.2.2 d

end FatSingularSets
