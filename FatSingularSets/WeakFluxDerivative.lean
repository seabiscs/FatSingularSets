module

public import FatSingularSets.WeakChainRule
public import FatSingularSets.LinearSystemDerivatives

@[expose] public section

/-! # Differentiating a stationary flux in the weak sense -/

open Filter MeasureTheory Metric Function Set
open scoped ENNReal ContDiff Topology

namespace FatSingularSets

variable {n N : ℕ} {Ω : Set (Euclidean n)}

theorem HasWeakFDerivOn.directional {u : Euclidean n → Euclidean N}
    {G : Euclidean n → Euclidean n →L[ℝ] Euclidean N}
    {H : Euclidean n → Euclidean n →L[ℝ] Euclidean n →L[ℝ] Euclidean N}
    (hu : HasWeakFDerivOn Ω u G) (hg : HasWeakFDerivOn Ω G H) (d : Euclidean n) :
    HasWeakFDerivOn Ω (fun x => G x d) (fun x => H x d) := by
  let E := Euclidean n →L[ℝ] Euclidean N
  let ev : (Euclidean n →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E d
  have hl := ev.locallyIntegrableOn_comp hg.2.1
  refine ⟨(ContinuousLinearMap.apply ℝ (Euclidean N) d).locallyIntegrableOn_comp hg.1,
    hl, ?_⟩
  intro φ hφ v
  let ψ (z : Euclidean n) (x : Euclidean n) := fderiv ℝ φ x z
  have ht (z) : SmoothCompactlySupportedIn Ω (ψ z) := ⟨
    (ContinuousLinearMap.apply ℝ ℝ z).contDiff.comp (hφ.1.fderiv_right (by simp)),
    hφ.2.1.fderiv_apply ℝ z, (tsupport_fderiv_apply_subset ℝ z).trans hφ.2.2⟩
  have he (x) (z w : Euclidean n) :
      fderiv ℝ (ψ z) x w = fderiv ℝ (fderiv ℝ φ) x w z := by
    let L := ContinuousLinearMap.apply ℝ ℝ z
    have hh := (hφ.1.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x
    change fderiv ℝ (L ∘ fderiv ℝ φ) x w = _
    rw [fderiv_comp _ L.differentiableAt hh, L.fderiv]
    rfl
  have hsym (x) : fderiv ℝ (ψ d) x v = fderiv ℝ (ψ v) x d := by
    rw [he, he]
    exact hφ.1.contDiffAt.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) v d
  have h₁ := (hg.clm_comp (ContinuousLinearMap.apply ℝ (Euclidean N) v)).2.2 φ hφ d
  change (∫ x, φ x • H x d v) = -(∫ x, ψ d x • G x v) at h₁
  rw [h₁, hu.2.2 _ (ht d) v]
  change _ = -(∫ x, ψ v x • G x d)
  rw [hu.2.2 _ (ht v) d]
  simp_rw [hsym]

theorem HasWeakFDerivOn.dual_test {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {Q : Euclidean n → Y →L[ℝ] ℝ}
    {D : Euclidean n → Euclidean n →L[ℝ] Y →L[ℝ] ℝ}
    (hq : HasWeakFDerivOn Ω Q D) {φ : Euclidean n → Y}
    (hφ : SmoothCompactlySupportedIn Ω φ) (d : Euclidean n) :
    (∫ x, D x d (φ x)) = -(∫ x, Q x (fderiv ℝ φ x d)) := by
  let b := Module.finBasis ℝ Y
  let I := Fin (Module.finrank ℝ Y)
  let c (i : I) := LinearMap.toContinuousLinearMap (b.coord i)
  let ψ (i : I) := c i ∘ φ
  have ht (i : I) : SmoothCompactlySupportedIn Ω (ψ i) :=
    ⟨(c i).contDiff.comp hφ.1, hφ.2.1.comp_left (map_zero (c i)),
      (tsupport_comp_subset (map_zero (c i)) φ).trans hφ.2.2⟩
  let ev (i : I) := ContinuousLinearMap.apply ℝ ℝ (b i)
  let f (i : I) (x : Euclidean n) := ψ i x • D x d (b i)
  let g (i : I) (x : Euclidean n) := fderiv ℝ (ψ i) x d • Q x (b i)
  have hf (i : I) : Integrable (f i) := by
    have h := hq.clm_comp (ev i)
    exact integrable_test_smul ((ContinuousLinearMap.apply ℝ ℝ d).locallyIntegrableOn_comp
      h.2.1) (ht i).1.continuous (ht i).2.1 (ht i).2.2
  have hg (i : I) : Integrable (g i) := by
    exact integrable_test_smul (hq.clm_comp (ev i)).1
      ((ContinuousLinearMap.apply ℝ ℝ d).continuous.comp ((ht i).1.continuous_fderiv (by simp)))
      ((ht i).2.1.fderiv_apply ℝ d) ((tsupport_fderiv_apply_subset ℝ d).trans (ht i).2.2)
  have hsum (A : Y →L[ℝ] ℝ) (y : Y) : A y = ∑ i, c i y • A (b i) := by
    calc
      _ = A (∑ i, b.repr y i • b i) := congrArg A (b.sum_repr y).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]; rfl
  have he (i : I) (x) : fderiv ℝ (ψ i) x d = c i (fderiv ℝ φ x d) := by
    rw [show ψ i = c i ∘ φ by rfl, fderiv_comp _ (c i).differentiableAt
      (hφ.1.differentiable (by simp) _), (c i).fderiv]
    rfl
  have h₁ : (fun x => D x d (φ x)) = fun x => ∑ i, f i x :=
    funext fun x => hsum (D x d) _
  have h₂ : (fun x => Q x (fderiv ℝ φ x d)) = fun x => ∑ i, g i x := by
    funext x
    simp only [g, he]
    exact hsum (Q x) _
  rw [h₁, h₂, integral_finsetSum _ (fun i _ => hf i), integral_finsetSum _ (fun i _ => hg i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hq.clm_comp (ev i)).2.2 _ (ht i) d

/-- Distributional stationarity of the flux, tested globally with support
contained in the open set. -/
def StationaryFlux (Ω : Set (Euclidean n))
    (Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ) : Prop :=
  ∀ φ : Euclidean n → Euclidean N, SmoothCompactlySupportedIn Ω φ →
    (∫ x, Q x (gradientMatrix (fderiv ℝ φ x))) = 0

theorem StationaryFlux.mono {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    (h : StationaryFlux Ω Q) {U : Set (Euclidean n)} (hs : U ⊆ Ω) : StationaryFlux U Q :=
  fun φ hφ => h φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hs⟩

theorem StationaryFlux.weakDerivative {Q : Euclidean n → GradientMatrix N n →L[ℝ] ℝ}
    {D : Euclidean n → Euclidean n →L[ℝ] GradientMatrix N n →L[ℝ] ℝ}
    (hs : StationaryFlux Ω Q) (hQ : HasWeakFDerivOn Ω Q D) (d : Euclidean n) :
    StationaryFlux Ω (fun x => D x d) := by
  intro φ hφ
  let ψ (x : Euclidean n) := fderiv ℝ φ x d
  have hψ : SmoothCompactlySupportedIn Ω ψ := ⟨
    (ContinuousLinearMap.apply ℝ (Euclidean N) d).contDiff.comp (hφ.1.fderiv_right (by simp)),
    hφ.2.1.fderiv_apply ℝ d, (tsupport_fderiv_apply_subset ℝ d).trans hφ.2.2⟩
  let M := gradientMatrixCLM n N
  have hm : SmoothCompactlySupportedIn Ω (M ∘ fderiv ℝ φ) := ⟨
    M.contDiff.comp (hφ.1.fderiv_right (by simp)), (hφ.2.1.fderiv ℝ).comp_left (map_zero M),
    (tsupport_comp_subset (map_zero M) _).trans ((tsupport_fderiv_subset ℝ).trans hφ.2.2)⟩
  refine (hQ.dual_test hm d).trans ?_
  have he (x) : fderiv ℝ (M ∘ fderiv ℝ φ) x d = gradientMatrix (fderiv ℝ ψ x) :=
    gradientMatrix_derivative_direction hφ.1 x d
  simp_rw [he, hs ψ hψ, neg_zero]

theorem HasWeakFDerivOn.prod_fields {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {u : Euclidean n → Y} {v : Euclidean n → Z}
    {G : Euclidean n → Euclidean n →L[ℝ] Y} {H : Euclidean n → Euclidean n →L[ℝ] Z}
    (hu : HasWeakFDerivOn Ω u G) (hv : HasWeakFDerivOn Ω v H) :
    HasWeakFDerivOn Ω (fun x => (u x, v x)) (fun x => (G x).prod (H x)) := by
  let L := ContinuousLinearMap.inl ℝ Y Z
  let R := ContinuousLinearMap.inr ℝ Y Z
  have h₁ := hu.clm_comp L
  have h₂ := hv.clm_comp R
  have hU : (fun x => (u x, v x)) = (L ∘ u) + (R ∘ v) := by ext <;> simp [L, R]
  have hG : (fun x => (G x).prod (H x)) =
      (fun x => L.comp (G x)) + (fun x => R.comp (H x)) := by ext <;> simp [L, R]
  rw [hU, hG]
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_⟩
  intro φ hφ d
  have ht := (hφ.1.fderiv_right (m := 1) (by simp)).continuous
  have hd : Continuous (fun x => fderiv ℝ φ x d) := (ContinuousLinearMap.apply ℝ ℝ d).continuous.comp ht
  have hts := (tsupport_fderiv_apply_subset (f := φ) ℝ d).trans hφ.2.2
  let ev := ContinuousLinearMap.apply ℝ (Y × Z) d
  simp only [Pi.add_apply, add_apply, smul_add]
  rw [integral_add (integrable_test_smul (f := fun x => (L.comp (G x)) d) (ev.locallyIntegrableOn_comp h₁.2.1)
        hφ.1.continuous hφ.2.1 hφ.2.2)
      (integrable_test_smul (f := fun x => (R.comp (H x)) d) (ev.locallyIntegrableOn_comp h₂.2.1) hφ.1.continuous hφ.2.1 hφ.2.2),
    integral_add (integrable_test_smul h₁.1 hd (hφ.2.1.fderiv_apply ℝ d) hts)
      (integrable_test_smul h₂.1 hd (hφ.2.1.fderiv_apply ℝ d) hts),
    h₁.2.2 φ hφ d, h₂.2.2 φ hφ d, neg_add]

end FatSingularSets
