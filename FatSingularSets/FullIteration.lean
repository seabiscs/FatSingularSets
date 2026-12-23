module

public import FatSingularSets.IterationHolder
public import FatSingularSets.IterationSobolevScale
public import FatSingularSets.StoppingRegions

@[expose] public section

/-! Proposition 6.3 for the cell profiles, with strong local Sobolev convergence. -/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace FatSingularSets

section SobolevConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Strong Sobolev convergence on compact subsets, with classical derivatives
of the smooth approximating maps and successive weak derivatives of the limit. -/
def TendstoLocallyW2p (p : ℝ≥0∞) (u : ℕ → X → Y) (v : X → Y) : Prop :=
  ∀ K : Set X, IsCompact K →
    ∃ (G : X → X →L[ℝ] Y) (H : X → X →L[ℝ] (X →L[ℝ] Y)),
      HasW1pGradient p K v G ∧ HasW1pGradient p K G H ∧
      (∀ k, HasW1pGradient p K (u k) (fderiv ℝ (u k)) ∧
        HasW1pGradient p K (fderiv ℝ (u k)) (fderiv ℝ (fderiv ℝ (u k)))) ∧
      Tendsto (fun k => eLpNorm (u k - v) p (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fderiv ℝ (u k) - G) p (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fderiv ℝ (fderiv ℝ (u k)) - H) p (volume.restrict K))
        atTop (𝓝 0)

private theorem continuous_memLp_restrict_compact {F : Type*} [NormedAddCommGroup F]
    {f : X → F} (hf : Continuous f) {K : Set X} (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hK.isClosed.measurableSet).mpr (.of_forall hC))

omit [CompleteSpace Y] in
private theorem hasW1pGradient_restrict_compact {p : ℝ≥0∞} {f : X → Y}
    (hf : ContDiff ℝ 2 f) {K : Set X} (hK : IsCompact K) :
    HasW1pGradient p K f (fderiv ℝ f) :=
  ⟨continuous_memLp_restrict_compact hf.continuous hK p,
    continuous_memLp_restrict_compact (hf.continuous_fderiv (by norm_num)) hK p,
    (HasWeakFDerivOn.of_contDiffOn isOpen_univ
      (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn).mono (subset_univ K)⟩

omit [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [Measure.IsAddHaarMeasure (volume : Measure X)] in
private theorem derivative_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {v : ℕ → X → F} (hf : Differentiable ℝ f)
    (hv : ∀ k, Differentiable ℝ (v k)) (n : ℕ) :
    fderiv ℝ (f + ∑ k ∈ Finset.range n, v k) =
      fderiv ℝ f + ∑ k ∈ Finset.range n, fderiv ℝ (v k) := by
  funext x
  rw [fderiv_add (hf x) (DifferentiableAt.sum fun k _ => hv k x),
    fderiv_sum (fun k _ => hv k x)]
  simp only [Pi.add_apply, Finset.sum_apply]

set_option maxHeartbeats 1500000 in
private theorem tendstoLocallyW2p_series {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : X → Y} {v : ℕ → X → Y} (hf : ContDiff ℝ 3 f) (hv : ∀ k, ContDiff ℝ 3 (v k))
    (hc : ∀ k, HasCompactSupport (v k))
    (hs₀ : ∑' k, eLpNorm (v k) p (volume : Measure X) ≠ ⊤)
    (hs₁ : ∑' k, eLpNorm (fderiv ℝ (v k)) p (volume : Measure X) ≠ ⊤)
    (hs₂ : ∑' k, eLpNorm (fderiv ℝ (fderiv ℝ (v k))) p (volume : Measure X) ≠ ⊤) :
    TendstoLocallyW2p p (fun n => f + ∑ k ∈ Finset.range n, v k)
      (f + fun x => ∑' k, v k x) := by
  let _ : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
  let _ : NormedSpace ℝ (X →L[ℝ] (X →L[ℝ] Y)) := inferInstance
  let G (k : ℕ) := fderiv ℝ (v k)
  let H (k : ℕ) := fderiv ℝ (G k)
  have hvG (k : ℕ) : ContDiff ℝ 2 (G k) := (hv k).fderiv_right le_rfl
  have hvH (k : ℕ) : ContDiff ℝ 1 (H k) := (hvG k).fderiv_right le_rfl
  have hLp₀ (k : ℕ) : MemLp (v k) p (volume : Measure X) :=
    (hv k).continuous.memLp_of_hasCompactSupport (p := p) (μ := volume) (hc k)
  have hcG (k : ℕ) : HasCompactSupport (G k) := (hc k).fderiv ℝ
  have hcH (k : ℕ) : HasCompactSupport (H k) := (hcG k).fderiv ℝ
  have hLp₁ (k : ℕ) : MemLp (G k) p (volume : Measure X) :=
    (hvG k).continuous.memLp_of_hasCompactSupport (p := p) (μ := volume) (hcG k)
  have hLp₂ (k : ℕ) : MemLp (H k) p (volume : Measure X) :=
    Continuous.memLp_of_hasCompactSupport (f := H k) (p := p) (μ := volume)
      (hvH k).continuous (hcH k)
  have hweak₀ (k : ℕ) : HasW1pGradient p univ (v k) (G k) := by
    refine ⟨by simpa using hLp₀ k, by simpa using hLp₁ k, ?_⟩
    exact HasWeakFDerivOn.of_contDiffOn isOpen_univ
      ((hv k).of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn
  have hweak₁ (k : ℕ) : HasW1pGradient p univ (G k) (H k) := by
    refine ⟨by simpa using hLp₁ k, by simpa using hLp₂ k, ?_⟩
    exact HasWeakFDerivOn.of_contDiffOn isOpen_univ
      ((hvG k).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn
  have hweak := hasW2p_gradient_tsum_of_summable (Ω := (univ : Set X)) (u := v) (G := G) (H := H)
    hp hweak₀ hweak₁
    (by simpa using hs₀) (by simpa using hs₁) (by simpa using hs₂)
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hlim₀ := (memLp_tsum_and_tendsto_of_summable (f := v) hLp₀ hs₀).2
  have hlim₁ := (memLp_tsum_and_tendsto_of_summable (f := G) hLp₁ hs₁).2
  have hlim₂ := (memLp_tsum_and_tendsto_of_summable (f := H) hLp₂ hs₂).2
  intro K hK
  have hle : (volume : Measure X).restrict K ≤ volume := Measure.restrict_le_self
  have hw₀ : HasW1pGradient p K (fun x => ∑' k, v k x) (fun x => ∑' k, G k x) :=
    ⟨hweak.1.1.mono_measure (by simpa using hle), hweak.1.2.1.mono_measure (by simpa using hle),
      hweak.1.2.2.mono (subset_univ K)⟩
  have hw₁ : HasW1pGradient p K (fun x => ∑' k, G k x) (fun x => ∑' k, H k x) :=
    ⟨hw₀.2.1, hweak.2.2.1.mono_measure (by simpa using hle), hweak.2.2.2.mono (subset_univ K)⟩
  have hfG : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hsum₁ (n : ℕ) : fderiv ℝ (f + ∑ k ∈ Finset.range n, v k) =
      fderiv ℝ f + ∑ k ∈ Finset.range n, G k :=
    derivative_sum (v := v) (hf.differentiable (by norm_num))
      (fun k => (hv k).differentiable (by norm_num)) n
  have hsum₂ (n : ℕ) : fderiv ℝ (fderiv ℝ f + ∑ k ∈ Finset.range n, G k) =
      fderiv ℝ (fderiv ℝ f) + ∑ k ∈ Finset.range n, H k :=
    derivative_sum (v := G) (hfG.differentiable (by norm_num))
      (fun k => (hvG k).differentiable (by norm_num)) n
  have hsmooth (n : ℕ) : ContDiff ℝ 3 (f + ∑ k ∈ Finset.range n, v k) := by
    apply hf.add
    rw [show (∑ k ∈ Finset.range n, v k) = fun x => ∑ k ∈ Finset.range n, v k x from
      funext (fun x => Finset.sum_apply x (Finset.range n) v)]
    exact ContDiff.sum (s := Finset.range n) fun k _ => hv k
  have happrox (n : ℕ) :
      HasW1pGradient p K (f + ∑ k ∈ Finset.range n, v k)
        (fderiv ℝ (f + ∑ k ∈ Finset.range n, v k)) ∧
      HasW1pGradient p K (fderiv ℝ (f + ∑ k ∈ Finset.range n, v k))
        (fderiv ℝ (fderiv ℝ (f + ∑ k ∈ Finset.range n, v k))) :=
    ⟨hasW1pGradient_restrict_compact ((hsmooth n).of_le (by norm_num)) hK,
      hasW1pGradient_restrict_compact ((hsmooth n).fderiv_right le_rfl) hK⟩
  refine ⟨fderiv ℝ f + fun x => ∑' k, G k x,
    fderiv ℝ (fderiv ℝ f) + fun x => ∑' k, H k x,
    (hasW1pGradient_restrict_compact (hf.of_le (by norm_num)) hK).add hw₀,
    (hasW1pGradient_restrict_compact hfG hK).add hw₁, happrox, ?_, ?_, ?_⟩
  · simp only [add_sub_add_left_eq_sub]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim₀
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hle)
  · simp only [hsum₁, add_sub_add_left_eq_sub]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim₁
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hle)
  · simp only [hsum₁, hsum₂, add_sub_add_left_eq_sub]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim₂
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hle)

set_option maxHeartbeats 1000000 in
/-- The subcritical factors in the iteration give strong convergence on every
compact set for the approximants including their common smooth base. -/
theorem tendstoLocallyW2p_iterationProfile {m : ℕ} {r Λ : ℝ} {center : Fin m → X}
    {B : Set X} {U₀ U₁ : X → Y}
    (hr : 0 < r) (hΛ : 0 ≤ Λ) (hd : Module.finrank ℝ X = 3)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint
      (iterationCellMap r center i '' B) (iterationCellMap r center j '' B))
    (hB : IsCompact B) (hvB : tsupport (U₁ - U₀) ⊆ B)
    (hU₀ : ContDiff ℝ 3 U₀) (hU₁ : ContDiff ℝ 3 U₁)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hfactor : ∀ j : ℕ, j ≤ 2 →
      (m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ p.toReal < 1) :
    TendstoLocallyW2p p (iterationProfile r (r * Λ) center U₀ U₁)
      (iterationLimit r (r * Λ) center U₀ U₁) := by
  let v₀ := U₁ - U₀
  let v := iterationCorrection r (r * Λ) center v₀
  let G (k : ℕ) := fderiv ℝ (v k)
  let H (k : ℕ) := fderiv ℝ (G k)
  have hv₀ : ContDiff ℝ 3 v₀ := hU₁.sub hU₀
  have hcomp : HasCompactSupport v₀ := hB.of_isClosed_subset isClosed_closure hvB
  have hv (k : ℕ) : ContDiff ℝ 3 (v k) := iterationCorrection_contDiff hv₀ k
  have hc (k : ℕ) : HasCompactSupport (v k) :=
    iterationCorrection_hasCompactSupport hr.ne' hcomp subset_closure k
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀.ne' hpt
  have hmeas (j : ℕ) (hj : j ≤ 2) (k : ℕ) :
      AEStronglyMeasurable (iteratedFDeriv ℝ j (v k)) (volume : Measure X) :=
    ((hv k).continuous_iteratedFDeriv
      (by exact_mod_cast (show j ≤ 3 by omega))).aestronglyMeasurable
  have hnorm (j : ℕ) (hj : j ≤ 2) :
      ∑' k, eLpNorm (iteratedFDeriv ℝ j (v k)) p (volume : Measure X) ≠ ⊤ := by
    have hj₃ : ((j + 1 : ℕ) : ℕ∞ω) ≤ 3 := by
      exact_mod_cast (show j + 1 ≤ 3 by omega)
    have hjv : ContDiff ℝ (j + 1 : ℕ) v₀ := hv₀.of_le hj₃
    have hvLp : MemLp (iteratedFDeriv ℝ j v₀) p (volume : Measure X) :=
      (hjv.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_succ j)).memLp_of_hasCompactSupport
        (hcomp.iteratedFDeriv (𝕜 := ℝ) j)
    have hC := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀.ne' hpt hvLp.eLpNorm_lt_top
    apply tsum_eLpNorm_ne_top_of_geometric_lintegral_bound hp₀ hpt hC.ne
      (ENNReal.ofReal_lt_one.mpr (hfactor j hj)) (hmeas j hj)
    intro k
    rw [lintegral_iteratedFDeriv_iterationCorrection_three volume hr hΛ hd hinside hsep hvB hjv hq,
      mul_comm]
  have h₀ (k : ℕ) : eLpNorm (v k) p volume = eLpNorm (iteratedFDeriv ℝ 0 (v k)) p volume :=
    eLpNorm_congr_norm_ae (hv k).continuous.aestronglyMeasurable
      (hmeas 0 (by omega) k) (.of_forall fun _ => norm_iteratedFDeriv_zero.symm)
  have hG (k : ℕ) : ContDiff ℝ 2 (G k) := (hv k).fderiv_right le_rfl
  have h₁ (k : ℕ) : eLpNorm (G k) p volume = eLpNorm (iteratedFDeriv ℝ 1 (v k)) p volume :=
    eLpNorm_congr_norm_ae (hG k).continuous.aestronglyMeasurable
      (hmeas 1 (by omega) k) (.of_forall fun _ => (norm_iteratedFDeriv_one (v k)).symm)
  have h₂ (k : ℕ) : eLpNorm (H k) p volume = eLpNorm (iteratedFDeriv ℝ 2 (v k)) p volume := by
    apply eLpNorm_congr_norm_ae ((hG k).continuous_fderiv (by norm_num)).aestronglyMeasurable
      (hmeas 2 le_rfl k)
    exact .of_forall fun x =>
      (norm_iteratedFDeriv_one (x := x) (G k)).symm.trans
        (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := v k) (x := x))
  have hprofile (n : ℕ) : iterationProfile r (r * Λ) center U₀ U₁ n = U₀ + ∑ k ∈ Finset.range n, v k := by
    funext x
    simp only [iterationProfile, Pi.add_apply, Finset.sum_apply, v, v₀]
  have hlimit : iterationLimit r (r * Λ) center U₀ U₁ = U₀ + fun x => ∑' k, v k x := rfl
  rw [funext hprofile, hlimit]
  exact tendstoLocallyW2p_series hp hU₀ hv hc
    (by simpa only [h₀] using hnorm 0 (by omega))
    (by simpa only [← h₁] using hnorm 1 (by omega))
    (by simpa only [← h₂] using hnorm 2 le_rfl)

end SobolevConvergence

namespace CellMap

open ModelMap (Vec3 g)
open CellCutoff (center transitionScale branchMean)
open CellQuadratic (Target scalarBlocks)

private noncomputable def exteriorProfile (l m : ℕ) (K β : ℝ) (x : Vec3) : Target l m :=
  WithLp.toLp 2 (scalarBlocks (branchMean m) (K⁻¹ • g l β x), 0)

private theorem contDiffOn_exteriorProfile (l m : ℕ) (K β : ℝ) :
    ContDiffOn ℝ (2 : ℕ∞ω) (exteriorProfile l m K β) ({0}ᶜ : Set Vec3) := by
  intro x hx
  have hg := ModelMap.contDiffOn_g l β (n := (2 : ℕ∞ω)) x hx
  have hcone : ContDiffWithinAt ℝ (2 : ℕ∞ω)
      (fun y => scalarBlocks (branchMean m) (K⁻¹ • g l β y)) ({0}ᶜ : Set Vec3) x := by
    apply contDiffWithinAt_piLp' 2
    intro i
    exact (hg.const_smul K⁻¹).const_smul (branchMean m i)
  exact WithLp.contDiff_toLp.contDiffAt.comp_contDiffWithinAt x
    (hcone.prodMk contDiffWithinAt_const)

private theorem exteriorProfile_smul (l m : ℕ) (K : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : 0 ≤ t) (x : Vec3) :
    exteriorProfile l m K β (t • x) = t ^ β • exteriorProfile l m K β x := by
  rw [exteriorProfile, exteriorProfile, ModelMap.g_smul l hβ ht, ← WithLp.toLp_smul]
  congr 1
  apply Prod.ext
  · apply PiLp.ext
    intro i
    simp only [scalarBlocks, Prod.smul_fst, PiLp.smul_apply, smul_smul]
    congr 1
    ring
  · exact (smul_zero _).symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem fderiv_exteriorProfile_smul (l m : ℕ) (K : ℝ) {β t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) {x : Vec3} (hx : x ≠ 0) :
    fderiv ℝ (exteriorProfile l m K β) (t • x) =
      t ^ (β - 1) • fderiv ℝ (exteriorProfile l m K β) x := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let E := exteriorProfile l m K β
  let L : Vec3 →L[ℝ] Vec3 := t • ContinuousLinearMap.id ℝ Vec3
  have hd {y : Vec3} (hy : y ≠ 0) : DifferentiableAt ℝ E y :=
    ((contDiffOn_exteriorProfile l m K β).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num)
  have h₁ : HasFDerivAt (fun y : Vec3 => E (t • y)) ((fderiv ℝ E (t • x)).comp L) x :=
    (hd (smul_ne_zero ht.ne' hx)).hasFDerivAt.comp x L.hasFDerivAt
  have h₂ : HasFDerivAt (fun y : Vec3 => E (t • y)) (t ^ β • fderiv ℝ E x) x :=
    ((hd hx).hasFDerivAt.const_smul (t ^ β)).congr_of_eventuallyEq
      (.of_forall (exteriorProfile_smul l m K hβ ht.le))
  apply ContinuousLinearMap.ext
  intro z
  have heq := congrArg (fun D : Vec3 →L[ℝ] Target l m => D z) (h₁.fderiv.symm.trans h₂.fderiv)
  change fderiv ℝ E (t • x) (t • z) = t ^ β • fderiv ℝ E x z at heq
  rw [map_smul] at heq
  have he := congrArg (fun w : Target l m => t⁻¹ • w) heq
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at he
  rwa [← Real.rpow_neg_one t, ← Real.rpow_add ht, show (-1 : ℝ) + β = β - 1 by ring] at he

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The derivative of the smooth initial profile is bounded on all of `ℝ³`.
Outside the cutoff it is homogeneous of nonpositive degree. -/
theorem initialProfile_fderiv_bounded (l m : ℕ) {R K γ : ℝ} (hR : 1 ≤ R)
    (hγ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec3, ‖fderiv ℝ (initialProfile l m R K γ) x‖ ≤ C := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  let E := exteriorProfile l m K (1 - γ)
  let U₀ := initialProfile l m R K γ
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hE := (contDiffOn_exteriorProfile l m K (1 - γ)).continuousOn_fderiv_of_isOpen
    isOpen_compl_singleton (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hsphere : sphere (0 : Vec3) 1 ⊆ ({0}ᶜ : Set Vec3) := by
    intro z hz hzero
    have h : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    change z = 0 at hzero
    simp [hzero] at h
  let opNormed : SeminormedAddCommGroup (Vec3 →L[ℝ] Target l m) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hnorm : Continuous (fun A : Vec3 →L[ℝ] Target l m => ‖A‖) :=
    @continuous_norm _ opNormed.toSeminormedAddGroup
  have hEc : ContinuousOn (fun z => ‖fderiv ℝ E z‖) (sphere (0 : Vec3) 1) :=
    hnorm.comp_continuousOn (hE.mono hsphere)
  obtain ⟨C₁, hC₁⟩ := (isCompact_sphere (0 : Vec3) 1).bddAbove_image hEc
  have h₀c : Continuous (fun z => ‖fderiv ℝ U₀ z‖) := hnorm.comp
    ((contDiff_initialProfile l m hR₀ K γ).continuous_fderiv (by simp))
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Vec3) (2 * R)).bddAbove_image h₀c.continuousOn
  refine ⟨max C₀ (max 0 C₁), le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ 2 * R
  · exact (hC₀ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx))).trans (le_max_left _ _)
  · have hxnorm : 2 * R < ‖x‖ := lt_of_not_ge hx
    have ht : 0 < ‖x‖ := (by positivity : 0 < 2 * R).trans hxnorm
    let z := ‖x‖⁻¹ • x
    have hz : ‖z‖ = 1 := by
      rw [show z = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        inv_mul_cancel₀ ht.ne']
    have hz₀ : z ≠ 0 := fun he => by simp [he] at hz
    have hxeq : ‖x‖ • z = x := by
      rw [show z = ‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hAgree : U₀ =ᶠ[𝓝 x] E := by
      have ho : IsOpen {y : Vec3 | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.eventually_mem hxnorm] with y hy
      change initialProfile l m R K γ y = exteriorProfile l m K (1 - γ) y
      rw [initialProfile, CellCutoff.chi_eq_zero ((le_div_iff₀ hR₀).mpr (show 2 * R < ‖y‖ from hy).le),
        sub_zero, one_smul]
      rfl
    have hpow : ‖x‖ ^ ((1 - γ) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hxnorm, hR]) (by linarith)
    have hscale := fderiv_exteriorProfile_smul l m K (sub_pos.mpr hγ₁) ht hz₀
    rw [hxeq] at hscale
    change ‖fderiv ℝ U₀ x‖ ≤ _
    rw [hAgree.fderiv_eq, show fderiv ℝ E x = ‖x‖ ^ ((1 - γ) - 1) • fderiv ℝ E z from hscale]
    have hmul := ContinuousLinearMap.opNorm_smul_le (‖x‖ ^ ((1 - γ) - 1)) (fderiv ℝ E z)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hmul
    exact hmul.trans (((mul_le_of_le_one_left (norm_nonneg _) hpow).trans
      (hC₁ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hz)))).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The uniform limit of the actual approximating profiles has the regularity,
strong Sobolev convergence, and replacement identities of Proposition 6.3. -/
theorem full_cellIteration (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let Uapprox := iterationProfile r (r * Λ) (center m) U₀ U₁
    TendstoUniformly Uapprox U atTop ∧ Continuous U ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist x y ≤ 1 → ‖U x - U y‖ ≤ C * dist x y ^ (1 - α)) ∧
      (∀ q : ℝ, 1 ≤ q → q < (3 - s) / (1 + α) →
        TendstoLocallyW2p (ENNReal.ofReal q) Uapprox U) ∧
      (∀ i y, y ∈ ball (0 : Vec3) (4 * R) →
        U (iterationCellMap r (center m) i y) =
          affineCorrection l R K γ T ε μ r i y + (r * Λ) • U y) ∧
      EqOn U (V l m R K γ T ε μ)
        (⋃ i, iterationCellMap r (center m) i '' closedBall (0 : Vec3) (2 * R))ᶜ := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let B := closedBall (0 : Vec3) (2 * R)
  have hm₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hm₁) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm₁ (div_neg_of_neg_of_pos (by norm_num) hs)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hr _
  have ha : r * Λ < 1 := (iteration_scales hs hα' hm).2.2.2.1.trans_lt
    (iteration_scales hs hα' hm).2.2.2.2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγ₁ : γ < 1 / 2 := by dsimp [γ]; linarith
  have hα₁ : α < 1 := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hK₀ : 0 < K := by linarith
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hfirst, hsep⟩ := iteration_first_cells _ he hm hR hchoice₁
  have hsub : B ⊆ closedBall (0 : Vec3) (4 * R) := closedBall_subset_closedBall (by linarith)
  have hinside (i : Fin m) : iterationCellMap r (center m) i '' B ⊆ B :=
    (image_mono hsub).trans ((hfirst i).trans ((ball_subset_ball (by linarith :
      (1 : ℝ) ≤ 2 * R)).trans ball_subset_closedBall))
  have hsep' : Pairwise fun i j => Disjoint
      (iterationCellMap r (center m) i '' B) (iterationCellMap r (center m) j '' B) :=
    fun _ _ hij => (hsep hij).mono (image_mono hsub) (image_mono hsub)
  obtain ⟨h₁, _, hsupp⟩ := firstReplacement_at_iteration_scales l m hs hα hα' hm hR hK hT hε
    hS hφ hchoice₁ hchoice₂
  have h₀ := contDiff_initialProfile l m hR₀ K γ
  have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) (U₁ - U₀) := h₁.sub h₀
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hvc : HasCompactSupport (U₁ - U₀) := hBc.of_isClosed_subset isClosed_closure hsupp
  obtain ⟨D, hD⟩ := hvc.exists_bound_of_continuous hv.continuous
  have hlim := tendstoUniformly_iterationProfile hr.ne' (mul_nonneg hr.le hΛ.le) ha hinside hsep'
    hsupp hv.continuous ((norm_nonneg _).trans (hD 0)) hD
  have hcont := hlim.continuous
    (Eventually.of_forall fun j => (iterationProfile_contDiff h₀ h₁ j).continuous).frequently
  refine ⟨hlim, hcont, ?_, ?_,
    cellIterationLimit_copy l m hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂, ?_⟩
  · obtain ⟨C₀, hC₀, hbound₀⟩ := initialProfile_fderiv_bounded l m hR₁ hγ.le
      (hγ₁.trans (by norm_num))
    obtain ⟨C₁, hC₁, hbound₁⟩ := holder_iteration_corrections hr hr₁ hα hα₁
      (hv.of_le (by simp : (1 : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))) hBc hsupp hinside hsep'
    refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, ?_⟩
    intro x y hxy
    rcases eq_or_ne x y with rfl | hne
    · rw [sub_self, norm_zero]
      positivity
    have hlip := (convex_univ : Convex ℝ (Set.univ : Set Vec3)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h₀.differentiable (by simp) z) (fun z _ => hbound₀ z) (mem_univ y) (mem_univ x)
    rw [← dist_eq_norm] at hlip
    have hdist : dist x y ≤ dist x y ^ (1 - α) := by
      conv_lhs => rw [← Real.rpow_one (dist x y)]
      exact Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hne) hxy (by linarith)
    let v := iterationCorrection r (r * Λ) (center m) (U₁ - U₀)
    change ‖(U₀ x + ∑' k, v k x) - (U₀ y + ∑' k, v k y)‖ ≤ _
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (hlip.trans (mul_le_mul_of_nonneg_left hdist hC₀)) (hbound₁ x y))
  · intro q hq hq'
    have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
    apply tendstoLocallyW2p_iterationProfile hr hΛ.le (by simp) hinside hsep' hBc hsupp
      (h₀.of_le (by simp)) (h₁.of_le (by simp)) hp ENNReal.ofReal_ne_top
    intro j hj
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hq)]
    exact iteration_sobolev_scale_lt_one hs hα hm (zero_le_one.trans hq) hq' hj
  · intro x hx
    have hxc : x ∉ ⋃ i, iterationCellMap r (center m) i '' B := hx
    have hzero (k : ℕ) : iterationCorrection r (r * Λ) (center m) (U₁ - U₀) (k + 1) x = 0 :=
      iterationCorrection_succ_eq_zero hr.ne' hinside subset_rfl (subset_closure.trans hsupp) hxc k
    have heq : iterationLimit r (r * Λ) (center m) U₀ U₁ x = U₁ x := by
      rw [iterationLimit, tsum_eq_sum (s := Finset.range 1)]
      · rw [Finset.sum_range_one, iterationCorrection_zero]
        exact add_sub_cancel _ _
      · intro j hj
        cases j with
        | zero => exact (hj (Finset.mem_range.mpr Nat.zero_lt_one)).elim
        | succ k => exact hzero k
    rw [heq]
    have hc : scale K m ≤ 1 / 2 := by
      have hm₀ : 1 ≤ (m : ℝ) := hm₁.le
      have hsq : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₀
      have hmul : 2 ≤ K * Real.sqrt m := by nlinarith only [hK, hsq]
      rw [scale]
      exact (inv_le_comm₀ (by positivity) (by linarith only [hmul])).2 (by simpa using hmul)
    let S (i : Fin m) : Set Vec3 := {z | ‖replacementCoordinate r i z‖ < 4 * R}
    have hSsub (i : Fin m) : S i ⊆ iterationCellMap r (center m) i '' closedBall 0 (4 * R) := by
      intro z hz
      refine ⟨replacementCoordinate r i z,
        mem_closedBall_zero_iff.mpr (show ‖replacementCoordinate r i z‖ < 4 * R from hz).le, ?_⟩
      dsimp only [iterationCellMap, replacementCoordinate]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have hdisj : Pairwise fun i j => Disjoint (S i) (S j) :=
      fun i j hij => (hsep hij).mono (hSsub i) (hSsub j)
    have hscale : r ^ (1 - γ) * (Real.sqrt m)⁻¹ = r * Λ := by
      rw [← div_eq_mul_inv]
      exact (iteration_scales hs hα' hm).2.2.1.symm
    have hrad := four_mul_lt_iterationGaugeRadius hK₀ (by linarith only [hS]) hγ hR₀ hchoice₂
    have hcollar (i : Fin m) (y : Vec3) (hy : 2 * R ≤ ‖y‖) (hy' : ‖y‖ < 4 * R) :
        V l m R K γ T ε μ (center m i + r • y) =
          affineCorrection l R K γ T ε μ r i y + (r * Λ) • V l m R K γ T ε μ y := by
      have hρ := rho_self hs hα hα' hm hR₁ hK (by linarith only [hS]) i (hφ i)
        (by linarith only [hR, hy]) (hy'.trans hrad).le
      exact V_collar l hm hR₁ hK hγ hγ₁ hT hε hS hφ i hr hscale hy hρ.2.2 hρ.2.1
    apply (firstReplacement_smooth l m hR₁ hK₀ hγ.le hT hε.le hr hc hφ hdisj hcollar).2
    intro hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    apply hxc
    apply mem_iUnion.mpr
    refine ⟨i, replacementCoordinate r i x, mem_closedBall_zero_iff.mpr hi, ?_⟩
    dsimp only [iterationCellMap, replacementCoordinate]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel

end CellMap

end FatSingularSets
