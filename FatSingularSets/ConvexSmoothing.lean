module

public import FatSingularSets.ConvexMollifier
public import FatSingularSets.PartitionHessian
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Smooth quantitative patching away from the contact set

Mollify on the compactly supported pieces subordinate to the complement
of the contact set. On the other pieces use the original smooth function.
The two errors in the diagonal Hessian are bounded by a geometric series.
-/

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Manifold RealInnerProductSpace Topology

namespace FatSingularSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem partition_piece_error (v : V) {A B C : V →L[ℝ] ℝ}
    {D : V →L[ℝ] V →L[ℝ] ℝ} {a L M ε W : ℝ} (hL : 0 ≤ L) (_hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hA : ‖A‖ ≤ L) (hB : ‖B - C‖ ≤ ε) (hD : ‖D‖ ≤ M) (ha : ‖a‖ ≤ ε)
    (hW : (2 * L + M) * ε ≤ W) :
    |2 * A v * (B - C) v + a * D v v| ≤ W * ‖v‖ ^ 2 := by
  have ha₁ : |A v| ≤ L * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hb₁ : |(B - C) v| ≤ ε * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((B - C).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hd₁ : |D v v| ≤ M * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖D v‖ * ‖v‖ := (D v).le_opNorm v
      _ ≤ (M * ‖v‖) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ 2 * |A v| * |(B - C) v| + |a| * |D v v| := by
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
        abs_add_le (2 * A v * (B - C) v) (a * D v v)
    _ ≤ 2 * (L * ‖v‖) * (ε * ‖v‖) + ε * (M * ‖v‖ ^ 2) := by
      rw [← Real.norm_eq_abs a]
      gcongr
    _ = ((2 * L + M) * ε) * ‖v‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (sq_nonneg _)

omit [FiniteDimensional ℝ V] in
private theorem local_partition_sum {g : ℕ → V → ℝ}
    (ψ : SmoothPartitionOfUnity ℕ (modelWithCornersSelf ℝ V) V univ) (x : V) :
    (fun y => ∑ᶠ i, ψ i y • g i y) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ ψ.fintsupport x, ψ i y * g i y := by
  classical
  filter_upwards [ψ.eventually_finsupport_subset x] with y hy
  rw [← ψ.sum_finsupport_smul_eq_finsum y g]
  simp only [smul_eq_mul]
  apply Finset.sum_subset hy
  intro i _ hi
  have hh : ψ i y = 0 := by
    by_contra hn
    exact hi ((ψ.mem_finsupport (x₀ := y)).2 hn)
  rw [hh, zero_mul]

omit [FiniteDimensional ℝ V] in
private theorem partition_hessian_bounds (ψ : SmoothPartitionOfUnity ℕ (modelWithCornersSelf ℝ V) V univ)
    {g : ℕ → V → ℝ} (f : V → ℝ) {a L : ℝ} (ha : 0 ≤ a)
    (hgs : ∀ i, ∀ x ∈ tsupport (ψ i), ContDiffAt ℝ (↑(⊤ : ℕ∞)) (g i) x)
    (hb : ∀ i, ∀ x ∈ tsupport (ψ i), ∀ v,
      2 * a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (g i)) x v v ∧
        fderiv ℝ (fderiv ℝ (g i)) x v v ≤ L * ‖v‖ ^ 2)
    (he : ∀ i, ∀ x ∈ tsupport (ψ i), ∀ v,
      |2 * fderiv ℝ (ψ i) x v * (fderiv ℝ (g i) x - fderiv ℝ f x) v +
        (g i x - f x) * fderiv ℝ (fderiv ℝ (ψ i)) x v v| ≤ (a / 2 / 2 ^ i) * ‖v‖ ^ 2) :
    ∀ x v, let G := fun y => ∑ᶠ i, ψ i y • g i y
      a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
        fderiv ℝ (fderiv ℝ G) x v v ≤ (L + a) * ‖v‖ ^ 2 := by
  classical
  intro x v
  let S := ψ.fintsupport x
  have hψ (i : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ψ i : V → ℝ) :=
    contMDiff_iff_contDiff.mp (ψ i).contMDiff
  have hψ₂ (i : ℕ) (_ : i ∈ S) : ContDiffAt ℝ 2 (ψ i : V → ℝ) x :=
    (hψ i).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hg₂ (i : ℕ) (hi : i ∈ S) : ContDiffAt ℝ 2 (g i) x :=
    (hgs i x ((ψ.mem_fintsupport_iff x i).1 hi)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hunit : (fun y => ∑ i ∈ S, ψ i y) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [ψ.eventually_finsupport_subset x] with y hy
    exact ψ.sum_finsupport' y (mem_univ y) hy
  have hsum : ∑ i ∈ S, ψ i x = 1 := hunit.self_of_nhds
  have hu : ∑ i ∈ S, (a / 2 / 2 ^ i : ℝ) ≤ a := by
    calc
      _ ≤ ∑' i : ℕ, (a / 2 / 2 ^ i : ℝ) :=
        (summable_geometric_two' a).sum_le_tsum S (fun _ _ => by positivity)
      _ = a := tsum_geometric_two' a
  have hlocal := local_partition_sum (g := g) ψ x
  dsimp only
  rw [(hlocal.fderiv (𝕜 := ℝ)).fderiv_eq, hessian_partition_apply S hψ₂ hg₂ hunit f v]
  let main (i : ℕ) := ψ i x * fderiv ℝ (fderiv ℝ (g i)) x v v
  let error (i : ℕ) := 2 * fderiv ℝ (ψ i) x v * (fderiv ℝ (g i) x - fderiv ℝ f x) v +
    (g i x - f x) * fderiv ℝ (fderiv ℝ (ψ i)) x v v
  have hbmain : 2 * a * ‖v‖ ^ 2 ≤ ∑ i ∈ S, main i ∧
      ∑ i ∈ S, main i ≤ L * ‖v‖ ^ 2 := by
    have hh (i : ℕ) (hi : i ∈ S) := hb i x ((ψ.mem_fintsupport_iff x i).1 hi) v
    constructor
    · calc
        _ = ∑ i ∈ S, ψ i x * (2 * a * ‖v‖ ^ 2) := by rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi).1 (ψ.nonneg i x)
    · calc
        _ ≤ ∑ i ∈ S, ψ i x * (L * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi).2 (ψ.nonneg i x)
        _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hberr : |∑ i ∈ S, error i| ≤ a * ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ i ∈ S, |error i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, (a / 2 / 2 ^ i) * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i hi => he i x ((ψ.mem_fintsupport_iff x i).1 hi) v
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  have hs : (∑ i ∈ S, (ψ i x * fderiv ℝ (fderiv ℝ (g i)) x v v +
      2 * fderiv ℝ (ψ i) x v * (fderiv ℝ (g i) x - fderiv ℝ f x) v +
      (g i x - f x) * fderiv ℝ (fderiv ℝ (ψ i)) x v v)) =
      (∑ i ∈ S, main i) + ∑ i ∈ S, error i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact add_assoc _ _ _
  rw [hs]
  obtain ⟨hl, hh⟩ := abs_le.mp hberr
  constructor <;> linarith only [hbmain.1, hbmain.2, hl, hh]

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ V] in
private theorem exists_uniform_deriv_bounds_of_hasCompactSupport {p : V → ℝ}
    (hc : HasCompactSupport p) (hp : ContDiff ℝ 2 p) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ x, ‖fderiv ℝ p x‖ ≤ B₁) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ B₂) := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ p)) := h₁.fderiv_right (by norm_num)
  have hc₁ : HasCompactSupport (fderiv ℝ p) := hc.fderiv ℝ
  have hc₂ : HasCompactSupport (fderiv ℝ (fderiv ℝ p)) := hc₁.fderiv ℝ
  have hex₁ : ∃ C : ℝ, ∀ x, ‖fderiv ℝ p x‖ ≤ C :=
    HasCompactSupport.exists_bound_of_continuous (f := fderiv ℝ p) hc₁ h₁.continuous
  have hex₂ : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ C :=
    HasCompactSupport.exists_bound_of_continuous (f := fderiv ℝ (fderiv ℝ p)) hc₂ h₂.continuous
  obtain ⟨B₁, hb₁⟩ := hex₁
  obtain ⟨B₂, hb₂⟩ := hex₂
  exact ⟨max B₁ 0, max B₂ 0, le_max_right _ _, le_max_right _ _,
    fun x => (hb₁ x).trans (le_max_left _ _), fun x => (hb₂ x).trans (le_max_left _ _)⟩

variable [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1500000 in
/-- A strongly convex C¹ function with Lipschitz derivative and smoothness
near a closed set has a globally smooth replacement. The replacement agrees
on a neighborhood of each point in the closed set. -/
theorem exists_smooth_eq_near_closed_of_uniform_hessian
    (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hcv : ConvexOn ℝ univ (fun x => f x - a * ‖x‖ ^ 2))
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖)
    {K : Set V} (hK : IsClosed K)
    (hnear : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (↑(⊤ : ℕ∞)) f y) :
    ∃ G : V → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) G ∧
      (∀ x ∈ K, G =ᶠ[𝓝 x] f) ∧ ∀ x v,
        a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v ∧
          fderiv ℝ (fderiv ℝ G) x v v ≤ (L + a) * ‖v‖ ^ 2 := by
  classical
  let O : Set V := {x | ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (↑(⊤ : ℕ∞)) f y}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun x hx => eventually_eventually_nhds.mpr hx
  let U (i : ℕ) := ball (0 : V) (i + 1) ∩ if Even i then O else Kᶜ
  have hU (i : ℕ) : IsOpen (U i) := by
    refine isOpen_ball.inter ?_
    split_ifs
    · exact hO
    · exact hK.isOpen_compl
  have hcover : (univ : Set V) ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    by_cases hx : x ∈ K
    · refine mem_iUnion.mpr ⟨2 * n, ?_, ?_⟩
      · change dist x 0 < (↑(2 * n) : ℝ) + 1
        rw [dist_zero_right]
        push_cast
        linarith only [hn, Nat.cast_nonneg (α := ℝ) n]
      · have he : Even (2 * n) := ⟨n, by omega⟩
        rw [ite_eq_left he]
        exact hnear x hx
    · refine mem_iUnion.mpr ⟨2 * n + 1, ?_, ?_⟩
      · change dist x 0 < (↑(2 * n + 1) : ℝ) + 1
        rw [dist_zero_right]
        push_cast
        linarith only [hn, Nat.cast_nonneg (α := ℝ) n]
      · have he : ¬ Even (2 * n + 1) := by
          rintro ⟨k, hk⟩
          omega
        rw [ite_eq_right he]
        exact hx
  obtain ⟨ψ, hψU⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ V) isClosed_univ U hU hcover
  have hψ (i : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ψ i : V → ℝ) :=
    contMDiff_iff_contDiff.mp (ψ i).contMDiff
  have hcompact (i : ℕ) : HasCompactSupport (ψ i : V → ℝ) :=
    (isCompact_closedBall (0 : V) (i + 1)).of_isClosed_subset isClosed_closure
      (fun x hx => ball_subset_closedBall (hψU i hx).1)
  have hB (i : ℕ) : ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ x, ‖fderiv ℝ (ψ i) x‖ ≤ B₁) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ (ψ i)) x‖ ≤ B₂) :=
    exists_uniform_deriv_bounds_of_hasCompactSupport (hcompact i)
      ((hψ i).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  choose B₁ B₂ hB₁ hB₂ hb₁ hb₂ using hB
  let ε (i : ℕ) := (a / 2 / 2 ^ i) / (2 * B₁ i + B₂ i + 1)
  have hden (i : ℕ) : 0 < 2 * B₁ i + B₂ i + 1 := by linarith only [hB₁ i, hB₂ i]
  have hε (i : ℕ) : 0 < ε i := div_pos (by positivity) (hden i)
  have hεB (i : ℕ) : (2 * B₁ i + B₂ i) * ε i ≤ a / 2 / 2 ^ i := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (hden i)).mpr
    rw [mul_comm (2 * B₁ i + B₂ i)]
    have hb : 2 * B₁ i + B₂ i ≤ 2 * B₁ i + B₂ i + 1 := by linarith
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hcurv {g : V → ℝ} (hc : ConvexOn ℝ univ (fun x => g x - a * ‖x‖ ^ 2))
      (hG : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖)
      {x : V} (hs : ContDiffAt ℝ (↑(⊤ : ℕ∞)) g x) (v : V) :
      2 * a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) x v v ∧
        fderiv ℝ (fderiv ℝ g) x v v ≤ L * ‖v‖ ^ 2 :=
    ⟨hessian_lower_of_convex_sub_norm_sq hc x v
      (hs.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))),
      (le_abs_self _).trans (abs_hessian_le_of_lipschitz_fderiv hL hG x v)⟩
  have hpiece (i : ℕ) : ∃ g : V → ℝ,
      (Even i → g = f) ∧ ∀ x ∈ tsupport (ψ i),
        ContDiffAt ℝ (↑(⊤ : ℕ∞)) g x ∧
        (∀ v, 2 * a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) x v v ∧
          fderiv ℝ (fderiv ℝ g) x v v ≤ L * ‖v‖ ^ 2) ∧
        ‖g x - f x‖ ≤ ε i ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε i := by
    by_cases hi : Even i
    · refine ⟨f, fun _ => rfl, fun x hx => ?_⟩
      have hh : x ∈ O := by simpa only [ite_eq_left hi] using (hψU i hx).2
      have xs := hh.self_of_nhds
      exact ⟨xs, hcurv hcv hLip xs, by simpa only [sub_self, norm_zero] using (hε i).le,
        by simpa only [sub_self, norm_zero] using (hε i).le⟩
    · obtain ⟨g, hg, hgcv, hgL, hclose⟩ :=
        exists_contDiff_mollify_close μ hf hL hcv hLip (hcompact i) (hε i)
      exact ⟨g, fun hi' => (hi hi').elim, fun x hx =>
        ⟨hg.contDiffAt, hcurv hgcv hgL hg.contDiffAt, hclose x hx⟩⟩
  choose g hEven hg using hpiece
  let G := fun x => ∑ᶠ i, ψ i x • g i x
  have hs : ∀ i x, x ∈ tsupport (ψ i) → ContDiffAt ℝ (↑(⊤ : ℕ∞)) (g i) x :=
    fun i x hx => (hg i x hx).1
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun x => ψ.contDiffAt_finsum (fun i hx => hs i x hx), ?_, ?_⟩
  · intro x hx
    have he (i : ℕ) (hi : i ∈ ψ.fintsupport x) : Even i := by
      by_contra hn
      have hh : x ∈ Kᶜ := by
        simpa only [ite_eq_right hn] using (hψU i ((ψ.mem_fintsupport_iff x i).1 hi)).2
      exact hh hx
    filter_upwards [local_partition_sum (g := g) ψ x, ψ.eventually_finsupport_subset x] with y hy hs'
    change (∑ᶠ i, ψ i y • g i y) = f y
    rw [hy]
    calc
      _ = ∑ i ∈ ψ.fintsupport x, ψ i y * f y := Finset.sum_congr rfl fun i hi => by rw [hEven i (he i hi)]
      _ = f y := by rw [← Finset.sum_mul, ψ.sum_finsupport' y (mem_univ y) hs', one_mul]
  · have hb (i : ℕ) (x : V) (hx : x ∈ tsupport (ψ i)) := (hg i x hx).2.1
    have he (i : ℕ) (x : V) (hx : x ∈ tsupport (ψ i)) (v : V) :=
      partition_piece_error v (hB₁ i) (hB₂ i) (hε i).le (hb₁ i x) (hg i x hx).2.2.2
        (hb₂ i x) (hg i x hx).2.2.1 (hεB i)
    exact partition_hessian_bounds ψ f ha.le hs hb he

end FatSingularSets
