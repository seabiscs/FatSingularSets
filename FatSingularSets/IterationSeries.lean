module

public import FatSingularSets.CantorMeasure
public import FatSingularSets.SobolevClosure
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Correction series for the iteration

The word maps and rescaled correction sums in §6.2. The replacement
identity follows by evaluating the correction series in each first cell.
-/

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Topology

namespace FatSingularSets

section WordMaps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {m : ℕ} (r : ℝ) (center : Fin m → X)

/-- The first-generation similarity `S_i`. -/
def iterationCellMap (i : Fin m) (x : X) : X := center i + r • x

/-- The center `x_w` of a word in (words), with the same prefix sum as the Cantor coding. -/
def iterationWordCenter {k : ℕ} (w : Fin k → Fin m) : X :=
  ∑ j : Fin k, r ^ (j : ℕ) • center (w j)

/-- The word similarity `S_w`. -/
def iterationWordMap {k : ℕ} (w : Fin k → Fin m) (x : X) : X :=
  iterationWordCenter r center w + r ^ k • x

/-- The affine inverse of a word similarity. -/
noncomputable def iterationWordInv {k : ℕ} (w : Fin k → Fin m) (x : X) : X :=
  (r ^ k)⁻¹ • (x - iterationWordCenter r center w)

@[simp] theorem iterationWordMap_zero (w : Fin 0 → Fin m) (x : X) :
    iterationWordMap r center w x = x := by
  simp [iterationWordMap, iterationWordCenter]

@[simp] theorem iterationWordInv_zero (w : Fin 0 → Fin m) (x : X) :
    iterationWordInv r center w x = x := by
  simp [iterationWordInv, iterationWordCenter]

/-- Prepending a letter gives the composition with its first-generation map. -/
theorem iterationWordMap_cons {k : ℕ} (i : Fin m) (w : Fin k → Fin m) (x : X) :
    iterationWordMap r center (Fin.cons i w) x =
      iterationCellMap r center i (iterationWordMap r center w x) := by
  simp only [iterationWordMap, iterationWordCenter, iterationCellMap, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_smul,
    pow_succ' r, mul_smul, smul_add, Finset.smul_sum, add_assoc]

variable {r center}

theorem iterationWordInv_wordMap (hr : r ≠ 0) {k : ℕ} (w : Fin k → Fin m) (x : X) :
    iterationWordInv r center w (iterationWordMap r center w x) = x := by
  simp [iterationWordInv, iterationWordMap, smul_smul, pow_ne_zero k hr]

theorem iterationWordMap_wordInv (hr : r ≠ 0) {k : ℕ} (w : Fin k → Fin m) (x : X) :
    iterationWordMap r center w (iterationWordInv r center w x) = x := by
  simp [iterationWordInv, iterationWordMap, smul_smul, pow_ne_zero k hr]

theorem iterationWordMap_injective (hr : r ≠ 0) {k : ℕ} (w : Fin k → Fin m) :
    Injective (iterationWordMap r center w) :=
  LeftInverse.injective (iterationWordInv_wordMap (center := center) hr w)

theorem iterationCellMap_injective (hr : r ≠ 0) (i : Fin m) :
    Injective (iterationCellMap r center i) := by
  intro x y h
  have hxy : r • x = r • y := add_left_cancel h
  have hi := congrArg (fun z : X => r⁻¹ • z) hxy
  simpa [smul_smul, hr] using hi

theorem iterationWordInv_cons_cellMap (hr : r ≠ 0) {k : ℕ}
    (i : Fin m) (w : Fin k → Fin m) (x : X) :
    iterationWordInv r center (Fin.cons i w) (iterationCellMap r center i x) =
      iterationWordInv r center w x := by
  apply iterationWordMap_injective hr (Fin.cons i w)
  rw [iterationWordMap_wordInv hr, iterationWordMap_cons, iterationWordMap_wordInv hr]

/-- Every closed word cell is the ball with the center and radius in (words). -/
theorem iterationWordMap_image_closedBall (hr : 0 < r) {k : ℕ} (w : Fin k → Fin m)
    (R : ℝ) :
    iterationWordMap r center w '' closedBall 0 R =
      closedBall (iterationWordCenter r center w) (r ^ k * R) := by
  have hrk : 0 < r ^ k := pow_pos hr _
  have hd (x : X) : dist (iterationWordMap r center w x) (iterationWordCenter r center w) =
      r ^ k * ‖x‖ := by
    rw [iterationWordMap, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hrk.le]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall, hd, mul_le_mul_iff_right₀ hrk]
    exact mem_closedBall_zero_iff.mp hy
  · intro hx
    refine ⟨iterationWordInv r center w x, ?_, iterationWordMap_wordInv hr.ne' w x⟩
    rw [← iterationWordMap_wordInv (center := center) hr.ne' w x, mem_closedBall, hd,
      mul_le_mul_iff_right₀ hrk] at hx
    exact mem_closedBall_zero_iff.mpr hx

variable {B : Set X}
variable (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
include hinside

/-- The image of a containing set under a word still lies in that set. -/
theorem iterationWordMap_image_subset (k : ℕ) (w : Fin k → Fin m) :
    iterationWordMap r center w '' B ⊆ B := by
  induction k with
  | zero =>
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  | succ k ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [← Fin.cons_self_tail w, iterationWordMap_cons]
    exact hinside (w 0) ⟨_, ih (Fin.tail w) ⟨x, hx, rfl⟩, rfl⟩

/-- A nonempty word lies in the cell determined by its first letter. -/
theorem iterationWordMap_image_subset_head {k : ℕ} (i : Fin m) (w : Fin k → Fin m) :
    iterationWordMap r center (Fin.cons i w) '' B ⊆ iterationCellMap r center i '' B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [iterationWordMap_cons]
  exact ⟨_, iterationWordMap_image_subset hinside k w ⟨x, hx, rfl⟩, rfl⟩

/-- Pairwise disjointness of all word images of a fixed length, from the first
part of Lemma 6.1. -/
theorem iterationWordMap_disjoint (hr : r ≠ 0)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B)) (k : ℕ) :
    Pairwise fun (w z : Fin k → Fin m) => Disjoint (iterationWordMap r center w '' B)
      (iterationWordMap r center z '' B) := by
  induction k with
  | zero =>
    intro w z hne
    exact (hne (Subsingleton.elim w z)).elim
  | succ k ih =>
    intro w z hne
    rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail z]
    by_cases h : w 0 = z 0
    · have htail : Fin.tail w ≠ Fin.tail z := by
        intro h'
        apply hne
        rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail z]
        exact congrArg₂ Fin.cons h h'
      apply Set.disjoint_left.mpr
      rintro x ⟨y, hy, rfl⟩ ⟨u, hu, heq⟩
      rw [iterationWordMap_cons, iterationWordMap_cons, ← h] at heq
      have heq' := iterationCellMap_injective hr (w 0) heq
      exact Set.disjoint_left.mp (ih htail) ⟨y, hy, rfl⟩ ⟨u, hu, heq'⟩
    · exact (hsep h).mono (iterationWordMap_image_subset_head hinside _ _)
        (iterationWordMap_image_subset_head hinside _ _)

omit hinside in
/-- The first separation condition in (choicem) puts the closed first
cells inside the unit ball and makes them pairwise disjoint. -/
theorem iteration_first_cells (e : X) (he : ‖e‖ = 1) {s R : ℝ} (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    let c := iterationCenter e m
    let r₀ := lengthScale s m
    (∀ i, iterationCellMap r₀ c i '' closedBall 0 (4 * R) ⊆ ball 0 1) ∧
      Pairwise fun i j => Disjoint (iterationCellMap r₀ c i '' closedBall 0 (4 * R))
        (iterationCellMap r₀ c j '' closedBall 0 (4 * R)) := by
  dsimp only
  let c := iterationCenter e m
  let r₀ := lengthScale s m
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hr : 0 ≤ r₀ := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hrad {y : X} (hy : y ∈ closedBall 0 (4 * R)) : ‖r₀ • y‖ ≤ 4 * R * r₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_comm (4 * R)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hr
  have hsmall : 4 * R * r₀ < 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 40 * R * r₀ by positivity)
    change 40 * R * (m : ℝ) * r₀ ≤ 1 at hchoice
    nlinarith only [h, hchoice]
  refine ⟨?_, ?_⟩
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    apply mem_ball_zero_iff.mpr
    have hb := (norm_add_le (c i) (r₀ • y)).trans
      (add_le_add (norm_iterationCenter_le e he i) (hrad hy))
    change ‖c i + r₀ • y‖ < 1
    linarith only [hb, hsmall]
  · intro i j hne
    apply Set.disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have h₁ : dist (c i) (iterationCellMap r₀ c i y) ≤ 4 * R * r₀ := by
      rw [dist_comm, dist_eq_norm, iterationCellMap, add_sub_cancel_left]
      exact hrad hy
    have h₂ : dist (iterationCellMap r₀ c i y) (c j) ≤ 4 * R * r₀ := by
      rw [← heq, dist_eq_norm, iterationCellMap, add_sub_cancel_left]
      exact hrad hz
    have hdist := (dist_triangle (c i) (iterationCellMap r₀ c i y) (c j)).trans
      (add_le_add h₁ h₂)
    have hsep := dist_iterationCenter_ge e he hne
    have hbound := (le_trans hsep hdist)
    have hmpos : 0 < 2 * (m : ℝ) := by positivity
    have hbad := (div_le_iff₀ hmpos).mp hbound
    change 40 * R * (m : ℝ) * r₀ ≤ 1 at hchoice
    nlinarith only [hbad, hchoice]

end WordMaps

section Corrections

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {m : ℕ} (r a : ℝ) (center : Fin m → X)

/-- The term of (defvk) at a given word, including its amplitude. -/
noncomputable def iterationCorrectionTerm (v₀ : X → Y) {k : ℕ}
    (w : Fin k → Fin m) (x : X) : Y :=
  a ^ k • v₀ (iterationWordInv r center w x)

/-- The sum of the corrections over the words of length `k` in (defvk). -/
noncomputable def iterationCorrection (v₀ : X → Y) (k : ℕ) (x : X) : Y :=
  ∑ w : Fin k → Fin m, iterationCorrectionTerm r a center v₀ w x

@[simp] theorem iterationCorrection_zero (v₀ : X → Y) (x : X) :
    iterationCorrection r a center v₀ 0 x = v₀ x := by
  simp [iterationCorrection, iterationCorrectionTerm]

variable {r a center} {v₀ : X → Y} {B S : Set X}

theorem support_iterationCorrectionTerm_subset (hr : r ≠ 0) {k : ℕ}
    (w : Fin k → Fin m) (hv : support v₀ ⊆ S) :
    support (iterationCorrectionTerm r a center v₀ w) ⊆ iterationWordMap r center w '' S := by
  intro x hx
  refine ⟨iterationWordInv r center w x, hv ?_, iterationWordMap_wordInv hr w x⟩
  intro hn
  exact hx (by simp [iterationCorrectionTerm, hn])

/-- The summands at a fixed generation have disjoint supports. -/
theorem iterationCorrectionTerm_pairwise_disjoint (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B)) (hSB : S ⊆ B) (hv : support v₀ ⊆ S) (k : ℕ) :
    Pairwise fun (w z : Fin k → Fin m) =>
      Disjoint (support (iterationCorrectionTerm r a center v₀ w))
        (support (iterationCorrectionTerm r a center v₀ z)) := by
  intro w z hne
  exact (iterationWordMap_disjoint hinside hr hsep k hne).mono
    ((support_iterationCorrectionTerm_subset hr w hv).trans (image_mono hSB))
    ((support_iterationCorrectionTerm_subset hr z hv).trans (image_mono hSB))

/-- All positive-level corrections vanish off the union of the first smaller cells. -/
theorem iterationCorrection_succ_eq_zero (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ S)
    (hSB : S ⊆ B) (hv : support v₀ ⊆ S)
    {x : X} (hx : x ∉ ⋃ i, iterationCellMap r center i '' S) (k : ℕ) :
    iterationCorrection r a center v₀ (k + 1) x = 0 := by
  unfold iterationCorrection
  apply Finset.sum_eq_zero
  intro w _
  by_contra hn
  apply hx
  refine mem_iUnion.mpr ⟨w 0, ?_⟩
  obtain ⟨y, hy, heq⟩ := support_iterationCorrectionTerm_subset hr w hv hn
  rw [← Fin.cons_self_tail w, iterationWordMap_cons] at heq
  use iterationWordMap r center (Fin.tail w) y
  refine ⟨?_, heq⟩
  cases k with
  | zero => simpa using hy
  | succ k =>
    have hb (i : Fin m) := (hinside i).trans hSB
    rw [← Fin.cons_self_tail (Fin.tail w), iterationWordMap_cons]
    exact hinside _ ⟨_, iterationWordMap_image_subset hb k _ ⟨y, hSB hy, rfl⟩, rfl⟩

/-- Evaluation on a first-generation cell gives exactly one rescaled copy of
 the previous correction, as in (vscale). -/
theorem iterationCorrection_succ_cellMap (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
      (hSB : support v₀ ⊆ B) (i : Fin m) {y : X} (hy : y ∈ B) (k : ℕ) :
    iterationCorrection r a center v₀ (k + 1) (iterationCellMap r center i y) =
      a • iterationCorrection r a center v₀ k y := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)
  let x := iterationCellMap r center i y
  have hsplit : (∑ w : Fin (k + 1) → Fin m, iterationCorrectionTerm r a center v₀ w x) =
      ∑ j : Fin m, ∑ w : Fin k → Fin m, iterationCorrectionTerm r a center v₀ (Fin.cons j w) x := by
    calc
      _ = ∑ jw : Fin m × (Fin k → Fin m), iterationCorrectionTerm r a center v₀ (e jw) x :=
        (Fintype.sum_equiv e (fun jw => iterationCorrectionTerm r a center v₀ (e jw) x)
          (fun w => iterationCorrectionTerm r a center v₀ w x) (fun _ => rfl)).symm
      _ = _ := Fintype.sum_prod_type (fun jw : Fin m × (Fin k → Fin m) =>
        iterationCorrectionTerm r a center v₀ (Fin.cons jw.1 jw.2) x)
  change (∑ w : Fin (k + 1) → Fin m, iterationCorrectionTerm r a center v₀ w x) = _
  rw [hsplit, Finset.sum_eq_single i]
  · simp only [iterationCorrection, iterationCorrectionTerm, x, iterationWordInv_cons_cellMap hr,
      pow_succ' a, mul_smul, Finset.smul_sum]
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro w _
    by_contra hn
    have hj : x ∈ iterationCellMap r center j '' B :=
      iterationWordMap_image_subset_head hinside j w
        (support_iterationCorrectionTerm_subset hr (Fin.cons j w) hSB hn)
    exact Set.disjoint_left.mp (hsep hji) hj ⟨y, hy, rfl⟩
  · simp

/-- The approximating map in (defUk), with the base correction `U₁ - U₀`. -/
noncomputable def iterationProfile (r a : ℝ) (center : Fin m → X)
    (U₀ U₁ : X → Y) (k : ℕ) (x : X) : Y :=
  U₀ x + ∑ j ∈ Finset.range k, iterationCorrection r a center (U₁ - U₀) j x

theorem iterationProfile_succ (U₀ U₁ : X → Y) (k : ℕ) (x : X) :
    iterationProfile r a center U₀ U₁ (k + 1) x =
      U₁ x + ∑ j ∈ Finset.range k, iterationCorrection r a center (U₁ - U₀) (j + 1) x := by
  rw [iterationProfile, Finset.sum_range_succ', iterationCorrection_zero]
  simp only [Pi.sub_apply]
  abel

/-- The base-cell replacement identity propagates to every approximating map. -/
theorem iterationProfile_succ_cellMap (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    {U₀ U₁ : X → Y} {A : Fin m → X → Y} (hSB : support (U₁ - U₀) ⊆ B)
    (hcell : ∀ i y, y ∈ B → U₁ (iterationCellMap r center i y) = A i y + a • U₀ y)
    (i : Fin m) {y : X} (hy : y ∈ B) (k : ℕ) :
    iterationProfile r a center U₀ U₁ (k + 1) (iterationCellMap r center i y) =
      A i y + a • iterationProfile r a center U₀ U₁ k y := by
  rw [iterationProfile_succ, hcell i y hy]
  simp_rw [iterationCorrection_succ_cellMap hr hinside hsep hSB i hy]
  simp [iterationProfile, smul_add, Finset.smul_sum, add_assoc]

/-- Every positive-level approximating map retains the base replacement
profile outside the first smaller cells. -/
theorem iterationProfile_succ_off_cells (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ S)
    (hSB : S ⊆ B) {U₀ U₁ : X → Y} (hv : support (U₁ - U₀) ⊆ S)
    {x : X} (hx : x ∉ ⋃ i, iterationCellMap r center i '' S) (k : ℕ) :
    iterationProfile r a center U₀ U₁ (k + 1) x = U₁ x := by
  rw [iterationProfile_succ]
  simp [iterationCorrection_succ_eq_zero hr hinside hSB hv hx]

/-- Each rescaled copy of a smooth basic correction is smooth. -/
theorem iterationCorrectionTerm_contDiff {n : ℕ∞ω} (hv : ContDiff ℝ n v₀)
    {k : ℕ} (w : Fin k → Fin m) :
    ContDiff ℝ n (iterationCorrectionTerm r a center v₀ w) := by
  have hi : ContDiff ℝ n (iterationWordInv r center w) :=
    (contDiff_id.sub contDiff_const).const_smul _
  exact (hv.comp hi).const_smul _

/-- Every differential of an individual copy has the factor
`a ^ k * ((r ^ k)⁻¹) ^ j` appearing in the proof of (sob). -/
theorem iteratedFDeriv_iterationCorrectionTerm {j : ℕ} (hv : ContDiff ℝ j v₀)
    {k : ℕ} (w : Fin k → Fin m) (x : X) :
    iteratedFDeriv ℝ j (iterationCorrectionTerm r a center v₀ w) x =
      (a ^ k * ((r ^ k)⁻¹) ^ j) •
        iteratedFDeriv ℝ j v₀ (iterationWordInv r center w x) := by
  let t := iterationWordCenter r center w
  let b := (r ^ k)⁻¹
  let f (z : X) := v₀ (b • z)
  have hf : ContDiff ℝ j f := hv.comp (contDiff_id.const_smul _)
  have h := iteratedFDeriv_const_smul_apply'
    (a := a ^ k) (x := x) (f := fun z => f (z - t))
    (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt
  change iteratedFDeriv ℝ j (fun z => a ^ k • f (z - t)) x =
    (a ^ k * b ^ j) • iteratedFDeriv ℝ j v₀ (b • (x - t))
  rw [h, iteratedFDeriv_comp_sub j t x,
    show iteratedFDeriv ℝ j f (x - t) =
      b ^ j • iteratedFDeriv ℝ j v₀ (b • (x - t)) from
      congrFun (iteratedFDeriv_comp_const_smul b hv) _, smul_smul]

/-- The differential of a correction is the sum of the differentials of its copies. -/
theorem iteratedFDeriv_iterationCorrection {j : ℕ} (hv : ContDiff ℝ j v₀)
    (k : ℕ) (x : X) :
    iteratedFDeriv ℝ j (iterationCorrection r a center v₀ k) x =
      ∑ w : Fin k → Fin m, iteratedFDeriv ℝ j (iterationCorrectionTerm r a center v₀ w) x :=
  iteratedFDeriv_fun_sum_apply (fun w _ => (iterationCorrectionTerm_contDiff hv w).contDiffAt)

/-- The corrections are smooth finite sums. -/
theorem iterationCorrection_contDiff {n : ℕ∞ω} (hv : ContDiff ℝ n v₀) (k : ℕ) :
    ContDiff ℝ n (iterationCorrection r a center v₀ k) :=
  ContDiff.sum (fun w _ => iterationCorrectionTerm_contDiff hv w)

/-- Smoothness of the approximating sequence follows from its two initial profiles. -/
theorem iterationProfile_contDiff {n : ℕ∞ω} {U₀ U₁ : X → Y}
    (h₀ : ContDiff ℝ n U₀) (h₁ : ContDiff ℝ n U₁) (k : ℕ) :
    ContDiff ℝ n (iterationProfile r a center U₀ U₁ k) :=
  h₀.add (ContDiff.sum (fun j _ => iterationCorrection_contDiff (h₁.sub h₀) j))

/-- The derivative of each copy vanishes outside its own closed cell. -/
theorem support_iteratedFDeriv_iterationCorrectionTerm_subset (hr : r ≠ 0)
    {j : ℕ} (hv : ContDiff ℝ j v₀) (hS : tsupport v₀ ⊆ S) {k : ℕ}
    (w : Fin k → Fin m) :
    support (iteratedFDeriv ℝ j (iterationCorrectionTerm r a center v₀ w)) ⊆
      iterationWordMap r center w '' S := by
  intro x hx
  refine ⟨iterationWordInv r center w x,
    hS (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := v₀) j ?_),
    iterationWordMap_wordInv hr w x⟩
  intro hn
  exact hx (by simp [iteratedFDeriv_iterationCorrectionTerm hv, hn])

/-- Every uniform differential bound for the basic correction rescales with
the exact single-word factor, with no factor for the number of copies. -/
theorem norm_iteratedFDeriv_iterationCorrection_le (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    (hB : tsupport v₀ ⊆ B) {j : ℕ} (hv : ContDiff ℝ j v₀) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖iteratedFDeriv ℝ j v₀ x‖ ≤ C) (k : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ j (iterationCorrection r a center v₀ k) x‖ ≤
      ‖a ^ k * ((r ^ k)⁻¹) ^ j‖ * C := by
  classical
  let f (w : Fin k → Fin m) :=
    iteratedFDeriv ℝ j (iterationCorrectionTerm r a center v₀ w) x
  rw [iteratedFDeriv_iterationCorrection hv]
  change ‖∑ w, f w‖ ≤ _
  by_cases hn : ∃ w, f w ≠ 0
  · obtain ⟨w, hw⟩ := hn
    rw [Finset.sum_eq_single w]
    · change ‖iteratedFDeriv ℝ j (iterationCorrectionTerm r a center v₀ w) x‖ ≤ _
      rw [iteratedFDeriv_iterationCorrectionTerm hv, norm_smul]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    · intro z _ hzw
      by_contra hz
      exact Set.disjoint_left.mp (iterationWordMap_disjoint hinside hr hsep k hzw)
        (support_iteratedFDeriv_iterationCorrectionTerm_subset hr hv hB z hz)
        (support_iteratedFDeriv_iterationCorrectionTerm_subset hr hv hB w hw)
    · simp
  · push Not at hn
    simpa [hn] using mul_nonneg (norm_nonneg (a ^ k * ((r ^ k)⁻¹) ^ j)) hC

/-- On each word cell the rescaled derivative actually attains the
corresponding value of the derivative of the basic correction. -/
theorem iteratedFDeriv_iterationCorrection_wordMap (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    (hB : tsupport v₀ ⊆ B) {j : ℕ} (hv : ContDiff ℝ j v₀)
    {k : ℕ} (w : Fin k → Fin m) {y : X} (hy : y ∈ B) :
    iteratedFDeriv ℝ j (iterationCorrection r a center v₀ k) (iterationWordMap r center w y) =
      (a ^ k * ((r ^ k)⁻¹) ^ j) • iteratedFDeriv ℝ j v₀ y := by
  classical
  let x := iterationWordMap r center w y
  rw [iteratedFDeriv_iterationCorrection hv, Finset.sum_eq_single w]
  · rw [iteratedFDeriv_iterationCorrectionTerm hv, iterationWordInv_wordMap hr w]
  · intro z _ hzw
    by_contra hz
    exact Set.disjoint_left.mp (iterationWordMap_disjoint hinside hr hsep k hzw)
      (support_iteratedFDeriv_iterationCorrectionTerm_subset hr hv hB z hz) ⟨y, hy, rfl⟩
  · simp

/-- Corrections have compact support when the base support lies in a compact
cell. In particular this applies to the closed `2R` ball in Lemma 6.2. -/
theorem iterationCorrection_hasCompactSupport (hr : r ≠ 0) (hS : IsCompact S)
    (hv : support v₀ ⊆ S) (k : ℕ) :
    HasCompactSupport (iterationCorrection r a center v₀ k) := by
  let C := ⋃ w : Fin k → Fin m, iterationWordMap r center w '' S
  have hC : IsCompact C := isCompact_iUnion (fun w =>
    hS.image (continuous_const.add (continuous_id.const_smul _)))
  apply hC.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hC.isClosed
  intro x hx
  by_contra hn
  apply hx
  exact Finset.sum_eq_zero (fun w _ => by
    by_contra hw
    exact hn (mem_iUnion.mpr ⟨w, support_iterationCorrectionTerm_subset hr w hv hw⟩))

/-- The pointwise series defining the limiting map of Proposition 6.3. -/
noncomputable def iterationLimit (r a : ℝ) (center : Fin m → X) (U₀ U₁ : X → Y) (x : X) : Y :=
  U₀ x + ∑' j, iterationCorrection r a center (U₁ - U₀) j x

/-- Geometric decay of the amplitude gives uniform convergence of the
approximating sequence to its pointwise series. -/
theorem tendstoUniformly_iterationProfile [CompleteSpace Y] (hr : r ≠ 0)
    (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    {U₀ U₁ : X → Y} (hB : tsupport (U₁ - U₀) ⊆ B) (hv : Continuous (U₁ - U₀))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖(U₁ - U₀) x‖ ≤ C) :
    TendstoUniformly (iterationProfile r a center U₀ U₁) (iterationLimit r a center U₀ U₁)
      atTop := by
  have hnorm (k : ℕ) (x : X) : ‖iterationCorrection r a center (U₁ - U₀) k x‖ ≤ a ^ k * C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ha₀] using
      norm_iteratedFDeriv_iterationCorrection_le (a := a) hr hinside hsep hB (contDiff_zero.mpr hv)
        hC (fun x => by simpa using h x) k x
  have ht := tendstoUniformly_tsum_nat ((summable_geometric_of_lt_one ha₀ ha₁).mul_right C) hnorm
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with n hn x
  simpa only [iterationProfile, iterationLimit, dist_add_left] using hn x

/-- Passing the cell replacement identity to the limit gives (copy). -/
theorem iterationLimit_cellMap (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    {U₀ U₁ : X → Y} {A : Fin m → X → Y} (hSB : support (U₁ - U₀) ⊆ B)
    (hcell : ∀ i y, y ∈ B → U₁ (iterationCellMap r center i y) = A i y + a • U₀ y)
    (hlim : TendstoUniformly (iterationProfile r a center U₀ U₁)
      (iterationLimit r a center U₀ U₁) atTop) (i : Fin m) {y : X} (hy : y ∈ B) :
    iterationLimit r a center U₀ U₁ (iterationCellMap r center i y) =
      A i y + a • iterationLimit r a center U₀ U₁ y := by
  have h₁ := (hlim.tendsto_at (iterationCellMap r center i y)).comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun k => A i y + a • iterationProfile r a center U₀ U₁ k y) atTop
      (𝓝 (A i y + a • iterationLimit r a center U₀ U₁ y)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.smul (hlim.tendsto_at y))
  exact tendsto_nhds_unique h₁
    (h₂.congr (iterationProfile_succ_cellMap hr hinside hsep hSB hcell i hy · |>.symm))

private theorem enorm_rpow_sum_of_pairwise {ι D : Type*} [Fintype ι]
    [NormedAddCommGroup D] {q : ℝ} (hq : 0 < q) (f : ι → D)
    (h : Pairwise fun i j => f i ≠ 0 → f j = 0) :
    ‖∑ i, f i‖ₑ ^ q = ∑ i, ‖f i‖ₑ ^ q := by
  classical
  by_cases hf : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := hf
    rw [Finset.sum_eq_single i (fun j _ hj => h hj.symm hi) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [h hj.symm hi, ENNReal.zero_rpow_of_pos hq])
        (by simp)]
  · push Not at hf
    simp [hf, ENNReal.zero_rpow_of_pos hq]

section Haar

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ]

private theorem map_iterationWordInv (hr : 0 < r) {k : ℕ} (w : Fin k → Fin m) :
    Measure.map (iterationWordInv r center w) μ =
      ENNReal.ofReal ((r ^ k) ^ Module.finrank ℝ X) • μ := by
  let t := iterationWordCenter r center w
  let b := (r ^ k)⁻¹
  have hrk : 0 < r ^ k := pow_pos hr _
  have heq : iterationWordInv r center w = (b • ·) ∘ (· + -t) := by
    funext x
    change b • (x - t) = b • (x + -t)
    rw [sub_eq_add_neg]
  rw [heq, ← Measure.map_map (measurable_const_smul b) (measurable_add_const (-t)),
    map_add_right_eq_self, Measure.map_addHaar_smul μ (inv_ne_zero hrk.ne')]
  rw [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hrk.le _)]

private theorem lintegral_iteratedFDeriv_iterationCorrectionTerm (hr : 0 < r)
    {j k : ℕ} (hv : ContDiff ℝ (j + 1 : ℕ) v₀) {q : ℝ} (hq : 0 ≤ q)
    (w : Fin k → Fin m) :
    (∫⁻ x, ‖iteratedFDeriv ℝ j (iterationCorrectionTerm r a center v₀ w) x‖ₑ ^ q ∂μ) =
      ‖a ^ k * ((r ^ k)⁻¹) ^ j‖ₑ ^ q *
        (ENNReal.ofReal ((r ^ k) ^ Module.finrank ℝ X) *
          ∫⁻ x, ‖iteratedFDeriv ℝ j v₀ x‖ₑ ^ q ∂μ) := by
  let f (x : X) := ‖iteratedFDeriv ℝ j v₀ x‖ₑ ^ q
  have hm : Measurable f := (ENNReal.continuous_rpow_const.comp
    (hv.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_succ j)).enorm).measurable
  have hi : Measurable (iterationWordInv r center w) :=
    ((continuous_id.sub continuous_const).const_smul _).measurable
  have hdiff : ContDiff ℝ j v₀ := hv.of_le (by exact_mod_cast Nat.le_succ j)
  let c := ‖a ^ k * ((r ^ k)⁻¹) ^ j‖ₑ ^ q
  calc
    _ = ∫⁻ x, c * f (iterationWordInv r center w x) ∂μ := by
      apply lintegral_congr
      intro x
      rw [iteratedFDeriv_iterationCorrectionTerm hdiff, enorm_smul,
        ENNReal.mul_rpow_of_nonneg _ _ hq]
    _ = c * (∫⁻ x, f (iterationWordInv r center w x) ∂μ) :=
      lintegral_const_mul (μ := μ) c (f := fun x => f (iterationWordInv r center w x)) (hm.comp hi)
    _ = c * (∫⁻ x, f x ∂Measure.map (iterationWordInv r center w) μ) :=
      congrArg (c * ·) (lintegral_map hm hi).symm
    _ = _ := by
      rw [map_iterationWordInv μ hr w, lintegral_smul_measure, smul_eq_mul]

/-- The exact integral of the `q`th power of a derivative of a generation.
For `a = r * Λ` and spatial dimension three, the factor is the one in (sob). -/
theorem lintegral_iteratedFDeriv_iterationCorrection (hr : 0 < r)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    (hB : tsupport v₀ ⊆ B) {j : ℕ} (hv : ContDiff ℝ (j + 1 : ℕ) v₀)
    {q : ℝ} (hq : 0 < q) (k : ℕ) :
    (∫⁻ x, ‖iteratedFDeriv ℝ j (iterationCorrection r a center v₀ k) x‖ₑ ^ q ∂μ) =
      (m : ℝ≥0∞) ^ k * (‖a ^ k * ((r ^ k)⁻¹) ^ j‖ₑ ^ q *
        (ENNReal.ofReal ((r ^ k) ^ Module.finrank ℝ X) *
          ∫⁻ x, ‖iteratedFDeriv ℝ j v₀ x‖ₑ ^ q ∂μ)) := by
  let f (w : Fin k → Fin m) := iteratedFDeriv ℝ j (iterationCorrectionTerm r a center v₀ w)
  have hj : (j : ℕ∞ω) ≤ ((j + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ j
  have hdiff : ContDiff ℝ j v₀ := hv.of_le hj
  have hpair (x : X) : Pairwise fun w z => f w x ≠ 0 → f z x = 0 := by
    intro w z hne hw
    by_contra hz
    apply Set.disjoint_left.mp (iterationWordMap_disjoint hinside hr.ne' hsep k hne)
      (support_iteratedFDeriv_iterationCorrectionTerm_subset hr.ne' hdiff hB w hw)
      (support_iteratedFDeriv_iterationCorrectionTerm_subset hr.ne' hdiff hB z hz)
  have hm (w : Fin k → Fin m) : Measurable (fun x => ‖f w x‖ₑ ^ q) :=
    (ENNReal.continuous_rpow_const.comp
      ((iterationCorrectionTerm_contDiff hv w).continuous_iteratedFDeriv hj).enorm).measurable
  calc
    _ = ∫⁻ x, ∑ w : Fin k → Fin m, ‖f w x‖ₑ ^ q ∂μ := by
      apply lintegral_congr
      intro x
      rw [iteratedFDeriv_iterationCorrection hdiff]
      exact enorm_rpow_sum_of_pairwise hq (fun w => f w x) (hpair x)
    _ = ∑ w : Fin k → Fin m, ∫⁻ x, ‖f w x‖ₑ ^ q ∂μ :=
      lintegral_finsetSum _ (fun w _ => hm w)
    _ = _ := by
      simp only [f, lintegral_iteratedFDeriv_iterationCorrectionTerm μ hr hv hq.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

/-- Equation (sob), for the paper's amplitude and spatial dimension. -/
theorem lintegral_iteratedFDeriv_iterationCorrection_three (hr : 0 < r)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hd : Module.finrank ℝ X = 3)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    (hB : tsupport v₀ ⊆ B) {j : ℕ} (hv : ContDiff ℝ (j + 1 : ℕ) v₀)
    {q : ℝ} (hq : 0 < q) (k : ℕ) :
    (∫⁻ x, ‖iteratedFDeriv ℝ j (iterationCorrection r (r * Λ) center v₀ k) x‖ₑ ^ q ∂μ) =
      ENNReal.ofReal ((m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ q) ^ k *
        ∫⁻ x, ‖iteratedFDeriv ℝ j v₀ x‖ₑ ^ q ∂μ := by
  let b := r ^ (1 - (j : ℝ)) * Λ
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hr.le _) hΛ
  have hbase : (r * Λ) * r⁻¹ ^ j = b := by
    rw [← Real.rpow_natCast (r⁻¹) j, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
    dsimp only [b]
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
    ring
  have hfactor : (r * Λ) ^ k * ((r ^ k)⁻¹) ^ j = b ^ k := by
    rw [← hbase, mul_pow (r * Λ) (r⁻¹ ^ j), inv_pow (r ^ k) j, ← pow_mul r k j,
      ← pow_mul r⁻¹ j k, inv_pow r (j * k), Nat.mul_comm k j]
  have hrad : (r ^ k) ^ (3 : ℕ) = (r ^ (3 : ℕ)) ^ k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k 3]
  have hnorm : ‖b ^ k‖ₑ ^ q = ENNReal.ofReal (b ^ q) ^ k := by
    rw [Real.enorm_of_nonneg (pow_nonneg hb k), ENNReal.ofReal_pow hb,
      ← ENNReal.rpow_natCast_mul, mul_comm (k : ℝ) q, ENNReal.rpow_mul_natCast,
      ENNReal.ofReal_rpow_of_nonneg hb hq.le]
  rw [lintegral_iteratedFDeriv_iterationCorrection μ hr hinside hsep hB hv hq,
    hfactor, hd, hrad, hnorm, ENNReal.ofReal_pow (pow_nonneg hr.le _),
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_pow, mul_pow]
  dsimp only [b]
  ac_rfl

end Haar

section SobolevSeries

variable [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [CompleteSpace Y]

/-- In the range in which the three factors in (sob) are strictly below
one, the series of compactly supported corrections belongs to `W²ᵖ`.
The proof uses the classical derivatives of the smooth copies as the
approximating weak derivatives. -/
theorem memW2p_tsum_iterationCorrection_three (hr : 0 < r)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hd : Module.finrank ℝ X = 3)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint (iterationCellMap r center i '' B)
      (iterationCellMap r center j '' B))
    (hB : tsupport v₀ ⊆ B) (hcomp : HasCompactSupport v₀) (hv : ContDiff ℝ 3 v₀)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hfactor : ∀ j : ℕ, j ≤ 2 →
      (m : ℝ) * r ^ (3 : ℕ) * (r ^ (1 - (j : ℝ)) * Λ) ^ p.toReal < 1) :
    MemW2p p univ (fun x => ∑' k, iterationCorrection r (r * Λ) center v₀ k x) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀.ne' hpt
  let u := iterationCorrection r (r * Λ) center v₀
  let G (k : ℕ) := fderiv ℝ (u k)
  let H (k : ℕ) := fderiv ℝ (G k)
  have hus : ∀ k, HasW1pGradient p univ (u k) (G k) ∧ HasW1pGradient p univ (G k) (H k) := by
    intro k
    have hc : HasCompactSupport (u k) :=
      iterationCorrection_hasCompactSupport hr.ne' hcomp subset_closure k
    have hs : ContDiff ℝ 3 (u k) := iterationCorrection_contDiff hv k
    have hsG : ContDiff ℝ 2 (G k) := hs.fderiv_right le_rfl
    have hsH : ContDiff ℝ 1 (H k) := hsG.fderiv_right le_rfl
    have huLp : MemLp (u k) p (volume.restrict univ) := by
      rw [Measure.restrict_univ]
      exact hs.continuous.memLp_of_hasCompactSupport hc
    have hGLp : MemLp (G k) p (volume.restrict univ) := by
      rw [Measure.restrict_univ]
      exact hsG.continuous.memLp_of_hasCompactSupport (hc.fderiv ℝ)
    have hHLp : MemLp (H k) p (volume.restrict univ) := by
      rw [Measure.restrict_univ]
      exact hsH.continuous.memLp_of_hasCompactSupport ((hc.fderiv ℝ).fderiv ℝ)
    exact ⟨⟨huLp, hGLp, HasWeakFDerivOn.of_contDiffOn isOpen_univ
      (hs.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).contDiffOn⟩,
      ⟨hGLp, hHLp, HasWeakFDerivOn.of_contDiffOn isOpen_univ
        (hsG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn⟩⟩
  have hmeas (j : ℕ) (hj : j ≤ 2) (k : ℕ) :
      AEStronglyMeasurable (iteratedFDeriv ℝ j (u k)) (volume : Measure X) := by
    have hs : ContDiff ℝ 3 (u k) := iterationCorrection_contDiff hv k
    exact (hs.continuous_iteratedFDeriv
      (by exact_mod_cast (show j ≤ 3 by omega))).aestronglyMeasurable
  have hnorm (j : ℕ) (hj : j ≤ 2) :
      ∑' k, eLpNorm (iteratedFDeriv ℝ j (u k)) p (volume : Measure X) ≠ ⊤ := by
    have hj₃ : ((j + 1 : ℕ) : ℕ∞ω) ≤ 3 := by
      exact_mod_cast (show j + 1 ≤ 3 by omega)
    have hjv : ContDiff ℝ (j + 1 : ℕ) v₀ := hv.of_le hj₃
    have hvLp : MemLp (iteratedFDeriv ℝ j v₀) p (volume : Measure X) :=
      (hjv.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_succ j)).memLp_of_hasCompactSupport
        (hcomp.iteratedFDeriv (𝕜 := ℝ) j)
    have hC := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀.ne' hpt hvLp.eLpNorm_lt_top
    apply tsum_eLpNorm_ne_top_of_geometric_lintegral_bound hp₀ hpt hC.ne
      (ENNReal.ofReal_lt_one.mpr (hfactor j hj))
    · exact hmeas j hj
    intro k
    rw [lintegral_iteratedFDeriv_iterationCorrection_three volume hr hΛ hd hinside hsep hB hjv hq,
      mul_comm]
  have h₀ : ∑' k, eLpNorm (u k) p (volume.restrict univ) ≠ ⊤ := by
    rw [Measure.restrict_univ]
    have heq (k : ℕ) : eLpNorm (u k) p volume = eLpNorm (iteratedFDeriv ℝ 0 (u k)) p volume :=
      eLpNorm_congr_norm_ae
        (by simpa only [Measure.restrict_univ] using (hus k).1.1.aestronglyMeasurable)
        (hmeas 0 (by omega) k) (.of_forall fun _ => norm_iteratedFDeriv_zero.symm)
    simpa only [heq] using hnorm 0 (by omega)
  have h₁ : ∑' k, eLpNorm (G k) p (volume.restrict univ) ≠ ⊤ := by
    rw [Measure.restrict_univ]
    have heq (k : ℕ) : eLpNorm (G k) p volume = eLpNorm (iteratedFDeriv ℝ 1 (u k)) p volume :=
      eLpNorm_congr_norm_ae
        (by simpa only [Measure.restrict_univ] using (hus k).2.1.aestronglyMeasurable)
        (hmeas 1 (by omega) k) (.of_forall fun _ => (norm_iteratedFDeriv_one (u k)).symm)
    simpa only [heq] using hnorm 1 (by omega)
  have h₂ : ∑' k, eLpNorm (H k) p (volume.restrict univ) ≠ ⊤ := by
    rw [Measure.restrict_univ]
    have hnorm₂ (k : ℕ) (x : X) : ‖H k x‖ = ‖iteratedFDeriv ℝ 2 (u k) x‖ := calc
      _ = ‖iteratedFDeriv ℝ 1 (G k) x‖ := (norm_iteratedFDeriv_one (x := x) (G k)).symm
      _ = _ := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := u k) (x := x)
    have heq (k : ℕ) : eLpNorm (H k) p volume = eLpNorm (iteratedFDeriv ℝ 2 (u k)) p volume :=
      eLpNorm_congr_norm_ae (μ := volume) (p := p) (f := H k)
        (g := iteratedFDeriv ℝ 2 (u k))
        (by simpa only [Measure.restrict_univ] using (hus k).2.2.1.aestronglyMeasurable)
        (hmeas 2 le_rfl k) (.of_forall (hnorm₂ k))
    simpa only [heq] using hnorm 2 (by omega)
  exact memW2p_tsum_of_summable hp (fun k => (hus k).1) (fun k => (hus k).2) h₀ h₁ h₂

end SobolevSeries

end Corrections

end FatSingularSets
