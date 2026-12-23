module

public import FatSingularSets.IterationSeries
public import FatSingularSets.CellCollar
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section

/-!
# The finite stopping regions of the Cantor construction

The open cells determine where the iterative replacement continues. The closed
cells define the limit set and ensure finite stopping at every exterior point.
-/

open Filter Metric Set
open scoped BigOperators ContDiff Topology

namespace FatSingularSets

section Stopping

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {m : ℕ} {R r : ℝ} {center : Fin m → X}

/-- The exterior stopping region `𝒟∞` in (regions). -/
def stoppingExterior (R r : ℝ) (center : Fin m → X) : Set X :=
  (⋃ i, iterationCellMap r center i '' ball 0 (4 * R))ᶜ

/-- The interior stopping region `𝒟₀` in (regions). -/
def stoppingInterior (R r : ℝ) (center : Fin m → X) : Set X :=
  stoppingExterior R r center ∩ ball 0 (4 * R)

/-- Membership of the source point in the stopping region for a word of length `k`. -/
def stoppingSource (R r : ℝ) (center : Fin m → X) (k : ℕ) (y : X) : Prop :=
  y ∈ stoppingExterior R r center ∧ (0 < k → y ∈ ball 0 (4 * R))

private theorem wordMap_mem_openCell
    (hopen : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    {k : ℕ} (w : Fin k → Fin m) {y : X} (hy : y ∈ ball (0 : X) (4 * R)) :
    iterationWordMap r center w y ∈ ball (0 : X) (4 * R) :=
  iterationWordMap_image_subset hopen k w ⟨y, hy, rfl⟩

private theorem stopping_word_exists_of_missing_level
    (hopen : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    {x : X} {k : ℕ}
    (hx : ∀ w : Fin k → Fin m, x ∉ iterationWordMap r center w '' closedBall 0 (4 * R)) :
    ∃ (l : ℕ) (w : Fin l → Fin m) (y : X),
      x = iterationWordMap r center w y ∧ stoppingSource R r center l y := by
  classical
  induction k generalizing x with
  | zero =>
    have hb : x ∉ ball (0 : X) (4 * R) := by
      intro h
      exact hx Fin.elim0 ⟨x, ball_subset_closedBall h, iterationWordMap_zero ..⟩
    refine ⟨0, Fin.elim0, x, (iterationWordMap_zero ..).symm, ?_⟩
    constructor
    · intro he
      obtain ⟨i, hi⟩ := mem_iUnion.mp he
      exact hb (hopen i hi)
    · omega
  | succ k ih =>
    by_cases h : x ∈ stoppingExterior R r center
    · exact ⟨0, Fin.elim0, x, (iterationWordMap_zero ..).symm, h, by omega⟩
    · have h' : x ∈ ⋃ i, iterationCellMap r center i '' ball 0 (4 * R) := by
        by_contra hn
        exact h hn
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp h'
      have hn (w : Fin k → Fin m) :
          z ∉ iterationWordMap r center w '' closedBall 0 (4 * R) := by
        rintro ⟨q, hq, rfl⟩
        exact hx (Fin.cons i w) ⟨q, hq, iterationWordMap_cons ..⟩
      obtain ⟨l, w, y, heq, hy, hyl⟩ := ih hn
      refine ⟨l + 1, Fin.cons i w, y, ?_, hy, fun _ => ?_⟩
      · rw [iterationWordMap_cons, ← heq]
      · by_cases hl : l = 0
        · subst l
          rw [iterationWordMap_zero] at heq
          exact heq ▸ hz
        · exact hyl (Nat.pos_of_ne_zero hl)

private theorem stopping_word_unique
    (hr : r ≠ 0)
    (hopen : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    (hsep : Pairwise fun i j => Disjoint
      (iterationCellMap r center i '' closedBall 0 (4 * R))
      (iterationCellMap r center j '' closedBall 0 (4 * R)))
    {k l : ℕ} {w : Fin k → Fin m} {v : Fin l → Fin m} {y z : X}
    (hy : stoppingSource R r center k y) (hz : stoppingSource R r center l z)
    (heq : iterationWordMap r center w y = iterationWordMap r center v z) :
    (⟨k, w⟩ : Σ n, Fin n → Fin m) = ⟨l, v⟩ ∧ y = z := by
  induction k generalizing l with
  | zero =>
    rw [iterationWordMap_zero] at heq
    cases l with
    | zero =>
      rw [iterationWordMap_zero] at heq
      exact ⟨congrArg (Sigma.mk 0) (Subsingleton.elim _ _), heq⟩
    | succ l =>
      rw [← Fin.cons_self_tail v, iterationWordMap_cons] at heq
      exfalso
      exact hy.1 (mem_iUnion.mpr ⟨v 0, _, wordMap_mem_openCell hopen (Fin.tail v)
        (hz.2 (Nat.zero_lt_succ _)), heq.symm⟩)
  | succ k ih =>
    cases l with
    | zero =>
      rw [iterationWordMap_zero, ← Fin.cons_self_tail w, iterationWordMap_cons] at heq
      exfalso
      exact hz.1 (mem_iUnion.mpr ⟨w 0, _, wordMap_mem_openCell hopen (Fin.tail w)
        (hy.2 (Nat.zero_lt_succ _)), heq⟩)
    | succ l =>
      let wy := iterationWordMap r center (Fin.tail w) y
      let vz := iterationWordMap r center (Fin.tail v) z
      have hy' := wordMap_mem_openCell hopen (Fin.tail w) (hy.2 (Nat.zero_lt_succ _))
      have hz' := wordMap_mem_openCell hopen (Fin.tail v) (hz.2 (Nat.zero_lt_succ _))
      rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail v,
        iterationWordMap_cons, iterationWordMap_cons] at heq
      have hfirst : w 0 = v 0 := by
        by_contra h
        exact Set.disjoint_left.mp (hsep h) ⟨wy, ball_subset_closedBall hy', rfl⟩
          ⟨vz, ball_subset_closedBall hz', heq.symm⟩
      have htail : wy = vz := iterationCellMap_injective (center := center) hr (v 0) (by
        rw [hfirst] at heq
        exact heq)
      obtain ⟨hwv, hyz⟩ := ih ⟨hy.1, fun _ => hy.2 (Nat.zero_lt_succ _)⟩
        ⟨hz.1, fun _ => hz.2 (Nat.zero_lt_succ _)⟩ htail
      refine ⟨?_, hyz⟩
      let extend (j : Fin m) (p : Σ n, Fin n → Fin m) : Σ n, Fin n → Fin m :=
        ⟨p.1 + 1, Fin.cons j p.2⟩
      have h := congrArg₂ extend hfirst hwv
      simpa only [extend, Fin.cons_self_tail] using h

/-- Each point outside the nested Cantor set has a unique finite stopping word
and a unique source point. The word of length zero uses `𝒟∞` and positive
length uses `𝒟₀`. -/
theorem existsUnique_stoppingWord (hr : 0 < r)
    (hopen : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    (hsep : Pairwise fun i j => Disjoint
      (iterationCellMap r center i '' closedBall 0 (4 * R))
      (iterationCellMap r center j '' closedBall 0 (4 * R)))
    {x : X} (hx : x ∉ cantorNested R r center) :
    ∃! p : (Σ k, Fin k → Fin m) × X,
      x = iterationWordMap r center p.1.2 p.2 ∧
        stoppingSource R r center p.1.1 p.2 := by
  classical
  have hmissing : ∃ k : ℕ, ∀ w : Fin (k + 1) → Fin m,
      x ∉ iterationWordMap r center w '' closedBall 0 (4 * R) := by
    by_contra hn
    push Not at hn
    apply hx
    refine mem_iInter.mpr fun k => ?_
    obtain ⟨w, hw⟩ := hn k
    refine mem_iUnion.mpr ⟨w, ?_⟩
    rw [iterationWordMap_image_closedBall hr, mul_comm] at hw
    exact hw
  obtain ⟨k, hk⟩ := hmissing
  obtain ⟨l, w, y, heq, hy⟩ := stopping_word_exists_of_missing_level hopen hk
  refine ⟨(⟨l, w⟩, y), ⟨heq, hy⟩, ?_⟩
  rintro ⟨⟨n, v⟩, z⟩ ⟨heq', hz⟩
  obtain ⟨hword, hsource⟩ := stopping_word_unique hr.ne' hopen hsep hz hy
    (heq'.symm.trans heq)
  exact Prod.ext hword hsource

private theorem mem_wordImage_cantor {k : ℕ} [CompleteSpace X] [NeZero m]
    (hr : 0 < r) (hr₁ : r ≤ 1 / 4) (hR : 8 ≤ R) (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2)
    {x : X} (hx : x ∈ cantorNested R r center) :
    ∃ w : Fin k → Fin m, x ∈ iterationWordMap r center w '' cantorNested R r center := by
  have hrlt : r < 1 := by linarith only [hr₁]
  rw [cantorNested_eq_range hr hr₁ hR hcenter] at hx ⊢
  obtain ⟨digits, rfl⟩ := hx
  let w : Fin k → Fin m := fun j => digits j
  refine ⟨w, ?_⟩
  change cantorCode r center digits ∈ (fun y => (∑ j : Fin k, r ^ (j : ℕ) • center (w j)) +
    r ^ k • y) '' range (cantorCode r center)
  rw [← cantorCylinder_eq_image hr.le hrlt hcenter w]
  exact ⟨digits, fun _ => rfl, rfl⟩

private theorem dist_wordMaps (hr : 0 ≤ r) {k : ℕ} (w : Fin k → Fin m) (x y : X) :
    dist (iterationWordMap r center w x) (iterationWordMap r center w y) =
      r ^ k * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, iterationWordMap, iterationWordMap,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hr _)]

private theorem unit_norm_le_mem_cantor [CompleteSpace X]
    (e : X) (he : ‖e‖ = 1) {s : ℝ} (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    {y : X} (hy : y ∈ cantorNested R (lengthScale s m) (iterationCenter e m)) : ‖y‖ ≤ 1 :=
  (mem_ball_zero_iff.mp ((nested_cantor_properties e he hm hR hchoice).2.2.2.2.1 hy)).le

private theorem stopping_lengthBounds {s : ℝ} (hm : 2 ≤ m) (hR : 8 ≤ R)
    (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    0 < lengthScale s m ∧ lengthScale s m ≤ 1 / 4 := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < lengthScale s m := Real.rpow_pos_of_pos hm₀ _
  have hscale : 4 ≤ 40 * R * (m : ℝ) := by
    nlinarith only [mul_le_mul hR hm₂ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith only [hR] : 0 ≤ R)]
  exact ⟨hr, (le_div_iff₀ (by norm_num)).2 (by
    nlinarith only [hchoice, mul_le_mul_of_nonneg_right hscale hr.le])⟩

/-- The actual iteration cells from (scales) and (choicem) give the unique
stopping representation (stop), including the exterior word of length zero. -/
theorem iteration_existsUnique_stoppingWord (e : X) (he : ‖e‖ = 1)
    {s : ℝ} (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    {x : X} (hx : x ∉ cantorNested R (lengthScale s m) (iterationCenter e m)) :
    let r := lengthScale s m
    let center := iterationCenter e m
    ∃! p : (Σ k, Fin k → Fin m) × X,
      x = iterationWordMap r center p.1.2 p.2 ∧
        stoppingSource R r center p.1.1 p.2 := by
  obtain ⟨hfirst, hsep⟩ := iteration_first_cells e he hm hR hchoice
  have hsmall : ball (0 : X) 1 ⊆ ball 0 (4 * R) := ball_subset_ball (by linarith only [hR])
  exact existsUnique_stoppingWord (stopping_lengthBounds hm hR hchoice).1
    (fun i => (image_mono ball_subset_closedBall).trans ((hfirst i).trans hsmall)) hsep hx


/-- The actual nested Cantor set is the union of its first-generation copies. -/
theorem iteration_cantor_eq_iUnion [CompleteSpace X] (e : X) (he : ‖e‖ = 1)
    {s : ℝ} (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    let r := lengthScale s m
    let center := iterationCenter e m
    let C := cantorNested R r center
    C = ⋃ i, iterationCellMap r center i '' C := by
  dsimp only
  let r := lengthScale s m
  let center := iterationCenter e m
  let C := cantorNested R r center
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hr, hr₁⟩ := stopping_lengthBounds hm hR hchoice
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w, y, hy, rfl⟩ := mem_wordImage_cantor (k := 1) hr hr₁ hR
      (norm_iterationCenter_le e he) hx
    rw [← Fin.cons_self_tail w, iterationWordMap_cons, iterationWordMap_zero]
    exact mem_iUnion.mpr ⟨w 0, y, hy, rfl⟩
  · intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    let w : Fin 1 → Fin m := Fin.cons i Fin.elim0
    apply ((iteration_cantor_pieces e he hm hR hchoice w).1.trans_subset inter_subset_left)
    refine ⟨y, hy, ?_⟩
    change iterationWordMap r center w y = iterationCellMap r center i y
    dsimp only [w]
    rw [iterationWordMap_cons, iterationWordMap_zero]

/-- At the iteration scale the Cantor set is contained in the precise
positive segment of length `2/3` from the first assertion of Lemma (l.13). -/
theorem iteration_cantor_subset_segment [CompleteSpace X] (e : X) (he : ‖e‖ = 1)
    {s : ℝ} (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    cantorNested R (lengthScale s m) (iterationCenter e m) ⊆
      (fun t : ℝ => t • e) '' Ioc 0 (2 / 3) := by
  let r := lengthScale s m
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hr, hr₁⟩ := stopping_lengthBounds hm hR hchoice
  have hrlt : r < 1 := by linarith only [hr₁]
  rw [cantorNested_eq_range hr hr₁ hR (norm_iterationCenter_le e he)]
  rintro _ ⟨digits, rfl⟩
  let a (i : Fin m) : ℝ := ((i : ℕ) + 1 : ℝ) / (2 * m)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha₀ (i : Fin m) : 0 < a i := by dsimp only [a]; positivity
  have ha (i : Fin m) : ‖a i‖ ≤ 1 / 2 := by
    simpa only [iterationCenter, smul_eq_mul, mul_one, a] using
      norm_iterationCenter_le (1 : ℝ) (by norm_num) i
  have hgeom := (summable_geometric_of_lt_one hr.le hrlt).mul_right (1 / 2 : ℝ)
  have hsum : Summable fun j : ℕ => r ^ j * a (digits j) := by
    apply hgeom.of_norm_bounded
    intro j
    rw [norm_mul, Real.norm_eq_abs (r ^ j), abs_of_nonneg (pow_nonneg hr.le j)]
    exact mul_le_mul_of_nonneg_left (ha (digits j)) (pow_nonneg hr.le j)
  let t := ∑' j : ℕ, r ^ j * a (digits j)
  have htpos : 0 < t := by
    have hb := hsum.le_tsum 0 fun j _ => mul_nonneg (pow_nonneg hr.le j) (ha₀ (digits j)).le
    exact (mul_pos (pow_pos hr 0) (ha₀ (digits 0))).trans_le hb
  have htbound : t ≤ 2 / 3 := by
    calc
      _ ≤ ∑' j : ℕ, r ^ j * (1 / 2 : ℝ) := hsum.tsum_le_tsum (fun j =>
        mul_le_mul_of_nonneg_left ((le_abs_self (a (digits j))).trans (ha (digits j)))
          (pow_nonneg hr.le j)) hgeom
      _ = (1 - r)⁻¹ * (1 / 2) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hr.le hrlt]
      _ ≤ _ := by
        rw [← div_eq_inv_mul]
        apply (div_le_iff₀ (sub_pos.mpr hrlt)).mpr
        linarith only [hr₁]
  refine ⟨t, ⟨htpos, htbound⟩, ?_⟩
  change (∑' j : ℕ, r ^ j * a (digits j)) • e = cantorCode r (iterationCenter e m) digits
  rw [← hsum.tsum_smul_const e, cantorCode]
  exact tsum_congr fun j => (smul_smul (r ^ j) (a (digits j)) e).symm

private theorem cellMap_mem_iff_dist_lt (hr : 0 < r) (i : Fin m) {x : X} :
    x ∈ iterationCellMap r center i '' ball 0 (4 * R) ↔ dist x (center i) < r * (4 * R) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [iterationCellMap, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_lt_mul_iff_right₀ hr]
    exact mem_ball_zero_iff.mp hy
  · intro hx
    refine ⟨r⁻¹ • (x - center i), mem_ball_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm,
        ← div_eq_inv_mul]
      exact (div_lt_iff₀ hr).2 (by simpa only [mul_comm (4 * R)] using hx)
    · rw [iterationCellMap, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

private theorem exterior_dist_lower (hr : 0 < r) {x : X}
    (hx : x ∈ stoppingExterior R r center) {i : Fin m} {z : X} (hz : ‖z‖ ≤ 1) :
    (4 * R - 1) * r ≤ dist x (iterationCellMap r center i z) := by
  have hlarge : r * (4 * R) ≤ dist x (center i) := by
    apply le_of_not_gt
    intro h
    exact hx (mem_iUnion.mpr ⟨i, (cellMap_mem_iff_dist_lt hr i).mpr h⟩)
  have hsmall : dist (iterationCellMap r center i z) (center i) ≤ r := by
    rw [iterationCellMap, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hr.le
  linarith only [hlarge, hsmall, dist_triangle x (iterationCellMap r center i z) (center i)]

/-- The lower distance bound in (distC) on the exterior stopping region. -/
theorem iteration_exterior_infDist_lower [CompleteSpace X] (e : X) (he : ‖e‖ = 1)
    {s : ℝ} (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    {x : X} (hx : x ∈ stoppingExterior R (lengthScale s m) (iterationCenter e m)) :
    (4 * R - 1) * lengthScale s m ≤
      infDist x (cantorNested R (lengthScale s m) (iterationCenter e m)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hr, hr₁⟩ := stopping_lengthBounds hm hR hchoice
  apply (le_infDist (nested_cantor_properties e he hm hR hchoice).1).2
  intro z hz
  obtain ⟨w, y, hy, rfl⟩ := mem_wordImage_cantor (k := 1) hr hr₁ hR
    (norm_iterationCenter_le e he) hz
  rw [← Fin.cons_self_tail w, iterationWordMap_cons, iterationWordMap_zero]
  exact exterior_dist_lower hr hx (unit_norm_le_mem_cantor e he hm hR hchoice hy)

/-- The two distance bounds in (distC) at an interior stopping point. -/
theorem iteration_interior_infDist_bounds [CompleteSpace X] (e : X) (he : ‖e‖ = 1)
    {s : ℝ} (hm : 2 ≤ m) (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    {k : ℕ} (w : Fin k → Fin m) {y : X}
    (hy : y ∈ stoppingInterior R (lengthScale s m) (iterationCenter e m)) :
    let r := lengthScale s m
    let center := iterationCenter e m
    let x := iterationWordMap r center w y
    let C := cantorNested R r center
    (4 * R - 1) * r ^ (k + 1) ≤ infDist x C ∧ infDist x C ≤ (4 * R + 1) * r ^ k := by
  dsimp only
  let r := lengthScale s m
  let center := iterationCenter e m
  let C := cantorNested R r center
  let x := iterationWordMap r center w y
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hr, hr₁⟩ := stopping_lengthBounds hm hR hchoice
  have hrk : 0 < r ^ k := pow_pos hr _
  have hC : C.Nonempty := (nested_cantor_properties e he hm hR hchoice).1
  have hCball (v : Fin k → Fin m) : iterationWordMap r center v '' C ⊆ C := by
    exact (iteration_cantor_pieces e he hm hR hchoice v).1.trans_subset inter_subset_left
  have hlarge : 0 ≤ r ^ k * (4 * R) := by positivity
  have hy₀ : ‖y‖ < 4 * R := mem_ball_zero_iff.mp hy.2
  change (4 * R - 1) * r ^ (k + 1) ≤ infDist x C ∧
    infDist x C ≤ (4 * R + 1) * r ^ k
  constructor
  · apply (le_infDist hC).2
    intro z hz
    obtain ⟨v, t, ht, rfl⟩ := mem_wordImage_cantor (k := k) hr hr₁ hR
      (norm_iterationCenter_le e he) hz
    by_cases hwv : w = v
    · subst v
      rw [dist_wordMaps hr.le, pow_succ]
      have hb := (iteration_exterior_infDist_lower e he hm hR hchoice hy.1).trans
        (infDist_le_dist_of_mem ht)
      nlinarith only [mul_le_mul_of_nonneg_left hb hrk.le]
    · have hinside : ∀ i, iterationCellMap r center i '' closedBall 0 (4 * R) ⊆
          closedBall 0 (4 * R) := fun i => (iteration_first_cells e he hm hR hchoice).1 i |>.trans
            ((ball_subset_ball (by linarith only [hR] : (1 : ℝ) ≤ 4 * R)).trans ball_subset_closedBall)
      have hsep : Disjoint (iterationWordMap r center w '' closedBall 0 (4 * R))
          (iterationWordMap r center v '' closedBall 0 (4 * R)) :=
        iterationWordMap_disjoint hinside hr.ne' (iteration_first_cells e he hm hR hchoice).2 k hwv
      rw [iterationWordMap_image_closedBall hr, iterationWordMap_image_closedBall hr] at hsep
      have hd := (disjoint_closedBall_closedBall_iff hlarge hlarge).1 hsep
      have hxw : dist x (iterationWordCenter r center w) ≤ 4 * R * r ^ k := by
        have hxball := show x ∈ iterationWordMap r center w '' closedBall 0 (4 * R) from
          ⟨y, ball_subset_closedBall hy.2, rfl⟩
        rw [iterationWordMap_image_closedBall hr, mul_comm, mem_closedBall] at hxball
        exact hxball
      have htv : dist (iterationWordMap r center v t) (iterationWordCenter r center v) ≤ r ^ k := by
        rw [dist_eq_norm, iterationWordMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hrk]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (unit_norm_le_mem_cantor e he hm hR hchoice ht) hrk.le
      have htriangle := dist_triangle4 (iterationWordCenter r center w) x
        (iterationWordMap r center v t) (iterationWordCenter r center v)
      rw [dist_comm (iterationWordCenter r center w) x] at htriangle
      have hbound : (4 * R - 1) * r ^ k ≤ dist x (iterationWordMap r center v t) := by
        linarith only [hd, hxw, htv, htriangle]
      refine le_trans ?_ hbound
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le (by linarith only [hr₁])
        (Nat.le_succ k)) (by linarith only [hR])
  · obtain ⟨t, ht⟩ := hC
    refine (infDist_le_dist_of_mem (hCball w ⟨t, ht, rfl⟩)).trans ?_
    rw [dist_wordMaps hr.le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((dist_le_norm_add_norm y t).trans (add_le_add hy₀.le
        (unit_norm_le_mem_cantor e he hm hR hchoice ht))) hrk.le

private def closedLevel (R r : ℝ) (center : Fin m → X) (k : ℕ) : Set X :=
  ⋃ w : Fin k → Fin m, iterationWordMap r center w '' closedBall 0 (4 * R)

private theorem closedLevel_antitone
    (hinside : ∀ i, iterationCellMap r center i '' closedBall 0 (4 * R) ⊆
      closedBall 0 (4 * R)) : Antitone (closedLevel R r center) := by
  intro k j hkj
  induction k generalizing j with
  | zero =>
    intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨Fin.elim0, x, iterationWordMap_image_subset hinside j w hw,
      iterationWordMap_zero ..⟩
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro x hx
      obtain ⟨w, t, ht, rfl⟩ := mem_iUnion.mp hx
      have hy : iterationWordMap r center (Fin.tail w) t ∈ closedLevel R r center j :=
        mem_iUnion.mpr ⟨Fin.tail w, t, ht, rfl⟩
      obtain ⟨v, z, hz, heq⟩ := mem_iUnion.mp (ih (Nat.le_of_succ_le_succ hkj) hy)
      refine mem_iUnion.mpr ⟨Fin.cons (w 0) v, z, hz, ?_⟩
      rw [iterationWordMap_cons, heq, ← iterationWordMap_cons, Fin.cons_self_tail]

/-- Outside the Cantor set the correction series is locally a finite sum. -/
theorem iterationLimit_eventuallyEq_profile {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℝ} {U₀ U₁ : X → Y} (hr : 0 < r)
    (hinside : ∀ i, iterationCellMap r center i '' closedBall 0 (4 * R) ⊆
      closedBall 0 (4 * R))
    (hsupp : Function.support (U₁ - U₀) ⊆ closedBall (0 : X) (4 * R))
    {x : X} (hx : x ∉ cantorNested R r center) :
    ∃ k : ℕ, iterationLimit r a center U₀ U₁ =ᶠ[𝓝 x] iterationProfile r a center U₀ U₁ k := by
  classical
  have hk : ∃ k : ℕ, x ∉ closedLevel R r center (k + 1) := by
    by_contra hn
    push Not at hn
    exact hx (mem_iInter.mpr fun k => by
      obtain ⟨w, hw⟩ := mem_iUnion.mp (hn k)
      rw [iterationWordMap_image_closedBall hr, mul_comm] at hw
      exact mem_iUnion.mpr ⟨w, hw⟩)
  obtain ⟨k, hk⟩ := hk
  have hClosed : IsClosed (closedLevel R r center (k + 1)) := by
    apply isClosed_iUnion_of_finite
    intro w
    rw [iterationWordMap_image_closedBall hr]
    exact isClosed_closedBall
  refine ⟨k + 1, ?_⟩
  filter_upwards [hClosed.isOpen_compl.eventually_mem hk] with z hz
  rw [iterationLimit, iterationProfile]
  congr 1
  apply tsum_eq_sum
  intro j hj
  have hkj : k + 1 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
  have hzj : z ∉ closedLevel R r center j := fun hzj =>
    hz (closedLevel_antitone hinside hkj hzj)
  apply Finset.sum_eq_zero
  intro w _
  by_contra hn
  exact hzj (mem_iUnion.mpr ⟨w, support_iterationCorrectionTerm_subset hr.ne' w hsupp hn⟩)

/-- The locally finite correction series is smooth on the complement of the
nested Cantor set. -/
theorem contDiffOn_iterationLimit_compl_cantor {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ∞ω}
    {a : ℝ} {U₀ U₁ : X → Y} (hr : 0 < r)
    (hinside : ∀ i, iterationCellMap r center i '' closedBall 0 (4 * R) ⊆
      closedBall 0 (4 * R))
    (hsupp : Function.support (U₁ - U₀) ⊆ closedBall (0 : X) (4 * R))
    (h₀ : ContDiff ℝ n U₀) (h₁ : ContDiff ℝ n U₁) :
    ContDiffOn ℝ n (iterationLimit r a center U₀ U₁) (cantorNested R r center)ᶜ := by
  intro x hx
  obtain ⟨k, hk⟩ := iterationLimit_eventuallyEq_profile (a := a) hr hinside hsupp hx
  have h := (iterationProfile_contDiff (r := r) (a := a) (center := center) h₀ h₁ k).contDiffAt
    (x := x)
  exact (h.congr_of_eventuallyEq hk).contDiffWithinAt

section CopyDerivative

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : X → Y} {A : Fin m → X → Y} {Λ : ℝ}
variable {M : Fin m → X →L[ℝ] Y}

/-- Differentiating one cell copy adds the marker derivative and scales the
source derivative by `Λ`. The source ball is open, including at the point
where the equality is differentiated. -/
theorem hasFDerivAt_iterationCellMap_of_copy (hr : r ≠ 0)
    (hcopy : ∀ i y, y ∈ ball (0 : X) (4 * R) →
      U (iterationCellMap r center i y) = A i y + (r * Λ) • U y)
    {i : Fin m} {y : X} (hy : y ∈ ball (0 : X) (4 * R))
    (hA : HasFDerivAt (A i) (r • M i) y)
    {D : X →L[ℝ] Y} (hD : HasFDerivAt U D y) :
    HasFDerivAt U (M i + Λ • D) (iterationCellMap r center i y) := by
  let x := iterationCellMap r center i y
  let ψ := fun x : X => r⁻¹ • (x - center i)
  have hψx : ψ x = y := by
    dsimp only [ψ, x, iterationCellMap]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hSψ (z : X) : iterationCellMap r center i (ψ z) = z := by
    dsimp only [ψ, iterationCellMap]
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  have hψ : HasFDerivAt ψ (r⁻¹ • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id x).sub_const (center i)).const_smul _
  have hlocal : ∀ᶠ z in 𝓝 x, ψ z ∈ ball (0 : X) (4 * R) := by
    apply hψ.continuousAt.tendsto.eventually
    rw [hψx]
    exact isOpen_ball.eventually_mem hy
  have hE : U =ᶠ[𝓝 x] (fun z => A i z + (r * Λ) • U z) ∘ ψ := by
    filter_upwards [hlocal] with z hz
    simpa only [Function.comp_apply, hSψ] using hcopy i (ψ z) hz
  have hcomp := hA.add (hD.const_smul (r * Λ))
  rw [← hψx] at hcomp
  have hderiv := ((hcomp.comp x hψ).congr_of_eventuallyEq hE)
  convert hderiv using 1
  ext z
  have hcancel : r⁻¹ * (r * Λ) = Λ := by
    rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hr,
    one_smul, hcancel]

/-- Differentiating along a finite word gives the derivative in (word),
with the marker shifts expanded as a finite sum. -/
theorem hasFDerivAt_iterationWordMap_of_copy (hr : r ≠ 0)
    (hopen : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    (hcopy : ∀ i y, y ∈ ball (0 : X) (4 * R) →
      U (iterationCellMap r center i y) = A i y + (r * Λ) • U y)
    (hA : ∀ i y, HasFDerivAt (A i) (r • M i) y)
    {y : X} (hy : y ∈ ball (0 : X) (4 * R)) {D : X →L[ℝ] Y} (hD : HasFDerivAt U D y)
    {k : ℕ} (w : Fin k → Fin m) :
    HasFDerivAt U (Λ ^ k • D + ∑ j : Fin k, Λ ^ (j : ℕ) • M (w j))
      (iterationWordMap r center w y) := by
  induction k with
  | zero =>
    simpa only [iterationWordMap_zero, pow_zero, one_smul, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] using hD
  | succ k ih =>
    let v := Fin.tail w
    let z := iterationWordMap r center v y
    have hz : z ∈ ball (0 : X) (4 * R) := wordMap_mem_openCell hopen v hy
    have hstep := hasFDerivAt_iterationCellMap_of_copy hr hcopy hz (hA (w 0) z) (ih v)
    rw [← iterationWordMap_cons, Fin.cons_self_tail] at hstep
    convert hstep using 1
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, smul_add, smul_smul,
      ← pow_succ', Finset.smul_sum]
    simp only [v, Fin.tail, Fin.val_succ, smul_smul, ← pow_succ']
    abel


private theorem hasFDerivAt_stoppingSource_of_copy (hr : r ≠ 0)
    (hopen : ∀ i, iterationCellMap r center i '' ball 0 (4 * R) ⊆ ball 0 (4 * R))
    (hcopy : ∀ i y, y ∈ ball (0 : X) (4 * R) →
      U (iterationCellMap r center i y) = A i y + (r * Λ) • U y)
    (hA : ∀ i y, HasFDerivAt (A i) (r • M i) y)
    {y : X} {D : X →L[ℝ] Y} (hD : HasFDerivAt U D y)
    {k : ℕ} (w : Fin k → Fin m) (hy : stoppingSource R r center k y) :
    HasFDerivAt U (Λ ^ k • D + ∑ j : Fin k, Λ ^ (j : ℕ) • M (w j))
      (iterationWordMap r center w y) := by
  cases k with
  | zero =>
    simpa only [iterationWordMap_zero, pow_zero, one_smul, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] using hD
  | succ k =>
    exact hasFDerivAt_iterationWordMap_of_copy hr hopen hcopy hA (hy.2 (Nat.zero_lt_succ _)) hD w

end CopyDerivative

private theorem iterationLimit_copy_of_compact {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a : ℝ} {S B : Set X} {U₀ U₁ : X → Y} {A : Fin m → X → Y}
    (hr : r ≠ 0) (ha : 0 ≤ a) (ha' : a < 1)
    (hinside : ∀ i, iterationCellMap r center i '' B ⊆ B)
    (hsep : Pairwise fun i j => Disjoint
      (iterationCellMap r center i '' B) (iterationCellMap r center j '' B))
    (hS : IsCompact S) (hSB : S ⊆ B) (hsupp : tsupport (U₁ - U₀) ⊆ S)
    (hv : Continuous (U₁ - U₀))
    (hcell : ∀ i y, y ∈ B →
      U₁ (iterationCellMap r center i y) = A i y + a • U₀ y) :
    ∀ i y, y ∈ B → iterationLimit r a center U₀ U₁ (iterationCellMap r center i y) =
      A i y + a • iterationLimit r a center U₀ U₁ y := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hv.continuousOn
  have hbound (x : X) : ‖(U₁ - U₀) x‖ ≤ max C 0 := by
    by_cases h : x ∈ S
    · exact (hC x h).trans (le_max_left _ _)
    · have hzero : (U₁ - U₀) x = 0 := by
        by_contra hn
        exact h (hsupp (subset_closure hn))
      rw [hzero, norm_zero]
      exact le_max_right _ _
  have hlim := tendstoUniformly_iterationProfile hr ha ha' hinside hsep
    (hsupp.trans hSB) hv (le_max_right _ _) hbound
  exact fun i y hy => iterationLimit_cellMap hr hinside hsep
    (subset_closure.trans (hsupp.trans hSB)) hcell hlim i hy


private theorem iterationLimit_eq_firstReplacement_off_cells {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℝ} {S : Set X} {U₀ U₁ : X → Y} (hr : r ≠ 0)
    (hinside : ∀ i, iterationCellMap r center i '' S ⊆ S)
    (hsupp : Function.support (U₁ - U₀) ⊆ S) {x : X}
    (hx : x ∉ ⋃ i, iterationCellMap r center i '' S) :
    iterationLimit r a center U₀ U₁ x = U₁ x := by
  rw [iterationLimit, tsum_eq_sum (s := Finset.range 1)]
  · rw [Finset.sum_range_one, iterationCorrection_zero]
    exact add_sub_cancel _ _
  · intro j hj
    cases j with
    | zero => exact (hj (Finset.mem_range.mpr Nat.zero_lt_one)).elim
    | succ k => exact iterationCorrection_succ_eq_zero hr hinside subset_rfl hsupp hx k

end Stopping

namespace CellMap

open ModelMap (Vec3)
open CellCutoff (center transitionScale branchBasis etaFrozen)
open CellQuadratic (Target scalarBlocks)

/-- Smoothness off the Cantor set for the exact limit of the paper's cell
replacement at its iteration scales. -/
theorem contDiffOn_cellIterationLimit (l m : ℕ) {s α R K T ε μ : ℝ}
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
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (iterationLimit r (r * Λ) (center m) U₀ U₁)
      (cantorNested R r (center m))ᶜ := by
  dsimp only
  obtain ⟨h₁, _, hsupp⟩ := firstReplacement_at_iteration_scales l m hs hα hα' hm hR hK hT hε
    hS hφ hchoice₁ hchoice₂
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  apply contDiffOn_iterationLimit_compl_cantor (stopping_lengthBounds hm hR hchoice₁).1
    (fun i => (iteration_first_cells _ he hm hR hchoice₁).1 i |>.trans
      ((ball_subset_ball (by linarith only [hR] : (1 : ℝ) ≤ 4 * R)).trans ball_subset_closedBall))
    ((subset_closure.trans hsupp).trans (closedBall_subset_closedBall (by linarith only [hR])))
    (contDiff_initialProfile l m (by linarith only [hR]) K (s / 2 + α)) h₁

/-- The limiting cell map satisfies (copy) for the actual initial profiles and
exact scaling parameters. -/
theorem cellIterationLimit_copy (l m : ℕ) {s α R K T ε μ : ℝ}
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
    ∀ i y, y ∈ ball (0 : Vec3) (4 * R) →
      U (iterationCellMap r (center m) i y) =
        affineCorrection l R K γ T ε μ r i y + (r * Λ) • U y := by
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let B := ball (0 : Vec3) (4 * R)
  obtain ⟨h₁, hcell, hsupp⟩ := firstReplacement_at_iteration_scales l m hs hα hα' hm hR hK hT hε
    hS hφ hchoice₁ hchoice₂
  have h₀ := contDiff_initialProfile l m (by linarith only [hR]) K γ
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hfirst, hsep⟩ := iteration_first_cells _ he hm hR hchoice₁
  have hinside (i : Fin m) : iterationCellMap r (center m) i '' B ⊆ B :=
    (image_mono ball_subset_closedBall).trans ((hfirst i).trans (ball_subset_ball (by
      linarith only [hR])))
  have hsep' : Pairwise fun i j : Fin m => Disjoint
      (iterationCellMap r (center m) i '' B) (iterationCellMap r (center m) j '' B) :=
    fun _ _ hij => (hsep hij).mono (image_mono ball_subset_closedBall)
      (image_mono ball_subset_closedBall)
  have hr : 0 < r := (stopping_lengthBounds hm hR hchoice₁).1
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hr _
  obtain ⟨_, _, _, ha, ha'⟩ := iteration_scales hs hα' hm
  have hc : ∀ i (y : Vec3), y ∈ B → U₁ (iterationCellMap r (center m) i y) =
      affineCorrection l R K γ T ε μ r i y + (r * Λ) • U₀ y := hcell
  exact iterationLimit_copy_of_compact (r := r) (a := r * Λ) (B := B) (U₀ := U₀) (U₁ := U₁)
    (A := affineCorrection l R K γ T ε μ r) hr.ne' (mul_nonneg hr.le hΛ.le) (ha.trans_lt ha')
    hinside hsep' (isCompact_closedBall (0 : Vec3) (2 * R))
    (closedBall_subset_ball (by linarith only [hR])) hsupp (h₁.sub h₀).continuous hc

/-- The target-valued linear map `z ↦ (0, ξ ⊗ z)` whose derivative contributes
only to the marker blocks in (word). -/
noncomputable def markerDerivative (l : ℕ) {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    Vec3 →L[ℝ] Target l m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (0, scalarBlocks ξ z)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective (p := 2)
      apply Prod.ext
      · change (0 : CellQuadratic.ConeTarget l m) = 0 + 0
        rw [add_zero]
      · change scalarBlocks ξ (x + y) = scalarBlocks ξ x + scalarBlocks ξ y
        apply PiLp.ext
        intro j
        exact smul_add (ξ j) x y
    map_smul' := by
      intro c x
      apply WithLp.ofLp_injective (p := 2)
      apply Prod.ext
      · change (0 : CellQuadratic.ConeTarget l m) = c • 0
        rw [smul_zero]
      · change scalarBlocks ξ (c • x) = c • scalarBlocks ξ x
        apply PiLp.ext
        intro j
        exact smul_comm (ξ j) c x }

set_option synthInstance.maxHeartbeats 100000 in
/-- The actual affine correction has derivative `r` times its marker block. -/
theorem hasFDerivAt_affineCorrection (l : ℕ) {m : ℕ} (R K γ T ε μ r : ℝ)
    (i : Fin m) (y : Vec3) :
    HasFDerivAt (affineCorrection l R K γ T ε μ r i)
      (r • ((μ * etaFrozen (transitionScale T ε)) • markerDerivative l (branchBasis i))) y := by
  let b : Target l m := WithLp.toLp 2 (background l R K γ i (center m i), (0 : CellQuadratic.MarkerTarget m))
  let M := (μ * etaFrozen (transitionScale T ε)) • markerDerivative l (branchBasis i)
  have h := (r • M).hasFDerivAt (x := y)
  have hA : HasFDerivAt (fun z : Vec3 => b + (r • M) z) (r • M) y :=
    HasFDerivAt.const_add (𝕜 := ℝ) b h
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards with z
  apply WithLp.ofLp_injective (p := 2)
  apply Prod.ext
  · change background l R K γ i (center m i) = background l R K γ i (center m i) + r •
      ((μ * etaFrozen (transitionScale T ε)) • (0 : CellQuadratic.ConeTarget l m))
    rw [smul_zero, smul_zero, add_zero]
  · change (μ * etaFrozen (transitionScale T ε) * r) • scalarBlocks (branchBasis i) z =
      0 + r • ((μ * etaFrozen (transitionScale T ε)) • scalarBlocks (branchBasis i) z)
    rw [zero_add, smul_smul, mul_comm r]


/-- The actual series agrees with the unmodified cell profile on a
neighborhood of every exterior stopping source, including boundary points. -/
theorem cellIterationLimit_eventuallyEq_V (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    {y : Vec3} (hy : y ∈ stoppingExterior R (lengthScale s m) (center m)) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    iterationLimit r (r * Λ) (center m) U₀ U₁ =ᶠ[𝓝 y] V l m R K γ T ε μ := by
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let S := closedBall (0 : Vec3) (2 * R)
  let C (i : Fin m) := {x | ‖replacementCoordinate r i x‖ ≤ 2 * R}
  let B (i : Fin m) := {x | ‖replacementCoordinate r i x‖ < 4 * R}
  have hr : 0 < r := (stopping_lengthBounds hm hR hchoice₁).1
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ : 0 < R := by linarith only [hR]
  have hK₀ : 0 < K := by linarith only [hK]
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hs, hα]
  have hγ₁ : γ < 1 / 2 := by dsimp only [γ]; linarith only [hα']
  have hCm (i : Fin m) : C i = iterationCellMap r (center m) i '' S := by
    ext x
    constructor
    · intro hx
      refine ⟨replacementCoordinate r i x, mem_closedBall_zero_iff.mpr hx, ?_⟩
      rw [iterationCellMap, replacementCoordinate, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul, add_sub_cancel]
    · rintro ⟨z, hz, rfl⟩
      change ‖replacementCoordinate r i (center m i + r • z)‖ ≤ 2 * R
      rw [replacementCoordinate_image hr i]
      exact mem_closedBall_zero_iff.mp hz
  have hBm (i : Fin m) : B i = iterationCellMap r (center m) i '' ball 0 (4 * R) := by
    ext x
    constructor
    · intro hx
      refine ⟨replacementCoordinate r i x, mem_ball_zero_iff.mpr hx, ?_⟩
      rw [iterationCellMap, replacementCoordinate, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul, add_sub_cancel]
    · rintro ⟨z, hz, rfl⟩
      change ‖replacementCoordinate r i (center m i + r • z)‖ < 4 * R
      rw [replacementCoordinate_image hr i]
      exact mem_ball_zero_iff.mp hz
  have hCB (i : Fin m) : C i ⊆ B i := by
    rw [hCm, hBm]
    exact image_mono (closedBall_subset_ball (by linarith only [hR]))
  have hyC : y ∉ ⋃ i, C i := fun hyC => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyC
    exact hy (mem_iUnion.mpr ⟨i, (hBm i) ▸ hCB i hi⟩)
  have hclosed : IsClosed (⋃ i, C i) := by
    apply isClosed_iUnion_of_finite
    intro i
    rw [hCm]
    exact ((isCompact_closedBall _ _).image (continuous_const.add
      (continuous_id.const_smul r))).isClosed
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  obtain ⟨hfirst, hsep⟩ := iteration_first_cells _ he hm hR hchoice₁
  have hsep' : Pairwise fun i j : Fin m => Disjoint (B i) (B j) := by
    intro i j hij
    rw [hBm, hBm]
    exact (hsep hij).mono (image_mono ball_subset_closedBall) (image_mono ball_subset_closedBall)
  have hinside (i : Fin m) : iterationCellMap r (center m) i '' S ⊆ S :=
    (image_mono (closedBall_subset_closedBall (by linarith only [hR]))).trans
      ((hfirst i).trans ((ball_subset_ball (by linarith only [hR] : (1 : ℝ) ≤ 2 * R)).trans
        ball_subset_closedBall))
  obtain ⟨_, _, hsupp⟩ := firstReplacement_at_iteration_scales l m hs hα hα' hm hR hK hT hε
    hS hφ hchoice₁ hchoice₂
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
  have hc : scale K m ≤ 1 / 2 := by
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hsq : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
    have hmul : 2 ≤ K * Real.sqrt m := by nlinarith only [hK, hsq]
    rw [scale]
    exact (inv_le_comm₀ (by positivity) (by linarith only [hmul])).2 (by simpa using hmul)
  have hglue := (firstReplacement_smooth l m hR₁ hK₀ hγ.le hT hε.le hr hc hφ hsep' hcollar).2
  filter_upwards [hclosed.isOpen_compl.eventually_mem hyC] with z hz
  have hz' : z ∉ ⋃ i, iterationCellMap r (center m) i '' S := by
    simpa only [hCm, mem_compl_iff] using hz
  exact (iterationLimit_eq_firstReplacement_off_cells (a := r * Λ) hr.ne' hinside
    (subset_closure.trans hsupp) hz').trans (hglue hz)


/-- The derivative at an actual stopping point, in the expanded form of
(word). The amplitude `Λ ^ k` multiplies the derivative of `V`, and the
remaining finite sum is the word's marker shift. -/
theorem hasFDerivAt_cellIterationLimit_stoppingWord (l m : ℕ) {s α R K T ε μ : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hα' : α < (1 - s) / 2)
    (hm : 2 ≤ m) (hR : 8 ≤ R) (hK : 8 ≤ K) (hT : 1 / 2 ≤ T) (hε : 0 < ε)
    (hS : 1 ≤ transitionScale T ε)
    (hφ : ∀ i : Fin m, Function.Injective (phi R i))
    (hchoice₁ : 40 * R * m * lengthScale s m ≤ 1)
    (hchoice₂ : 4 * K * transitionScale T ε * (4 * R) ^ (s / 2 + α) ≤ gradientScale s α m)
    {k : ℕ} (w : Fin k → Fin m) {y : Vec3}
    (hy : stoppingSource R (lengthScale s m) (center m) k y) :
    let r := lengthScale s m
    let Λ := gradientScale s α m
    let γ := s / 2 + α
    let U₀ := initialProfile l m R K γ
    let U₁ := firstReplacement l m R K γ T ε μ r Λ
    let U := iterationLimit r (r * Λ) (center m) U₀ U₁
    let M (i : Fin m) := (μ * etaFrozen (transitionScale T ε)) • markerDerivative l (branchBasis i)
    HasFDerivAt U (Λ ^ k • fderiv ℝ (V l m R K γ T ε μ) y +
      ∑ j : Fin k, Λ ^ (j : ℕ) • M (w j)) (iterationWordMap r (center m) w y) := by
  let _ : NormedSpace ℝ (Target l m) := inferInstance
  dsimp only
  let r := lengthScale s m
  let Λ := gradientScale s α m
  let γ := s / 2 + α
  let U₀ := initialProfile l m R K γ
  let U₁ := firstReplacement l m R K γ T ε μ r Λ
  let U := iterationLimit r (r * Λ) (center m) U₀ U₁
  let M (i : Fin m) := (μ * etaFrozen (transitionScale T ε)) • markerDerivative l (branchBasis i)
  have he : ‖(PiLp.single 2 (2 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 := by simp [PiLp.norm_single]
  have hr : 0 < r := (stopping_lengthBounds hm hR hchoice₁).1
  have hC := nested_cantor_properties _ he hm hR hchoice₁
  have hyC : y ∉ cantorNested R r (center m) := by
    intro h
    have hb := iteration_exterior_infDist_lower _ he hm hR hchoice₁ hy.1
    rw [infDist_zero_of_mem h] at hb
    exact (not_le_of_gt (mul_pos (by linarith only [hR]) hr)) hb
  have hU := contDiffOn_cellIterationLimit l m (μ := μ) hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂
  have hUy : DifferentiableAt ℝ U y :=
    (hU.contDiffAt (hC.2.1.isClosed.isOpen_compl.mem_nhds hyC)).differentiableAt (by simp)
  have hUV := cellIterationLimit_eventuallyEq_V l m (μ := μ) hs hα hα' hm hR hK hT hε hS hφ
    hchoice₁ hchoice₂ hy.1
  have hDy : HasFDerivAt U (fderiv ℝ (V l m R K γ T ε μ) y) y := by
    rw [← hUV.fderiv_eq (𝕜 := ℝ)]
    exact hUy.hasFDerivAt
  have hinside (i : Fin m) : iterationCellMap r (center m) i '' ball 0 (4 * R) ⊆
      ball 0 (4 * R) := (image_mono ball_subset_closedBall).trans
    (((iteration_first_cells _ he hm hR hchoice₁).1 i).trans (ball_subset_ball (by
      linarith only [hR])))
  have hcopy : ∀ i z, z ∈ ball (0 : Vec3) (4 * R) →
      U (iterationCellMap r (center m) i z) =
        affineCorrection l R K γ T ε μ r i z + (r * Λ) • U z :=
    cellIterationLimit_copy l m hs hα hα' hm hR hK hT hε hS hφ hchoice₁ hchoice₂
  exact hasFDerivAt_stoppingSource_of_copy (U := U) (Λ := Λ) (M := M) hr.ne' hinside hcopy
    (fun i z => hasFDerivAt_affineCorrection l R K γ T ε μ r i z) hDy w hy


end CellMap
end FatSingularSets
