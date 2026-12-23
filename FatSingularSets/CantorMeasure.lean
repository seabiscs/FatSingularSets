module

public import FatSingularSets.CantorCoding
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# The natural measure on the Cantor set

The coding measure and the ball estimate in Lemma 8.2.
-/

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FatSingularSets

/-- The probability law of independent uniform branch indices. -/
noncomputable def cantorWordMeasure (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (univ : Set (Fin m)))

instance (m : ℕ) [NeZero m] : IsProbabilityMeasure (cantorWordMeasure m) := by
  unfold cantorWordMeasure
  infer_instance

/-- A fixed prefix of length `k` has probability `m⁻¹ ^ k`. -/
theorem cantorWordMeasure_prefix {m k : ℕ} [NeZero m] (w : Fin k → Fin m) :
    cantorWordMeasure m {ω | ∀ j : Fin k, ω j = w j} = ((m : ℝ≥0∞)⁻¹) ^ k := by
  classical
  let t (j : ℕ) : Set (Fin m) := if hj : j < k then {w ⟨j, hj⟩} else univ
  have heq : {ω : ℕ → Fin m | ∀ j : Fin k, ω j = w j} =
      Set.pi (↑(Finset.range k)) t := by
    ext ω
    constructor
    · intro hω j hj
      have hj' : j < k := Finset.mem_range.mp hj
      simpa only [t, dite_eq_left hj', mem_singleton_iff] using hω ⟨j, hj'⟩
    · intro hω j
      have hj : (j : ℕ) ∈ (↑(Finset.range k) : Set ℕ) := Finset.mem_range.mpr j.isLt
      simpa only [t, dite_eq_left j.isLt, mem_singleton_iff] using hω j hj
  rw [heq, cantorWordMeasure, Measure.infinitePi_pi]
  · trans ∏ _j ∈ Finset.range k, (m : ℝ≥0∞)⁻¹
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [t, dite_eq_left (Finset.mem_range.mp hj), uniformOn_univ, Measure.count_singleton,
        Fintype.card_fin, one_div]
    · rw [Finset.prod_const, Finset.card_range]
  · intro j hj
    simpa only [t, dite_eq_left (Finset.mem_range.mp hj)] using
      measurableSet_singleton (w ⟨j, Finset.mem_range.mp hj⟩)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {m : ℕ} {r : ℝ} {center : Fin m → V}

private theorem radius_cylinder_bound (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 4)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2) {k : ℕ} {w : Fin k → Fin m}
    {x : V} (hx : x ∈ cantorCylinder r center w) :
    dist x (∑ j : Fin k, r ^ (j : ℕ) • center (w j)) ≤ r ^ k * (2 / 3) := by
  have hrlt : r < 1 := by linarith only [hr₁]
  apply (dist_cantor_cylinder_le hr hrlt hcenter hx).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr k)
  apply (div_le_iff₀ (by linarith only [hrlt])).mpr
  linarith only [hr₁]

/-- Separation at level one gives separation at each level, after accounting
for the tail of each code. -/
theorem cantorCylinder_separated_of_radii (hr : 0 < r) (hr₁ : r ≤ 1 / 4)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2)
    {D : ℝ} (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → (D + 4 / 3) * r < dist (center i) (center j))
    {k : ℕ} {w w' : Fin k → Fin m} (hw : w ≠ w')
    {x y : V} (hx : x ∈ cantorCylinder r center w) (hy : y ∈ cantorCylinder r center w') :
    D * r ^ k < dist x y := by
  classical
  obtain ⟨ω, hω, hx⟩ := hx
  obtain ⟨ω', hω', hy⟩ := hy
  let p (i : ℕ) := ω i ≠ ω' i
  have hex : ∃ i : ℕ, p i := by
    rcases Function.ne_iff.mp hw with ⟨j, hj⟩
    exact ⟨j, by simpa only [p, hω j, hω' j] using hj⟩
  let j := Nat.find hex
  have hj : ω j ≠ ω' j := Nat.find_spec hex
  have hjk : j < k := by
    rcases Function.ne_iff.mp hw with ⟨i, hi⟩
    exact (Nat.find_min' hex (m := i) (by simpa only [p, hω i, hω' i] using hi)).trans_lt i.isLt
  have hprefix (i : Fin j) : ω i = ω' i := not_ne_iff.mp (Nat.find_min hex i.isLt)
  let a := ∑ i : Fin j, r ^ (i : ℕ) • center (ω i)
  have heq : (∑ i : Fin j, r ^ (i : ℕ) • center (ω' i)) = a := by
    simp only [a, hprefix]
  have hrlt : r < 1 := by linarith only [hr₁]
  let X := cantorCode r center (fun i => ω (i + j))
  let Y := cantorCode r center (fun i => ω' (i + j))
  have hX : dist X (center (ω j)) ≤ r * (2 / 3) := by
    let u : Fin 1 → Fin m := fun _ => ω j
    have hXu : X ∈ cantorCylinder r center u :=
      ⟨fun i => ω (i + j), fun i => by fin_cases i; simp [u], rfl⟩
    simpa [u] using radius_cylinder_bound hr.le hr₁ hcenter hXu
  have hY : dist Y (center (ω' j)) ≤ r * (2 / 3) := by
    let u : Fin 1 → Fin m := fun _ => ω' j
    have hYu : Y ∈ cantorCylinder r center u :=
      ⟨fun i => ω' (i + j), fun i => by fin_cases i; simp [u], rfl⟩
    simpa [u] using radius_cylinder_bound hr.le hr₁ hcenter hYu
  have hXY : D * r < dist X Y := by
    have h₁ := dist_triangle (center (ω j)) X (center (ω' j))
    have h₂ := dist_triangle X Y (center (ω' j))
    rw [dist_comm (center (ω j)) X] at h₁
    linarith only [hsep (ω j) (ω' j) hj, h₁, h₂, hX, hY, hr]
  rw [← hx, ← hy, cantor_code_eq_prefix_add_tail hr.le hrlt hcenter ω j,
    cantor_code_eq_prefix_add_tail hr.le hrlt hcenter ω' j, heq]
  change D * r ^ k < dist (a + r ^ j • X) (a + r ^ j • Y)
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hr.le j), ← dist_eq_norm]
  calc
    D * r ^ k ≤ D * r ^ (j + 1) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hrlt.le (Nat.succ_le_of_lt hjk)) hD
    _ = r ^ j * (D * r) := by rw [pow_succ]; ring
    _ < r ^ j * dist X Y := mul_lt_mul_of_pos_left hXY (pow_pos hr j)



/-- The cylinder separation used in the Frostman estimate. -/
theorem cantorCylinder_separated (hr : 0 < r) (hr₁ : r ≤ 1 / 4)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → 4 * r ≤ dist (center i) (center j))
    {k : ℕ} {w w' : Fin k → Fin m} (hw : w ≠ w')
    {x y : V} (hx : x ∈ cantorCylinder r center w) (hy : y ∈ cantorCylinder r center w') :
    2 * r ^ k < dist x y :=
  cantorCylinder_separated_of_radii hr hr₁ hcenter (by norm_num)
    (fun i j hne => (show (2 + 4 / 3 : ℝ) * r < 4 * r by linarith only [hr]).trans_le
      (hsep i j hne)) hw hx hy

/-- Separated cylinders distinguish any two different sequences. -/
theorem cantorCode_injective (hr : 0 < r) (hr₁ : r ≤ 1 / 4)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → 4 * r ≤ dist (center i) (center j)) :
    Function.Injective (cantorCode r center) := by
  intro ω τ heq
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  let w : Fin (j + 1) → Fin m := fun i => ω i
  let v : Fin (j + 1) → Fin m := fun i => τ i
  have hwv : w ≠ v := fun h => hj (congrFun h ⟨j, Nat.lt_succ_self j⟩)
  have hdist := cantorCylinder_separated hr hr₁ hcenter hsep hwv
    (show cantorCode r center ω ∈ cantorCylinder r center w from ⟨ω, fun _ => rfl, rfl⟩)
    (show cantorCode r center τ ∈ cantorCylinder r center v from ⟨τ, fun _ => rfl, rfl⟩)
  rw [heq, dist_self] at hdist
  exact hdist.not_ge (mul_nonneg (by norm_num) (pow_nonneg hr.le _))

/-- The coded set is perfect and totally disconnected when it has at least two
branches and separated cylinders. -/
theorem perfect_totallyDisconnected_range_cantorCode (hm : 2 ≤ m)
    (hr : 0 < r) (hr₁ : r ≤ 1 / 4) (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → 4 * r ≤ dist (center i) (center j)) :
    Perfect (range (cantorCode r center)) ∧ IsTotallyDisconnected (range (cantorCode r center)) := by
  classical
  have hrlt : r < 1 := by linarith only [hr₁]
  have hinj := cantorCode_injective hr hr₁ hcenter hsep
  have hcont := continuous_cantor_code hr.le hrlt hcenter
  refine ⟨⟨(isCompact_range hcont).isClosed, ?_⟩, ?_⟩
  · rw [preperfect_iff_nhds]
    rintro x ⟨ω, rfl⟩ U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) hrlt
    have := Fin.nontrivial_iff_two_le.mpr hm
    obtain ⟨i, hi⟩ := exists_ne (ω k)
    let τ (j : ℕ) := if j = k then i else ω j
    have hne : τ ≠ ω := fun h => hi (by simpa only [τ, ite_eq_left rfl] using congrFun h k)
    let w : Fin k → Fin m := fun j => ω j
    have hτ : cantorCode r center τ ∈ cantorCylinder r center w :=
      ⟨τ, fun j => ite_eq_right j.isLt.ne, rfl⟩
    have hω : cantorCode r center ω ∈ cantorCylinder r center w := ⟨ω, fun _ => rfl, rfl⟩
    let a := ∑ j : Fin k, r ^ (j : ℕ) • center (w j)
    have hdist := dist_triangle (cantorCode r center τ) a (cantorCode r center ω)
    rw [dist_comm a (cantorCode r center ω)] at hdist
    refine ⟨cantorCode r center τ, ⟨hεU (mem_ball.mpr ?_), mem_range_self τ⟩, fun h => hne (hinj h)⟩
    linarith only [hdist, hk, radius_cylinder_bound hr.le hr₁ hcenter hτ,
      radius_cylinder_bound hr.le hr₁ hcenter hω, pow_nonneg hr.le k]
  · exact (hcont.isClosedEmbedding hinj).isEmbedding.isTotallyDisconnected_range.mpr inferInstance

variable [MeasurableSpace V] [BorelSpace V]

/-- The pushforward of the independent, uniform branch law to the coded Cantor set. -/
noncomputable def cantorMeasure [NeZero m] (r : ℝ) (center : Fin m → V) : Measure V :=
  (cantorWordMeasure m).map (cantorCode r center)

/-- The coding measure is a probability measure. -/
theorem cantorMeasure_isProbabilityMeasure [NeZero m] (hr : 0 ≤ r) (hr₁ : r < 1)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2) : IsProbabilityMeasure (cantorMeasure r center) := by
  constructor
  rw [cantorMeasure, Measure.map_apply (continuous_cantor_code hr hr₁ hcenter).measurable
    MeasurableSet.univ]
  simp

/-- The coding measure is carried by the range of the coding map. -/
theorem cantorMeasure_compl [NeZero m] (hr : 0 ≤ r) (hr₁ : r < 1)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2) :
    cantorMeasure r center (range (cantorCode r center))ᶜ = 0 := by
  rw [cantorMeasure, Measure.map_apply (continuous_cantor_code hr hr₁ hcenter).measurable
    (isCompact_range_cantor_code hr hr₁ hcenter).isClosed.measurableSet.compl]
  simp

/-- The precise mass of an open ball in the Frostman bound of Lemma 8.2. -/
theorem cantorMeasure_ball_le [NeZero m] (hr : 0 < r) (hr₁ : r ≤ 1 / 4)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → 4 * r ≤ dist (center i) (center j))
    {s : ℝ} (hs : 0 < s) (hscale : (m : ℝ≥0∞) * ENNReal.ofReal r ^ s = 1)
    (x : V) {ρ : ℝ} (hρ : 0 < ρ) :
    cantorMeasure r center (ball x ρ) ≤ ENNReal.ofReal r ^ (-s) * ENNReal.ofReal ρ ^ s := by
  have hrlt : r < 1 := by linarith only [hr₁]
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hmtop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hmass : ENNReal.ofReal r ^ s = (m : ℝ≥0∞)⁻¹ := by
    calc
      _ = (m : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * ENNReal.ofReal r ^ s) :=
        (ENNReal.inv_mul_cancel_left hm0 hmtop).symm
      _ = _ := by rw [hscale, mul_one]
  rw [ENNReal.rpow_neg, hmass, inv_inv]
  by_cases h : r ≤ ρ
  · have := cantorMeasure_isProbabilityMeasure hr.le hrlt hcenter
    calc
      _ ≤ 1 := prob_le_one
      _ = (m : ℝ≥0∞) * ENNReal.ofReal r ^ s := hscale.symm
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hs.le)
  · have hρ' : ρ < r := lt_of_not_ge h
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one hρ (hρ'.trans hrlt).le hr hrlt
    rw [cantorMeasure, Measure.map_apply (continuous_cantor_code hr.le hrlt hcenter).measurable
      measurableSet_ball]
    rcases (cantorCode r center ⁻¹' ball x ρ).eq_empty_or_nonempty with hempty | ⟨ω, hω⟩
    · simp [hempty]
    have hsubset : cantorCode r center ⁻¹' ball x ρ ⊆
        {τ : ℕ → Fin m | ∀ j : Fin k, τ j = ω j} := by
      intro τ hτ
      let w : Fin k → Fin m := fun j => τ j
      let w' : Fin k → Fin m := fun j => ω j
      have hw : w = w' := by
        by_contra hne
        have hdist := cantorCylinder_separated hr hr₁ hcenter hsep hne
          (show cantorCode r center τ ∈ cantorCylinder r center w from ⟨τ, fun _ => rfl, rfl⟩)
          (show cantorCode r center ω ∈ cantorCylinder r center w' from ⟨ω, fun _ => rfl, rfl⟩)
        have hdist' := dist_triangle (cantorCode r center τ) x (cantorCode r center ω)
        rw [dist_comm x (cantorCode r center ω)] at hdist'
        linarith only [hdist, hdist', mem_ball.mp hτ, mem_ball.mp hω, hk']
      exact fun j => congrFun hw j
    calc
      _ ≤ cantorWordMeasure m {τ : ℕ → Fin m | ∀ j : Fin k, τ j = ω j} :=
        measure_mono hsubset
      _ = ((m : ℝ≥0∞)⁻¹) ^ k := cantorWordMeasure_prefix _
      _ = (m : ℝ≥0∞) * ENNReal.ofReal (r ^ (k + 1)) ^ s := by
        rw [ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast (ENNReal.ofReal r) (k + 1),
          ← ENNReal.rpow_mul, mul_comm (↑(k + 1) : ℝ) s, ENNReal.rpow_mul_natCast, hmass,
          pow_succ, mul_comm (((m : ℝ≥0∞)⁻¹) ^ k), ← mul_assoc,
          ENNReal.mul_inv_cancel hm0 hmtop, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk.le) hs.le)


/-- The centers from (centres), with `e` the unit vector along the line of centers. -/
noncomputable def iterationCenter (e : V) (m : ℕ) (i : Fin m) : V :=
  (((i : ℕ) + 1 : ℝ) / (2 * m)) • e

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_iterationCenter_le (e : V) (he : ‖e‖ = 1) (i : Fin m) :
    ‖iterationCenter e m i‖ ≤ 1 / 2 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt i.isLt)
  have hn : ((i : ℕ) : ℝ) + 1 ≤ m := by
    exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  rw [iterationCenter, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hn])

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] in
theorem dist_iterationCenter_ge (e : V) (he : ‖e‖ = 1) {i j : Fin m} (hne : i ≠ j) :
    1 / (2 * m : ℝ) ≤ dist (iterationCenter e m i) (iterationCenter e m j) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt i.isLt)
  have hij : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
  have hnum : 1 ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : ((i : ℕ) : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith only [h'])]
      linarith only [h']
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith only [h'])]
      linarith only [h']
  rw [dist_eq_norm, iterationCenter, iterationCenter, ← sub_smul, norm_smul,
    he, mul_one, Real.norm_eq_abs, ← sub_div, add_sub_add_right_eq_sub,
    abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private theorem iteration_length_bounds {m : ℕ} {s R : ℝ} (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    0 < lengthScale s m ∧ lengthScale s m ≤ 1 / 4 ∧
      4 * lengthScale s m ≤ 1 / (2 * m : ℝ) := by
  let r := lengthScale s m
  have hmnat : 0 < m := by omega
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hmnat
  have hr : 0 < r := Real.rpow_pos_of_pos hm0 _
  have hmul : 8 * m * r ≤ 1 := by
    have hc : 8 ≤ 40 * R := by linarith only [hR]
    calc
      _ = 8 * ((m : ℝ) * r) := by ring
      _ ≤ (40 * R) * ((m : ℝ) * r) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hm0.le hr.le)
      _ ≤ 1 := by simpa only [← mul_assoc] using hchoice
  have hr₁ : r ≤ 1 / 4 := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hb := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 8 * r by positivity)
    linarith only [hmul, hb]
  refine ⟨hr, hr₁, (le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith only [hmul]

/-- The probability measure of Lemma 8.2 on the series-defined Cantor set
using the manuscript's centers and choice of scale. -/
theorem exists_iteration_cantor_probability (e : V) (he : ‖e‖ = 1)
    {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    ∃ μ : Measure V, IsProbabilityMeasure μ ∧
      μ (range (cantorCode (lengthScale s m) (iterationCenter e m)))ᶜ = 0 ∧
      ∀ (x : V) (ρ : ℝ), 0 < ρ →
        μ (ball x ρ) ≤ ENNReal.ofReal (lengthScale s m) ^ (-s) * ENNReal.ofReal ρ ^ s := by
  let r := lengthScale s m
  obtain ⟨hr, hr₁, hrad⟩ := iteration_length_bounds hm hR hchoice
  have hrlt : r < 1 := by linarith only [hr₁]
  have hsep (i j : Fin m) (hne : i ≠ j) :
      4 * r ≤ dist (iterationCenter e m i) (iterationCenter e m j) :=
    hrad.trans (dist_iterationCenter_ge e he hne)
  have hscale : (m : ℝ≥0∞) * ENNReal.ofReal r ^ s = 1 := by
    have hscale' : (m : ℝ) * r ^ s = 1 := (iteration_scales hs hα hm).1
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hr.le hs.le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m), hscale', ENNReal.ofReal_one]
  have : NeZero m := ⟨by omega⟩
  let hcenter := norm_iterationCenter_le (m := m) e he
  exact ⟨cantorMeasure r (iterationCenter e m),
    cantorMeasure_isProbabilityMeasure hr.le hrlt hcenter,
    cantorMeasure_compl hr.le hrlt hcenter,
    fun x ρ hρ => cantorMeasure_ball_le hr hr₁ hcenter hsep hs hscale x hρ⟩


/-- The nested-ball definition (cantor) with word lengths indexed from one. -/
def cantorNested (R r : ℝ) (center : Fin m → V) : Set V :=
  ⋂ k : ℕ, ⋃ w : Fin (k + 1) → Fin m,
    closedBall (∑ j : Fin (k + 1), r ^ (j : ℕ) • center (w j)) (4 * R * r ^ (k + 1))


omit [MeasurableSpace V] [BorelSpace V] in
/-- Each cylinder is the image of the coded set under its word contraction. -/
theorem cantorCylinder_eq_image (hr : 0 ≤ r) (hr₁ : r < 1)
    (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2) {k : ℕ} (w : Fin k → Fin m) :
    cantorCylinder r center w =
      (fun y => (∑ j : Fin k, r ^ (j : ℕ) • center (w j)) + r ^ k • y) ''
        range (cantorCode r center) := by
  ext x
  constructor
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨cantorCode r center (fun j => ω (j + k)), mem_range_self _, ?_⟩
    rw [cantor_code_eq_prefix_add_tail hr hr₁ hcenter ω k]
    simp only [hω]
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    let ω (j : ℕ) := if hj : j < k then w ⟨j, hj⟩ else τ (j - k)
    have hω (j : Fin k) : ω j = w j := dite_eq_left j.isLt
    have htail (j : ℕ) : ω (j + k) = τ j := by simp [ω, show ¬ j + k < k by omega]
    refine ⟨ω, hω, ?_⟩
    rw [cantor_code_eq_prefix_add_tail hr hr₁ hcenter ω k]
    simp only [hω, htail]

omit [MeasurableSpace V] [BorelSpace V] in
theorem cantorNested_eq_range [NeZero m] (hr : 0 < r) (hr₁ : r ≤ 1 / 4) {R : ℝ}
    (hR : 8 ≤ R) (hcenter : ∀ i, ‖center i‖ ≤ 1 / 2) :
    cantorNested R r center = range (cantorCode r center) := by
  classical
  have hrlt : r < 1 := by linarith only [hr₁]
  have hrad : (2 / 3 : ℝ) ≤ 4 * R := by linarith only [hR]
  ext x
  constructor
  · intro hx
    rw [← (isCompact_range_cantor_code hr.le hrlt hcenter).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hc : 0 < 4 * R + (2 / 3 : ℝ) := by linarith only [hR]
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hc) hrlt
    have hk' : r ^ (k + 1) < ε / (4 * R + 2 / 3) :=
      (pow_le_pow_of_le_one hr.le hrlt.le (by omega : k ≤ k + 1)).trans_lt hk
    obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
    let ω (j : ℕ) := if hj : j < k + 1 then w ⟨j, hj⟩ else (0 : Fin m)
    have hω : cantorCode r center ω ∈ cantorCylinder r center w :=
      ⟨ω, fun j => dite_eq_left j.isLt, rfl⟩
    let a := ∑ j : Fin (k + 1), r ^ (j : ℕ) • center (w j)
    refine ⟨cantorCode r center ω, mem_range_self ω, ?_⟩
    have hdist₁ : dist x a ≤ 4 * R * r ^ (k + 1) := mem_closedBall.mp hw
    have hdist₂ := radius_cylinder_bound hr.le hr₁ hcenter hω
    have htriangle := dist_triangle x a (cantorCode r center ω)
    rw [dist_comm a (cantorCode r center ω)] at htriangle
    have hk'' := (lt_div_iff₀ hc).mp hk'
    linarith only [hdist₁, hdist₂, htriangle, hk'']
  · rintro ⟨ω, rfl⟩
    apply mem_iInter.mpr
    intro k
    let w : Fin (k + 1) → Fin m := fun j => ω j
    refine mem_iUnion.mpr ⟨w, mem_closedBall.mpr ?_⟩
    have hω : cantorCode r center ω ∈ cantorCylinder r center w := ⟨ω, fun _ => rfl, rfl⟩
    exact (radius_cylinder_bound hr.le hr₁ hcenter hω).trans
      (by rw [mul_comm (4 * R)]; exact mul_le_mul_of_nonneg_left hrad (pow_nonneg hr.le _))


omit [MeasurableSpace V] [BorelSpace V] in
/-- The equality and radius bound of (pieces) for the centers and scales in the paper. -/
theorem iteration_cantor_pieces (e : V) (he : ‖e‖ = 1) {s R : ℝ} (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1)
    {k : ℕ} (w : Fin k → Fin m) :
    let r := lengthScale s m
    let center := iterationCenter e m
    let a := ∑ j : Fin k, r ^ (j : ℕ) • center (w j)
    let C := cantorNested R r center
    let Cw := (fun y => a + r ^ k • y) '' C
    Cw = C ∩ closedBall a (4 * R * r ^ k) ∧ Cw ⊆ closedBall a (2 * r ^ k / 3) := by
  dsimp only
  let r := lengthScale s m
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let center := iterationCenter e m
  let a := ∑ j : Fin k, r ^ (j : ℕ) • center (w j)
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hr, hr', _⟩ := iteration_length_bounds hm hR hchoice
  have hrlt : r < 1 := by linarith only [hr']
  have hcenter := norm_iterationCenter_le (m := m) e he
  rw [cantorNested_eq_range hr hr' hR hcenter, ← cantorCylinder_eq_image hr.le hrlt hcenter w]
  have hsep (i j : Fin m) (hne : i ≠ j) : (8 * R + 4 / 3) * r < dist (center i) (center j) := by
    refine lt_of_lt_of_le ?_ (dist_iterationCenter_ge e he hne)
    apply (lt_div_iff₀ (by positivity)).mpr
    have hlt : 8 * R + (4 / 3 : ℝ) < 20 * R := by linarith only [hR]
    calc
      _ = (8 * R + 4 / 3) * (r * (2 * (m : ℝ))) := by ring
      _ < (20 * R) * (r * (2 * (m : ℝ))) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 40 * R * m * r := by ring
      _ ≤ 1 := hchoice
  have hradius (x : V) (hx : x ∈ cantorCylinder r center w) :
      dist x a ≤ r ^ k * (2 / 3) := radius_cylinder_bound hr.le hr' hcenter hx
  refine ⟨?_, fun x hx => mem_closedBall.mpr (by
    linarith only [hradius x hx])⟩
  ext x
  constructor
  · intro hx
    refine ⟨?_, mem_closedBall.mpr ?_⟩
    · obtain ⟨ω, _, hω⟩ := hx
      exact ⟨ω, hω⟩
    · have hrad := mul_le_mul_of_nonneg_right
        (show (2 / 3 : ℝ) ≤ 4 * R by linarith only [hR]) (pow_nonneg hr.le k)
      linarith only [hradius x hx, hrad]
  · rintro ⟨⟨ω, rfl⟩, hx⟩
    let v : Fin k → Fin m := fun j => ω j
    have hxv : cantorCode r center ω ∈ cantorCylinder r center v := ⟨ω, fun _ => rfl, rfl⟩
    by_cases hwv : v = w
    · exact hwv ▸ hxv
    · exfalso
      let τ (j : ℕ) := if hj : j < k then w ⟨j, hj⟩ else (0 : Fin m)
      let y := cantorCode r center τ
      have hy : y ∈ cantorCylinder r center w := ⟨τ, fun j => dite_eq_left j.isLt, rfl⟩
      have hdist := cantorCylinder_separated_of_radii hr hr' hcenter
        (show 0 ≤ 8 * R by linarith only [hR]) hsep hwv hxv hy
      have htrian := dist_triangle (cantorCode r center ω) a y
      rw [dist_comm a y] at htrian
      have hcomp := mul_le_mul_of_nonneg_right
        (show 4 * R + (2 / 3 : ℝ) ≤ 8 * R by linarith only [hR]) (pow_nonneg hr.le k)
      linarith only [hdist, htrian, mem_closedBall.mp hx, hradius y hy, hcomp]

/-- Lemma 8.2 for the nested-ball set of (cantor). -/
theorem exists_nested_cantor_probability (e : V) (he : ‖e‖ = 1)
    {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    ∃ μ : Measure V, IsProbabilityMeasure μ ∧
      μ (cantorNested R (lengthScale s m) (iterationCenter e m))ᶜ = 0 ∧
      ∀ (x : V) (ρ : ℝ), 0 < ρ →
        μ (ball x ρ) ≤ ENNReal.ofReal (lengthScale s m ^ (-s) * ρ ^ s) := by
  obtain ⟨hr, hr', _⟩ := iteration_length_bounds hm hR hchoice
  have : NeZero m := ⟨by omega⟩
  rw [cantorNested_eq_range hr hr' hR (norm_iterationCenter_le e he)]
  obtain ⟨μ, hμ, hμcompl, hμball⟩ :=
    exists_iteration_cantor_probability e he hs hα hm hR hchoice
  refine ⟨μ, hμ, hμcompl, fun x ρ hρ => ?_⟩
  simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_rpow_of_pos hρ] using hμball x ρ hρ


/-- The three-dimensional Hausdorff size estimate for the actual nested-ball Cantor set. -/
theorem hausdorff_measure_nested_cantor_pos_finite (e : V) (he : ‖e‖ = 1)
    {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    0 < μH[s] (cantorNested R (lengthScale s m) (iterationCenter e m)) ∧
      μH[s] (cantorNested R (lengthScale s m) (iterationCenter e m)) < ⊤ := by
  let r := lengthScale s m
  let C := cantorNested R r (iterationCenter e m)
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hr, hr', _⟩ := iteration_length_bounds hm hR hchoice
  have hc : C = range (cantorCode r (iterationCenter e m)) :=
    cantorNested_eq_range hr hr' hR (norm_iterationCenter_le e he)
  have hrlt : r < 1 := by linarith only [hr']
  have hC : IsCompact C := hc ▸ isCompact_range_cantor_code hr.le hrlt (norm_iterationCenter_le e he)
  obtain ⟨μ, hμ, hμcompl, hμball⟩ :=
    exists_nested_cantor_probability e he hs hα hm hR hchoice
  have hmass : μ C = 1 := (prob_compl_eq_zero_iff hC.isClosed.measurableSet).mp hμcompl
  have hp : 1 ≤ r ^ (-s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hrlt.le (neg_nonpos.mpr hs.le)
  have hfat := hausdorff_measure_lower_bound μ hs hp
    (by
      intro x ρ hρ
      rw [ENNReal.ofReal_rpow_of_pos hρ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      exact hμball x ρ hρ) C
  have htop : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le (by norm_num)
  refine ⟨(ENNReal.div_pos (by simp [hmass]) (ENNReal.mul_ne_top htop ENNReal.ofReal_ne_top)).trans_le hfat, ?_⟩
  change μH[s] C < ⊤
  rw [hc]
  exact (hausdorff_measure_iteration_cantor_le hs hα hm hR hchoice
    (norm_iterationCenter_le e he)).trans_lt <|
      lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top)


omit [MeasurableSpace V] [BorelSpace V] in
/-- The nested-ball set has the Cantor topology and lies on the prescribed
line inside the unit ball. -/
theorem nested_cantor_properties (e : V) (he : ‖e‖ = 1)
    {s R : ℝ} (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    let C := cantorNested R (lengthScale s m) (iterationCenter e m)
    C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
      C ⊆ ball (0 : V) 1 ∧ C ⊆ range (fun t : ℝ => t • e) := by
  let r := lengthScale s m
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hr, hr', hrad⟩ := iteration_length_bounds hm hR hchoice
  let hcenter := norm_iterationCenter_le (m := m) e he
  have hsep (i j : Fin m) (hne : i ≠ j) :
      4 * r ≤ dist (iterationCenter e m i) (iterationCenter e m j) :=
    hrad.trans (dist_iterationCenter_ge e he hne)
  have hrlt : r < 1 := by linarith only [hr']
  have hc := cantorNested_eq_range hr hr' hR hcenter
  dsimp only
  rw [hc]
  obtain ⟨hp, htd⟩ := perfect_totallyDisconnected_range_cantorCode hm hr hr' hcenter hsep
  refine ⟨⟨_, mem_range_self (fun _ => 0)⟩, isCompact_range_cantor_code hr.le hrlt hcenter,
    hp, htd, ?_, ?_⟩
  · rintro x ⟨ω, rfl⟩
    let w : Fin 0 → Fin m := Fin.elim0
    have hω : cantorCode r (iterationCenter e m) ω ∈ cantorCylinder r (iterationCenter e m) w :=
      ⟨ω, fun j => j.elim0, rfl⟩
    have hsmall : dist (cantorCode r (iterationCenter e m) ω) 0 ≤ 2 / 3 := by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul] using
        radius_cylinder_bound hr.le hr' hcenter hω
    exact mem_ball.mpr (hsmall.trans_lt (by norm_num))
  · rintro x ⟨ω, rfl⟩
    let a (i : Fin m) : ℝ := ((i : ℕ) + 1 : ℝ) / (2 * m)
    have ha (i : Fin m) : ‖a i‖ ≤ 1 / 2 := by
      simpa only [iterationCenter, smul_eq_mul, mul_one, a] using
        norm_iterationCenter_le (1 : ℝ) (by norm_num) i
    have hsum : Summable fun j : ℕ => r ^ j * a (ω j) := by
      apply ((summable_geometric_of_lt_one hr.le hrlt).mul_right (1 / 2)).of_norm_bounded
      intro j
      rw [norm_mul, Real.norm_eq_abs (r ^ j), abs_of_nonneg (pow_nonneg hr.le j)]
      exact mul_le_mul_of_nonneg_left (ha (ω j)) (pow_nonneg hr.le j)
    refine ⟨∑' j : ℕ, r ^ j * a (ω j), ?_⟩
    change (∑' j : ℕ, r ^ j * a (ω j)) • e = cantorCode r (iterationCenter e m) ω
    rw [← hsum.tsum_smul_const e, cantorCode]
    exact tsum_congr fun j => (smul_smul (r ^ j) (a (ω j)) e).symm


/-- The series construction has Hausdorff dimension `s`. -/
theorem dimH_nested_cantor (e : V) (he : ‖e‖ = 1)
    {s α R : ℝ} (hs : 0 < s) (hα : α < (1 - s) / 2) (hm : 2 ≤ m)
    (hR : 8 ≤ R) (hchoice : 40 * R * m * lengthScale s m ≤ 1) :
    dimH (cantorNested R (lengthScale s m) (iterationCenter e m)) = ENNReal.ofReal s := by
  obtain ⟨hl, hu⟩ := hausdorff_measure_nested_cantor_pos_finite e he hs hα hm hR hchoice
  let d : ℝ≥0 := ⟨s, hs.le⟩
  change _ = ENNReal.ofReal (d : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top (d := d) hl.ne' hu.ne

end FatSingularSets
