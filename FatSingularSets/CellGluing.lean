module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-!
# Smooth gluing for the first replacements

The proof of Lemma 6.2 uses outer open cells and smaller closed cells.
On the difference between the two cells the replacement agrees with the
exterior profile.
-/

open Filter Metric Set
open scoped Topology

namespace FatSingularSets

variable {ι E F : Type*}

/-- Replace a profile on a family of pairwise disjoint open cells. -/
noncomputable def replaceOnCells (U : ι → Set E) (V : E → F) (W : ι → E → F) (x : E) : F :=
  open Classical in
  if h : ∃ i, x ∈ U i then W (Classical.choose h) x else V x

theorem replaceOnCells_of_mem {U : ι → Set E} {V : E → F} {W : ι → E → F}
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) {i : ι} {x : E} (hx : x ∈ U i) :
    replaceOnCells U V W x = W i x := by
  classical
  have he : ∃ j, x ∈ U j := ⟨i, hx⟩
  rw [replaceOnCells, dite_eq_left he]
  have hi : Classical.choose he = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hU hn) (Classical.choose_spec he) hx
  rw [hi]

theorem replaceOnCells_of_notMem {U : ι → Set E} {V : E → F} {W : ι → E → F}
    {x : E} (hx : x ∉ ⋃ i, U i) : replaceOnCells U V W x = V x := by
  classical
  rw [replaceOnCells, dite_eq_right]
  simpa only [Set.mem_iUnion] using hx

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness across the collar and exact agreement outside the smaller cells. -/
theorem contDiff_replaceOnCells {n : WithTop ℕ∞} {U K : ι → Set E} {V : E → F}
    {W : ι → E → F} (hU : ∀ i, IsOpen (U i)) (hK : IsClosed (⋃ i, K i))
    (hKU : ∀ i, K i ⊆ U i) (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hV : ContDiffOn ℝ n V (⋃ i, K i)ᶜ) (hW : ∀ i, ContDiffOn ℝ n (W i) (U i))
    (hmatch : ∀ i, EqOn (W i) V (U i \ K i)) :
    ContDiff ℝ n (replaceOnCells U V W) ∧ EqOn (replaceOnCells U V W) V (⋃ i, K i)ᶜ := by
  have heq : EqOn (replaceOnCells U V W) V (⋃ i, K i)ᶜ := by
    intro x hx
    by_cases h : x ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      rw [replaceOnCells_of_mem hdisj hi]
      exact hmatch i ⟨hi, fun hxi => hx (mem_iUnion_of_mem i hxi)⟩
    · exact replaceOnCells_of_notMem h
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, heq⟩
  by_cases hx : x ∈ ⋃ i, K i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hu := (hW i).congr fun _ hxU => replaceOnCells_of_mem (V := V) hdisj hxU
    exact hu.contDiffAt ((hU i).mem_nhds (hKU i hi))
  · exact (hV.congr heq).contDiffAt (hK.isOpen_compl.mem_nhds hx)

end FatSingularSets
