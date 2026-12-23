module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Closedness of the marked gradient image

The closure argument in Lemma 6.8 uses the continuous readback of position
and blow-up of the unmarked gradient at the excluded set.
-/

open Filter Set
open scoped Topology

namespace FatSingularSets

/-- A continuous readback of position and blow-up at the excluded points
imply that the marked image is closed. -/
theorem isClosed_image_of_readback_and_blowup {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SequentialSpace Y] [T2Space Y]
    {C : Set X} {f : X → Y} {readback : Y → X} {magnitude : Y → ℝ}
    (hf : ContinuousOn f Cᶜ) (hread : Continuous readback)
    (hleft : ∀ x ∈ Cᶜ, readback (f x) = x)
    (hmag : Continuous magnitude)
    (hblow : ∀ x ∈ C, Tendsto (magnitude ∘ f) (𝓝[Cᶜ] x) atTop) :
    IsClosed (f '' Cᶜ) := by
  apply IsSeqClosed.isClosed
  intro z y hz hzy
  choose x hx hfx using hz
  have hxlim : Tendsto x atTop (𝓝 (readback y)) :=
    (hread.continuousAt.tendsto.comp hzy).congr (fun k => by
      change readback (z k) = x k
      rw [← hfx k, hleft _ (hx k)])
  have hxwithin : Tendsto x atTop (𝓝[Cᶜ] (readback y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall hx⟩
  have hy : readback y ∈ Cᶜ := by
    intro hyC
    have htop : Tendsto (magnitude ∘ z) atTop atTop :=
      ((hblow _ hyC).comp hxwithin).congr (fun k => by
        change magnitude (f (x k)) = magnitude (z k)
        rw [hfx k])
    exact not_tendsto_atTop_of_tendsto_nhds (hmag.continuousAt.tendsto.comp hzy) htop
  have hf_lim : Tendsto z atTop (𝓝 (f (readback y))) :=
    ((hf _ hy).tendsto.comp hxwithin).congr hfx
  exact ⟨readback y, hy, tendsto_nhds_unique hf_lim hzy⟩

end FatSingularSets
