module

public import FatSingularSets.ConeComparison

@[expose] public section

open Filter
open scoped Topology

namespace FatSingularSets.ConeComparison

/-- The order constraint alone forces divergence as γ tends to 1/2 from below. -/
theorem tendsto_order_of_isModelOrder {ι : Type*} {l : Filter ι}
    {γ : ι → ℝ} {a : ι → ℕ} (hγ : Tendsto γ l (𝓝[<] (1 / 2)))
    (ha : ∀ᶠ i in l, IsModelOrder (γ i) (a i)) : Tendsto a l atTop := by
  obtain ⟨hlim, hleft⟩ := tendsto_nhdsWithin_iff.mp hγ
  have hc : Tendsto (fun i => 1 - 2 * γ i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · convert (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.const_mul 2) using 2
      norm_num
    · filter_upwards [hleft] with i hi
      change γ i < 1 / 2 at hi
      change 0 < 1 - 2 * γ i
      linarith
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono' l ?_ (tendsto_inv_nhdsGT_zero.comp hc)
  filter_upwards [ha, hleft] with i hi h
  change γ i < 1 / 2 at h
  change (1 - 2 * γ i)⁻¹ ≤ (a i : ℝ)
  rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - 2 * γ i), mul_comm]
  exact hi.2.2

/-- In particular, the smallest admissible even order in §3 tends to infinity. -/
theorem tendsto_modelOrder_atTop :
    Tendsto (fun γ : ℝ => if h : γ < 1 / 2 then modelOrder γ h else 0)
      (𝓝[<] (1 / 2)) atTop := by
  apply tendsto_order_of_isModelOrder (γ := id) tendsto_id
  filter_upwards [self_mem_nhdsWithin] with γ h
  change γ < 1 / 2 at h
  simp only [h, ↓reduceDIte]
  exact modelOrder_spec γ h

end FatSingularSets.ConeComparison
