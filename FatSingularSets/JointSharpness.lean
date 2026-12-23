module

public import FatSingularSets.AllDimensionsConstruction
public import FatSingularSets.NoLebesguePoints
public import FatSingularSets.BallPoincare

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace FatSingularSets

/-- Theorem 1.1 and the sharpness assertions for the very same witnesses.
The target and ellipticity bounds hold before varying the source dimension. -/
theorem exists_fat_singular_minimizer_with_sharpness :
  ∀ (s α : ℝ), 0 < s → s < 1 → 0 < α → α < (1 - s) / 2 →
  ∃ (N : ℕ) (ν L c d₀ : ℝ), 0 < N ∧ 0 < ν ∧ ν ≤ L ∧ 1 ≤ c ∧ 0 < d₀ ∧ d₀ < 1 ∧
    1 / (1 - s) ≤ N ∧ 1 / (1 - s) ≤ L / ν ∧
    ∀ (n : ℕ) (hn : 3 ≤ n),
      ∃ (F : GradientMatrix N n → ℝ) (C : Set (Euclidean 3))
        (u : Euclidean n → Euclidean N)
        (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N) (M : ℝ≥0),
        let Ω := ball (0 : Euclidean n) 2
        let S := Ω ∩ firstThree hn ⁻¹' C
        let d := (n : ℝ) - 3 + s
        IsUniformlyConvexIntegrand ν L F ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
        C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsTotallyDisconnected C ∧
        C ⊆ ball (0 : Euclidean 3) 1 ∧
        (∃ (a b : Euclidean 3), b ≠ 0 ∧ C ⊆ range (fun t : ℝ => a + t • b)) ∧
        HolderOnWith M (Real.toNNReal (1 - α)) u (closedBall 0 2) ∧
        IsUniqueDirichletMinimizer F Ω u G ∧
        singularSet Ω G = S ∧ 0 < μH[d] S ∧ μH[d] S < ⊤ ∧
        dimH S = ENNReal.ofReal d ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) u (Ω \ S) ∧ (∀ x ∈ S, ¬ DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Ω, let r := infDist (firstThree hn x) C
          0 < r → r ≤ d₀ →
          1 / (c * r ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
          ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c / r ^ α) ∧
        (∀ q : ℝ, 1 ≤ q → (MemW2p (ENNReal.ofReal q) Ω u ↔ q < (3 - s) / (1 + α))) ∧
        (∀ x ∈ S, ∀ θ D : ℝ, 1 - α < θ → 0 ≤ D →
          ¬ ∀ᶠ y in 𝓝 x, dist (u y) (u x) ≤ D * dist y x ^ θ) ∧
        (∀ x ∈ S, ∀ A : GradientMatrix N n,
          Tendsto (fun r : ℝ => ⨍ y in ball x r, ‖gradientMatrix (G y) - A‖ ∂volume)
            (𝓝[>] (0 : ℝ)) atTop) := by
  intro s α hs hs₁ hα hα'
  obtain ⟨N, ν, L, c, d₀, hN, hν, hνL, hc, hd₀, hd₀₁, hNq, hLq, hex⟩ :=
    exists_quantitative_fat_singular_minimizer s α hs hs₁ hα hα'
  refine ⟨N, ν, L, c, d₀, hN, hν, hνL, hc, hd₀, hd₀₁, hNq, hLq, fun n hn => ?_⟩
  obtain ⟨F, C, u, G, M, hF, hF₀, hDF₀, hC₀, hC, hperf, hdisc, hCb, hline, hH, hmin,
    hsing, hpos, hfinite, hdim, hu, hnd, hpow, hq, hopt, hcball, hcaxis, A, hA, hAnull, hApos, hAgeom⟩ := hex n hn
  let Ω := ball (0 : Euclidean n) 2
  let S := Ω ∩ firstThree hn ⁻¹' C
  have hnull : volume S = 0 := by
    apply volume_eq_zero_of_dimH_lt
    rw [hdim, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (show 0 < n by omega))).mpr
      (by linarith only [hs₁])
  have hopen : IsOpen (Ω \ S) := by
    have heq : Ω \ S = Ω \ (firstThree hn ⁻¹' C) := by
      ext x
      change (x ∈ Ω ∧ ¬ (x ∈ Ω ∧ x ∈ firstThree hn ⁻¹' C)) ↔
        (x ∈ Ω ∧ x ∉ firstThree hn ⁻¹' C)
      tauto
    rw [heq]
    exact isOpen_ball.sdiff (hC.isClosed.preimage (lipschitzWith_firstThree hn).continuous)
  have hdiv (x : Euclidean n) (hx : x ∈ S) (B : GradientMatrix N n) :
      Tendsto (fun r : ℝ => ⨍ y in ball x r, ‖gradientMatrix (G y) - B‖ ∂volume)
        (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_average_norm_sub_weakGradient_cantorCylinder hn isOpen_ball hC.isClosed hmin.1
      hnull (hu.of_le (by simp)) hα (zero_lt_one.trans_le hc) hd₀
      (fun y hy h₀ h₁ => (hpow y hy h₀ h₁).1) hx B
  refine ⟨F, C, u, G, M, hF, hF₀, hDF₀, hC₀, hC, hperf, hdisc, hCb, hline, hH, hmin,
    hsing, hpos, hfinite, hdim, hu, hnd, hpow, ?_, hopt, hdiv⟩
  intro q hq₁
  refine ⟨fun hW => ?_, hq q hq₁⟩
  have hb (x : Euclidean n) (hx : x ∈ Ω) (h0 : 0 < infDist (firstThree hn x) C)
      (h1 : infDist (firstThree hn x) C ≤ d₀) :
      1 / (c * infDist (firstThree hn x) C ^ α) ≤ ‖gradientMatrix (fderiv ℝ u x)‖ ∧
      ‖gradientMatrix (fderiv ℝ u x)‖ ≤ c * infDist (firstThree hn x) C ^ (-α) := by
    rw [Real.rpow_neg (infDist_nonneg), ← div_eq_mul_inv]
    exact hpow x hx h0 h1
  exact (sharp_exponent_matrix_of_cantor_cylinder_memW2p hn hcball hcaxis hs hc hα hd₀ hd₀₁.le hq₁
    hA hAnull hApos hAgeom hopen hnull (hu.of_le (by simp)) hW hb).1

end FatSingularSets
