module

public import FatSingularSets.AllDimensionsConstruction
public import FatSingularSets.DimensionSupremum
public import FatSingularSets.LocalMinimality

@[expose] public section

/-! The dimension realizations and supremum argument of Corollary 1.2. -/

open Filter Metric Set
open scoped ENNReal NNReal

namespace FatSingularSets

/-- Dimensions realized by the local minimizers in Corollary 1.2. -/
def localSingularDimensions (n : ℕ) : Set ℝ≥0∞ :=
  {d | ∃ (N : ℕ) (Ω : Set (Euclidean n)) (ν L : ℝ) (F : GradientMatrix N n → ℝ)
    (u : Euclidean n → Euclidean N) (G : Euclidean n → Euclidean n →L[ℝ] Euclidean N),
    0 < N ∧ IsOpen Ω ∧ IsUniformlyConvexIntegrand ν L F ∧ IsLocalMinimizer F Ω u G ∧
    d = dimH (singularSet Ω G)}

/-- Every dimension in the open interval `(n-3,n-2)` is realized in the
exact class of the corollary. -/
theorem mem_localSingularDimensions_of_realization {n : ℕ} (hn : 3 ≤ n)
    {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    ENNReal.ofReal ((n : ℝ) - 3 + s) ∈ localSingularDimensions n := by
  let α := (1 - s) / 4
  have hα : 0 < α := by dsimp [α]; linarith only [hs₁]
  have hα' : α < (1 - s) / 2 := by dsimp [α]; linarith only [hs₁]
  obtain ⟨N, ν, L, c, d₀, hN, _, _, _, _, _, hex⟩ :=
    exists_fat_singular_minimizer_sufficient_range s α hs hs₁ hα hα'
  obtain ⟨F, C, u, G, M, hF, hF₀, hDF₀, _, _, _, _, _, _, _, hmin, hsing, _, _, hdim, _⟩ :=
    hex n hn
  refine ⟨N, ball 0 2, ν, L, F, u, G, hN, isOpen_ball, hF,
    IsUniqueDirichletMinimizer.isLocalMinimizer hF hF₀ hDF₀ isOpen_ball hmin, ?_⟩
  rw [hsing]
  exact hdim.symm

/-- In particular the supremum is at least `n-2`. -/
theorem le_sSup_localSingularDimensions {n : ℕ} (hn : 3 ≤ n) :
    ENNReal.ofReal ((n : ℝ) - 2) ≤ sSup (localSingularDimensions n) := by
  let b : ℝ≥0∞ := ((n - 3 : ℕ) : ℝ≥0∞)
  have heq : ENNReal.ofReal ((n : ℝ) - 2) = b + 1 := by
    have h₁ : (n : ℝ) - 2 = ((n - 3 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hn, Nat.cast_ofNat]; ring
    rw [h₁, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [heq, ← csSup_Ioo (zero_lt_one : (0 : ℝ≥0∞) < 1),
    ENNReal.add_sSup (nonempty_Ioo.mpr zero_lt_one)]
  apply iSup₂_le
  intro t ht
  have ht_top : t ≠ ⊤ := (ht.2.trans ENNReal.one_lt_top).ne
  have hs : 0 < t.toReal := ENNReal.toReal_pos ht.1.ne' ht_top
  have hs₁ : t.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ht_top ENNReal.one_ne_top).2 ht.2
  have h : ENNReal.ofReal ((n : ℝ) - 3 + t.toReal) = b + t := by
    rw [show (n : ℝ) - 3 = ((n - 3 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_ofNat],
      ENNReal.ofReal_add (Nat.cast_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal ht_top]
  rw [← h]
  exact le_sSup (mem_localSingularDimensions_of_realization hn hs hs₁)

/-- The general strict upper bound is the remaining hypothesis of the
supremum and nonattainment conclusion. -/
theorem localSingularDimensions_supremum_of_strict {n : ℕ} (hn : 3 ≤ n)
    (hstrict : ∀ d ∈ localSingularDimensions n, d < ENNReal.ofReal ((n : ℝ) - 2)) :
    sSup (localSingularDimensions n) = ENNReal.ofReal ((n : ℝ) - 2) ∧
      ENNReal.ofReal ((n : ℝ) - 2) ∉ localSingularDimensions n :=
  ⟨le_antisymm (sSup_le fun d hd => (hstrict d hd).le) (le_sSup_localSingularDimensions hn),
    fun hh => (hstrict _ hh).false⟩

end FatSingularSets
