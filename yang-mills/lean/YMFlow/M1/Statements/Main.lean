module

public import YMFlow.Statements.TheoremM1

/-!
# Statement 9.7 of the working note for M1 (Theorem M1), and its relation to `CoreTheoremM1`

`MainM1.Stmt N η K` is Statement 9.7 (s:main, note:2102-2109) for one `N`, one `η` and one construction
`K` with tolerance `ε = min{1/4, η/6}`: if `N ≥ 2` and `0 < η < 1`, there is `β̄` such that every
infinite-volume limit `μ` along multiples of `L₂ = L₀bⁿ` with parameter `β ≥ β̄` has
`ξ(μ) ≥ exp((1-η) 12π²β/(11N²))` in `[0, ∞]`.

`MainM1.core_iff` (proved): `CoreTheoremM1` holds if and only if Statement 9.7 holds for every `N`, `η`
and construction. The note's hypothesis `N ≥ 2` is not in `CoreTheoremM1`, but every construction
carries it (`Construction.two_le_N`), so it is redundant there.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow

namespace MainM1

/-- Statement 9.7 (s:main) for `N`, `η` and a construction with tolerance `min{1/4, η/6}`. -/
def Stmt (N : ℕ) (η : ℝ) (K : Construction N (min (1 / 4) (η / 6))) : Prop :=
  2 ≤ N → 0 < η → η < 1 → ∃ βbar : ℝ, ∀ β : ℝ, βbar ≤ β →
    ∀ μ : MeasureTheory.ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β (K.sideM1 β) μ →
      ENNReal.ofReal (Real.exp ((1 - η) * (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2)) * β)) ≤
        correlationLength μ

/-- The exponent of the note is the Core's `(1-η)·oneLoopExponent`. -/
theorem exponent_eq (N : ℕ) (η β : ℝ) :
    (1 - η) * (12 * Real.pi ^ 2 / (11 * (N : ℝ) ^ 2)) * β = (1 - η) * oneLoopExponent N β := by
  unfold oneLoopExponent
  ring

/-- `CoreTheoremM1` implies Statement 9.7 for every `N`, `η` and construction. -/
theorem of_core (h : CoreTheoremM1) (N : ℕ) (η : ℝ) (K : Construction N (min (1 / 4) (η / 6))) :
    Stmt N η K := by
  intro _ h0 h1
  obtain ⟨βbar, hb⟩ := h N η h0 h1 K
  refine ⟨βbar, fun β hβ μ hμ => ?_⟩
  rw [exponent_eq]
  exact hb β hβ μ hμ

/-- Statement 9.7 is the body of `CoreTheoremM1` for this `N`, `η` and construction: its hypothesis
`N ≥ 2` holds for every construction (`Construction.two_le_N`). -/
theorem stmt_iff_core (N : ℕ) (η : ℝ) (K : Construction N (min (1 / 4) (η / 6))) :
    Stmt N η K ↔ (0 < η → η < 1 → ∃ βbar : ℝ, ∀ β : ℝ, βbar ≤ β →
      ∀ μ : MeasureTheory.ProbabilityMeasure (Field ℤ (SU N)),
        IsInfiniteVolumeLimit N β (K.sideM1 β) μ →
          ENNReal.ofReal (Real.exp ((1 - η) * oneLoopExponent N β)) ≤ correlationLength μ) := by
  simp only [Stmt, exponent_eq]
  exact ⟨fun h => h K.two_le_N, fun h _ => h⟩

/-- `CoreTheoremM1` is equivalent to Statement 9.7 for every `N`, `η` and construction. -/
theorem core_iff : CoreTheoremM1 ↔ ∀ (N : ℕ) (η : ℝ) (K : Construction N (min (1 / 4) (η / 6))),
    Stmt N η K := by
  refine ⟨of_core, fun h N η h0 h1 K => ?_⟩
  exact (stmt_iff_core N η K).mp (h N η K) h0 h1

end MainM1

end YMFlow
