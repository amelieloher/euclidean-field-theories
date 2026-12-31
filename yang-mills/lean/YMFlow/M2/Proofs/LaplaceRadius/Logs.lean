module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M1.Defs.Gauge

/-!
# The logarithms and the chart at a small radius

With `LogRadius N c₁` (Statement 2.8): for `|V| ≤ r < c₁`, `log V` has norm at most `(π/2)|V| ≤ 2r`
and is the only logarithm of norm at most `2r < c₁` (`log(exp X) = X` for `|X| < c₁`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceRadius

variable {N : ℕ}

theorem log_unique {c₁ : ℝ} (hlog : LogRadius N c₁) {r : ℝ} (hr : 0 < r) (hrc : 2 * r < c₁)
    (V : SU N) (hV : absSU V ≤ r) : ∃! X : Lie N, ‖X‖ ≤ 2 * r ∧ expSU X = V := by
  have hVc : absSU V < c₁ := by linarith
  obtain ⟨-, hexp, hnorm⟩ := hlog.2.2.1 V hVc
  have ha : 0 ≤ absSU V := Real.sqrt_nonneg _
  refine ⟨logSU V, ⟨?_, hexp⟩, fun Y hY => ?_⟩
  · refine hnorm.trans ?_
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    nlinarith
  · have h1 := hlog.2.2.2.1 Y (by linarith [hY.1])
    rw [← h1, hY.2]

/-- The first three clauses of x.laplaceradius at a radius `ε₀ ≤ c₁/4`, `ε₀ < H.r/2`. -/
theorem chart_clauses {c₁ : ℝ} (hlog : LogRadius N c₁) (H : HaarChart N) {ε₀ : ℝ} (h0 : 0 < ε₀)
    (h1 : ε₀ ≤ c₁ / 4) (h2 : ε₀ ≤ H.r / 4) :
    (∀ V : SU N, absSU V ≤ ε₀ → ∃! X : Lie N, ‖X‖ ≤ 2 * ε₀ ∧ expSU X = V) ∧
      LaplaceRadius.Chart N ε₀ := by
  have hc₁ : 0 < c₁ := hlog.1
  refine ⟨fun V hV => log_unique hlog h0 (by linarith) V hV, ⟨H, by linarith [H.r_pos]⟩,
    fun r hr hrε V hV => log_unique hlog hr (by linarith) V hV⟩

end YMFlow.M2.Proofs.LaplaceRadius
