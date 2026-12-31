module

public import SigmaModel.Defs.Stiff.Input

/-!
# Weakening the history bounds for ClockConditional (P2:L2440–2463)
-/

public section

namespace SigmaModel.Stiff

/-- The history control persists under a larger prefactor and smaller decay rates. -/
theorem ConditionalData.HistoryControl.mono {g : Compact.Grid} {d : ℕ}
    {D : ConditionalData g d} {C c v C' c' v' : ℝ} (h : D.HistoryControl C c v)
    (hC : 0 ≤ C') (hCC : C ≤ C') (hc : c' ≤ c) (hv : v' ≤ v) (hb : 0 ≤ D.b) :
    D.HistoryControl C' c' v' := by
  have bound (l : ℕ) :
      C * Real.exp (-c * D.b - v * l) ≤ C' * Real.exp (-c' * D.b - v' * l) := by
    refine (mul_le_mul_of_nonneg_right hCC (Real.exp_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
    exact sub_le_sub
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) hb)
      (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
  obtain ⟨hm, hs, hp, hr, hj⟩ := h
  refine ⟨hm, hs, hp, hr, fun r hR m I u hI hu => ?_⟩
  obtain ⟨hsize, hagree⟩ := hj r hR m I u hI hu
  exact ⟨hsize.trans (bound _), fun r' hR' i l hl =>
    (hagree r' hR' i l hl).trans (bound l)⟩

/-- Change only the history constants of an admissible conditional input. -/
theorem ConditionalData.Input.mono_history {g : Compact.Grid} {d : ℕ}
    {D : ConditionalData g d} {c B a csp M' p Cc ac C₀ c₀ v₀ C₁ c₁ v₁ : ℝ}
    {M Ader : ℕ → ℝ} {j : ℕ}
    (h : D.Input c B a csp M' p Cc ac C₀ c₀ v₀ M Ader j)
    (hC : 0 ≤ C₁) (hCC : C₀ ≤ C₁) (hc : c₁ ≤ c₀) (hv : v₁ ≤ v₀) (hb : 0 ≤ D.b) :
    D.Input c B a csp M' p Cc ac C₁ c₁ v₁ M Ader j := by
  obtain ⟨hg, hφ, ht, hprec, hquad, hreg, hstrength, hcentre, hhist⟩ := h
  exact ⟨hg, hφ, ht, hprec, hquad, hreg, hstrength, hcentre, hhist.mono hC hCC hc hv hb⟩

end SigmaModel.Stiff
