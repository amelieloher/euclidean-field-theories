module

public import KPZ.Defs.WeakExpansion

/-! Monotonicity of coefficient bounds and the real quadratic remainder. -/

open Set MeasureTheory
open scoped ENNReal

namespace KPZ

public theorem expansionCoefficients_mono {k : ℕ} {C D θ ρ d L : ℝ} {a b : ℕ → ℝ}
    (hC : 0 ≤ C) (hCD : C ≤ D) (hρθ : ρ ≤ θ)
    (hd : d ∈ Ioc (0 : ℝ) 1) (hL : 1 ≤ L)
    (h : ExpansionCoefficients (fun x => ‖x‖ₑ) k C θ d L a b) :
    ExpansionCoefficients (fun x => ‖x‖ₑ) k D ρ d L a b := by
  intro j hj
  obtain ⟨hb, hc⟩ := h j hj
  exact ⟨hb.trans (ENNReal.ofReal_le_ofReal hCD), hc.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul hCD (add_le_add (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hρθ)
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hρθ)))
      (add_nonneg (Real.rpow_nonneg hd.1.le _) (Real.rpow_nonneg (zero_le_one.trans hL) _))
      (hC.trans hCD)))⟩

public theorem abs_quadratic_remainder {C u X : ℝ} {A : ℕ → ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (h : KPZ.ExpansionError (fun x : ℝ => ‖x‖ₑ) 2 C u X A) :
    |X - (A 0 + A 1 * u + A 2 * u ^ 2)| ≤ C * u ^ 3 := by
  have e : 0 ≤ C * u ^ 3 := by positivity
  rw [← Real.norm_eq_abs]
  have h' : ‖X - (A 0 + A 1 * u + A 2 * u ^ 2)‖ₑ ≤ ENNReal.ofReal (C * u ^ 3) := by
    have e2 : KPZ.expansionPolynomial 2 u A = A 0 + A 1 * u + A 2 * u ^ 2 := by
      simp [KPZ.expansionPolynomial, Finset.sum_range_succ]; ring
    have := h
    unfold KPZ.ExpansionError at this
    rwa [e2] at this
  exact (ENNReal.ofReal_le_ofReal_iff e).mp (by rw [ofReal_norm]; exact h')

end KPZ
