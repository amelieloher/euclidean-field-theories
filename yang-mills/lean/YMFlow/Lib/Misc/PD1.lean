module

public import YMFlow.Lib.Misc.Misc16

/-!
# YMFlow.Lib.Misc.PD1

`coeff_two_one`, a coefficient bound with two
anchors gives one with the first anchor and the decay `e^{-c|x-x'|/2}` between the anchors. Moved unchanged except
for the namespace from `YMFlow.M2.Proofs.CriticalField.LZ.Lm`; `ptDiam_anchor_le` is
the library's (`YMFlow.Lib.Misc.Misc16`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ}

/-- A coefficient bound with two anchors gives one with the first anchor and the decay between the anchors. -/
theorem coeff_two_one {G : Field ℤ (Lie N) → ℝ} {B₀ : Field ℤ (Lie N)} {x x' : Pt ℤ} {n : ℕ} {c C : ℝ}
    (hc : 0 ≤ c) (h : M2.CoeffBound G B₀ ![x, x'] n c C) :
    M2.CoeffBound G B₀ ![x] n (c / 2) (C * Real.exp (-(c / 2 * pdist x x'))) := by
  refine ⟨h.1, fun fs Ys => ?_⟩
  have h2 := h.2 fs Ys
  set D2 : ℝ := ((M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1) : ℕ) : ℝ)
  set D1 : ℝ := ((M2.ptDiam (Fin.append ![x] fun i => (fs i).1) : ℕ) : ℝ)
  have hle1 : D1 ≤ D2 := by simp only [D1, D2]; exact_mod_cast ptDiam_anchor_le x x' (fun i => (fs i).1)
  have hle2 : (pdist x x' : ℝ) ≤ D2 := by
    have : pdist x x' ≤ M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1) := by
      have e0 : Fin.append ![x, x'] (fun i => (fs i).1) (Fin.castAdd n (0 : Fin 2)) = x := by
        rw [Fin.append_left]; rfl
      have e1 : Fin.append ![x, x'] (fun i => (fs i).1) (Fin.castAdd n (1 : Fin 2)) = x' := by
        rw [Fin.append_left]; rfl
      have := Finset.le_sup (f := fun st : Fin (2 + n) × Fin (2 + n) =>
        pdist (Fin.append ![x, x'] (fun i => (fs i).1) st.1) (Fin.append ![x, x'] (fun i => (fs i).1) st.2))
        (Finset.mem_univ (Fin.castAdd n (0 : Fin 2), Fin.castAdd n (1 : Fin 2)))
      simp only [e0, e1] at this
      exact this
    simp only [D2]
    exact_mod_cast this
  have he : Real.exp (-(c * D2)) ≤ Real.exp (-(c / 2 * pdist x x')) * Real.exp (-(c / 2 * D1)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  rcases le_or_gt 0 (C * ∏ i, ‖Ys i‖) with hP | hP
  · calc |dirDeriv G B₀ fs Ys| ≤ C * Real.exp (-(c * D2)) * ∏ i, ‖Ys i‖ := h2
      _ = (C * ∏ i, ‖Ys i‖) * Real.exp (-(c * D2)) := by ring
      _ ≤ (C * ∏ i, ‖Ys i‖) * (Real.exp (-(c / 2 * pdist x x')) * Real.exp (-(c / 2 * D1))) :=
          mul_le_mul_of_nonneg_left he hP
      _ = _ := by ring
  · exfalso
    have : C * Real.exp (-(c * D2)) * ∏ i, ‖Ys i‖ < 0 := by
      have := mul_neg_of_neg_of_pos hP (Real.exp_pos (-(c * D2)))
      linarith [show C * Real.exp (-(c * D2)) * ∏ i, ‖Ys i‖ = C * (∏ i, ‖Ys i‖) * Real.exp (-(c * D2)) by ring]
    linarith [abs_nonneg (dirDeriv G B₀ fs Ys)]

end YMFlow.Lib.Misc
