module

public import SigmaModel.Defs.Step.FormalStep
public import SigmaModel.Proofs.Drift.FiniteSide.PolyCoefficients

/-! # Entrywise readout of weighted coefficient distances (L7071–L7073). -/

public section

namespace SigmaModel.CountTransfer

/-- Every entry of an edge kernel difference is controlled by its exponential budget. -/
theorem edge_entry_le {F H : EdgeCoef} {a C : ℝ}
    (ha : 0 ≤ a) (h : F.DistLe H a C) (z : Lattice) (i j : Fin 2) :
    |F z i j - H z i j| ≤ C := by
  have hsum := h {z}
  simp only [Finset.sum_singleton] at hsum
  have h₁ : |F z i j - H z i j| ≤ ∑ μ, ∑ ν, |F z μ ν - H z μ ν| :=
    (Finset.single_le_sum (fun ν _ => abs_nonneg (F z i ν - H z i ν))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun μ _ => Finset.sum_nonneg fun ν _ =>
        abs_nonneg (F z μ ν - H z μ ν)) (Finset.mem_univ i))
  have hex : 1 ≤ Real.exp (a * euclNorm z) := Real.one_le_exp
    (mul_nonneg ha (Real.sqrt_nonneg _))
  exact h₁.trans ((le_mul_of_one_le_left (Finset.sum_nonneg fun μ _ =>
    Finset.sum_nonneg fun ν _ => abs_nonneg _) hex).trans hsum)

/-- The coefficient budget bounds each entry, including when its affine subtraction vanishes. -/
theorem poly_entry_le {F : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (hF : CoefBound F σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (r : Fin p.2 → Site 0 0 × Site 0 0) : |F p.1 p.2 r| ≤ C := by
  obtain ⟨hσ, hs⟩ := hF p hp
  have h := hs {r}
  simp only [Finset.sum_singleton] at h
  have hw (d : Site 0 0) : 1 ≤ polyWeight (σ p.1 p.2) d := by
    unfold polyWeight
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm d)]))
      (Real.one_le_exp (by positivity))
  have hprod : 1 ≤ ∏ i, polyWeight (σ p.1 p.2) (r i).1 *
      polyWeight (σ p.1 p.2) (r i).2 := by
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin p.2)))
      (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (fun i _ => one_le_mul_of_one_le_of_one_le (hw (r i).1) (hw (r i).2))
  exact (le_mul_of_one_le_right (abs_nonneg _) (hprod.trans
    (le_add_of_nonneg_right (by split_ifs <;> positivity)))).trans h

end SigmaModel.CountTransfer


