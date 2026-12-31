module

public import SigmaModel.Statements.Model.FreeInverse

/-!
# FreeAverage

The normalized bump weights of L328 and L763 preserve constants on every
nonempty period, as used in the free prediction at L778–L795.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem rawWeight_sum_pos (φ : ℝ → ℝ) (hφ : IsBump φ) (L : ℕ) (hL : 8 ≤ L) :
    0 < ∑ k, rawWeight φ L k := by
  let m : Fin L := ⟨L / 2, by omega⟩
  have hlower : (L : ℝ) - 1 ≤ 2 * (m.val : ℝ) := by
    have h : L ≤ 2 * m.val + 1 := by dsimp [m]; omega
    have hr : (L : ℝ) ≤ 2 * (m.val : ℝ) + 1 := by exact_mod_cast h
    linarith
  have hupper : 2 * (m.val : ℝ) ≤ L := by
    exact_mod_cast (show 2 * m.val ≤ L by dsimp [m]; omega)
  have hLreal : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hm : |((m.val : ℝ) - ((L : ℝ) - 1) / 2) / L| ≤ 0.1 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hφ.nonneg _) (hφ.nonneg _))
    ⟨(m, m), Finset.mem_univ _, mul_pos (hφ.pos _ hm) (hφ.pos _ hm)⟩

theorem FreeAverage.proof : FreeAverage.Stmt := by
  classical
  intro φ hφ L _ hL
  have hden := rawWeight_sum_pos φ hφ L hL
  have hsum : ∑ k, obsWeight φ L k = 1 := by
    simp only [obsWeight, ← Finset.sum_div, div_self hden.ne']
  refine ⟨fun k => div_nonneg (mul_nonneg (hφ.nonneg _) (hφ.nonneg _)) hden.le, hsum, ?_⟩
  intro w _
  funext Y
  simp only [Matrix.mulVec, dotProduct, mul_one, obsMatrix]
  rw [Finset.sum_comm]
  simpa using hsum

end SigmaModel
