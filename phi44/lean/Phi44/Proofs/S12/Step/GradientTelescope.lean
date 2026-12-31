module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.Cubic.FormIntegration

/-! Telescoping the response gradients, paper line 4377. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

variable {ι κ : Type} [Fintype κ] {μ : Measure (ι → ℝ)}

theorem gradient_telescope (G : ℕ → (ι → ℝ) → κ → ℂ)
    (hG : ∀ i x, MemLp (fun φ => G i φ x) 2 μ)
    (a d : ℕ) (u : ℕ → ℝ)
    (h : ∀ i < d, Real.sqrt
      (sqNormField μ (fun φ x => G (a + i + 1) φ x - G (a + i) φ x)).toReal ≤ u i) :
    Real.sqrt (sqNormField μ (fun φ x => G (a + d) φ x - G a φ x)).toReal ≤
      ∑ i ∈ Finset.range d, u i := by
  let V (i : ℕ) := (cubic_vector_memLp (hG i)).toLp (fun φ => WithLp.toLp 2 (G i φ))
  have hs (i j : ℕ) :
      Real.sqrt (sqNormField μ (fun φ x => G i φ x - G j φ x)).toReal = ‖V i - V j‖ := by
    have hmem (x : κ) : MemLp (fun φ => G i φ x - G j φ x) 2 μ := (hG i x).sub (hG j x)
    rw [← cubic_vector_norm_sq hmem, Real.sqrt_sq (norm_nonneg _)]
    congr 1
  simp_rw [hs] at h ⊢
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hsplit : V (a + (d + 1)) - V a =
        V (a + d + 1) - V (a + d) + (V (a + d) - V a) := by
      rw [← Nat.add_assoc]
      abel
    rw [hsplit, add_comm]
    exact (norm_add_le _ _).trans (add_le_add (ih fun i hi => h i (by omega)) (h d (Nat.lt_succ_self _)))

end Phi44.Proofs.S12Step
