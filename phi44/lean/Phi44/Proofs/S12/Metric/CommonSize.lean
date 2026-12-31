module

public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S8b.Shoot.Admissible

/-!
# Admissibility at the common size of the chain

The tuned window gives `0 < g_j ≤ 2g`. Thus the size at level `j`
can be increased to the common size `K √(2g)`, retaining the
particular mass and precision in clause (i).
-/

open Filter MeasureTheory Finset Real

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Increasing the admissible size in clause (i) preserves its
specified reference parameters. -/
public theorem metric_admBase_size_mono {K : AdmConstants} {m : ℕ} {a e ν t : ℝ}
    {H : TorusField N → ℝ} (ha : 0 ≤ a) (hae : a ≤ e)
    (h : AdmBase K b m N a H ν t) : AdmBase K b m N e H ν t := by
  obtain ⟨hν, ht, h2, h4, h5⟩ := h
  have hn {k : ℕ} (xs : Fin k → TorusSite N) : 0 ≤ env K.ϱ' 1 xs := by
    simp only [env, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => exp_nonneg _
  have hng {k : ℕ} (xs : Fin k → TorusSite N) (φ : TorusField N) : 0 ≤ envGrowth K.ϱ' 1 xs φ := by
    simp only [envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  exact ⟨hν, ht, fun x y => (h2 x y).trans (mul_le_mul_of_nonneg_right hae (hn _)),
    fun xs => (h4 xs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hae 2) (sq_nonneg _)) (hn _)),
    fun φ xs => (h5 φ xs).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hae 3) (hng _ _))⟩

end Phi44.Proofs
