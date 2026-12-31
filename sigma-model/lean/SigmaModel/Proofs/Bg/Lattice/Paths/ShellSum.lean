module

public import SigmaModel.Proofs.Bg.Lattice.Paths.Counting
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# TorusShellSum

The radial sum used in the tail estimate at L4044–L4048.

-/

public section

open scoped ENNReal

namespace SigmaModel.Bg

theorem TorusShellSum.proof : TorusShellSum.Stmt := by
  intro t w o φ hφ hs
  have hs4 : Summable (fun r : ℕ => (4 * ((r : ℝ) + 1)) * φ r) := by
    simpa [mul_assoc] using hs.mul_left 4
  let fiber := Equiv.sigmaFiberEquiv fun x : Site t w => siteDist o x
  have key : (∑' x : Site t w, ENNReal.ofReal (φ (siteDist o x))) ≤
      ∑' r : ℕ, ENNReal.ofReal ((4 * ((r : ℝ) + 1)) * φ r) := by
    rw [← fiber.tsum_eq, ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun r => ?_
    obtain ⟨hfin, hcard⟩ := (TorusPathCounting.proof t w).2 o r
    have hdist (x : {x : Site t w // siteDist o x = r}) : siteDist o (fiber ⟨r, x⟩) = r :=
      x.property
    simp only [hdist]
    rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENNReal.ofReal_mul (by positivity)]
    gcongr
    calc
      ((Nat.card {x : Site t w // siteDist o x = r} : ℕ∞) : ℝ≥0∞) =
          ENNReal.ofReal (Nat.card {x : Site t w // siteDist o x = r}) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
  have hR : (∑' r : ℕ, ENNReal.ofReal ((4 * ((r : ℝ) + 1)) * φ r)) =
      ENNReal.ofReal (4 * ∑' r : ℕ, ((r : ℝ) + 1) * φ r) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (by positivity) (hφ r)) hs4,
      ← tsum_mul_left]
    simp only [mul_assoc]
  have hsum : Summable (fun x : Site t w => φ (siteDist o x)) := by
    have := ENNReal.summable_toReal (ne_top_of_le_ne_top (hR ▸ ENNReal.ofReal_ne_top) key)
    simpa [ENNReal.toReal_ofReal, hφ] using this
  refine ⟨hsum, ?_⟩
  rw [hR, ← ENNReal.ofReal_tsum_of_nonneg (fun x => hφ _) hsum] at key
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (tsum_nonneg fun r => mul_nonneg (by positivity) (hφ r)))).1 key

end SigmaModel.Bg
