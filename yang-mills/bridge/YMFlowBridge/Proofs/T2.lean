import YMFlowBridge.Statements.Params
import YMFlowBridge.Statements.Group
import Fraction

/-!
# Proof of T2

Apply `YM.HS.cheap_ratio` with tolerance `8 * Real.sqrt ε` to obtain
the requested coefficient for every positive `ε`.
-/

namespace Bridge.T2

theorem proof (n : ℕ) (h0a : T0a.Stmt) : T2.Stmt n := by
  intro p ε hε
  have ht : 0 < 8 * Real.sqrt ε := mul_pos (by norm_num) (Real.sqrt_pos.2 hε)
  have hcoeff : (8 * Real.sqrt ε) ^ 2 / 64 = ε := by
    rw [mul_pow, Real.sq_sqrt hε.le]
    ring
  simpa only [hcoeff] using YM.HS.cheap_ratio p (h0a n) ht

end Bridge.T2
