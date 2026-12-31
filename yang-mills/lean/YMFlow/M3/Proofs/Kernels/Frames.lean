module

public import YMFlow.Lib.Resolvent.PK1

/-!
# l.kernels, helper: kernels given by frame coefficients and their products

A kernel `frameK f = ofFrame (Σ_{n≤2} tⁿ f_n)` has the coefficients
`(frameK f)^{[n]}(s,s') = Σ_{k≤n} (kU(x,y)^k/k!) A^k f_{n-k}(s,s')` (`A = ad_X`, `x`, `y` the positions). The coefficient
`n` of the product of two such kernels is, for each middle site, `Σ_k (kU(x,z)^k/k!)A^k` times the coefficient `n - k`
of `exp(w t A) Fr Gr` with the area `w = kU(x,y) + kU(y,z) - kU(x,z)` (B:93, (e.area)).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Kernels

open YMFlow

variable {N : ℕ}

/-! ## Taylor coefficients of the transports -/

/-! ## Frame coefficients -/

section Frame

variable {S S' S'' : Type}

end Frame

/-! ## Products -/

section Product

variable {S S' S'' : Type}

theorem wA_eq (x y z : Dir → ℝ) :
    Lib.Resolvent.wA x y z = (1 / 2) * ((x 0 - y 0) * (y 1 - z 1) - (x 1 - y 1) * (y 0 - z 0)) := by
  simp only [Lib.Resolvent.wA, Lib.Misc.kU]
  ring

end Product

/-! ## Summability and the product theorem -/

section MulThm

variable {S S' S'' : Type}

end MulThm

section MulThm2

variable {S S' S'' : Type}

end MulThm2

end YMFlow.M3.Proofs.Kernels
