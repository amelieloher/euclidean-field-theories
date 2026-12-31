module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The block average on plane waves (Step 1 of the proof of Proposition 7.1), part of Proposition 7.1
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Step 1 of the proof of Proposition 7.1** (paper lines 641–643), cited by `p.capacity` (line 1058, with `b` in place of
`ℓ_m`) and by Section 8 (lines 1708, 3069). Stated as a part of `p.reference` because later proofs cite it on their own.

Paper: *Since `b` is odd, the block of a site `y` at level `m` is centred at `s y` (`s = ℓ_m`). A geometric sum in each
coordinate, and the count of `s⁴` sites in a block, give for the plane waves `T^m e^{ip_k·x} = s f_k(q) e^{iq·y}`.*

Form of the Lean statement: for every odd block side `s` (`s = ℓ_m` or `s = b`) and every side `N`, with `q = 2πj/N`
(`torusMomentum j`) and `p_k = (q + 2πk)/s`, the phase `p_k·x` on the torus of side `s N` is
`2π ∑_c (j_c + N k_c) x_c / (s N)`, well defined modulo `2π`. The adjoint formula `T^m* e^{iq·y} = s⁻³ ∑_k f_k e^{ip_k·x}` of
line 643 follows from this one by duality. -/
def GaussianReference.planeWave.Stmt : Prop :=
  ∀ (s : ℕ) [NeZero s], Odd s → ∀ (N : ℕ) [NeZero N] (j : TorusSite N) (k : Fin 4 → Fin s) (y : TorusSite N),
    ∑ x : TorusSite (s * N), (blockAvg s N y x : ℂ) *
        Complex.exp ((2 * Real.pi * (∑ c, (((j c).val + N * (k c : ℕ)) * (x c).val : ℕ) : ℝ) / (s * N) : ℝ) *
          Complex.I) =
      ((s : ℝ) * aliasF s (torusMomentum j) k : ℂ) * Complex.exp (wavePhase j y * Complex.I)

end Phi44
