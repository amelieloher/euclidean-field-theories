module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The symbol of the reference covariance (`e.alias`, paper line 600), part of Proposition 7.1
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **`e.alias`** (paper lines 594–605, proved in Step 1 of the proof of Proposition 7.1, lines 641–652), stated as a part of
`p.reference` because it is cited on its own (lines 645, 1667, 1989, 2614, …).

Paper: *Let `q` be a momentum of the torus at level `m`, let `p_k = (q + 2πk)/ℓ_m` for `k ∈ {0, …, ℓ_m - 1}⁴`, let
`f_k(q) = ∏_j sin(ℓ_m p_{k,j}/2)/(ℓ_m sin(p_{k,j}/2))` (a factor is `1` if `p_{k,j} = 0`) and
`A_k(q) = ν ℓ_m² ω(p_k)/B̂(p_k) + t`. Then `Ĉ_m(ν, t)(q) = τ_m + ∑_k f_k(q)²/A_k(q)`.*

Form of the Lean statement: the symbol is the eigenvalue of `C_m` on the plane wave of momentum `q = 2πj/N`
(`torusMomentum j`, coordinates in `[0, 2π)`): `∑_y C_m(x,y) e^{iq·y} = Ĉ_m(q) e^{iq·x}` for every site `x`. With the
coordinates of `q` in `[0, 2π)`, `p_{k,j} = 0` only if `q_j = 0` and `k_j = 0`. The ranges of `ν`, `t` are those of the
definition of `C_m` (line 592). -/
def GaussianReference.alias.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t : ℝ, 0 < t → ∀ j x : TorusSite N,
      ∑ y, (refCov b m N ν t x y : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
        ((tau b m + ∑ k : Fin 4 → Fin (b ^ m),
            aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k : ℝ) : ℂ) *
          Complex.exp (wavePhase j x * Complex.I)

end Phi44
