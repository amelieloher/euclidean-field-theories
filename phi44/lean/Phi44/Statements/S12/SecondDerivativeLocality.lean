module

public import Phi44.Defs.S12.Setup

/-!
# Lemma 12.5 (`l.locality`, paper line 4160): locality of second derivatives
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44

/-- **Lemma 12.5** (`l.locality`, paper lines 4159–4171, proof 4101–4133).

Paper: *There are absolute constants `c, C > 0` such that, for every momentum, `R ≥ 1` and `d, d' ≥ 0`,
(e.decay) `‖∂²Z_R‖_{>d+d'} ≤ C e^{-cd'/R} ‖∂²Z_R‖_{>d}`,
and, for every function `f` of the spins and `d ≥ 1`, (e.offbond) `‖∂²f‖²_{>d} ≤ ‖ℒf‖² + C d^{-2} ‖∂f‖²`.*
Here `‖𝒱‖²_{>d} = ∑_{|x-y|>d} E[|𝒱(x, y)|²]` (line 4157, `farNormSq`).

Generality: the proof uses only that `H` is the energy (e.gibbs) of the torus — its Hessian is `-1` on neighbours and zero off
the diagonal and the neighbours, its third derivative is diagonal, and `H'' ≥ λ + 3g diag(φ²)` — and not the tuning. The
statement is made for every torus side `L`, every bare mass and every `g > 0`; it is stronger than the paper's (the tuned torus
is one case). The constants are absolute.

Form of the Lean statement.
* `∂²Z_R` is any `U` whose rows are weak gradients of the rows of the weak gradient `G R` of `Z_R`; the paper proves that it exists
  and is square integrable (line 4200), and this is part of the conclusion. (e.decay) holds for every such `U`.
* In (e.offbond), `f` has the weak gradient `v`, the weak second derivative `U` and the generator `h = ℒf` (`IsWeakGenerator`), as
  the paper assumes of the functions to which these operators are applied (line 3839).
* Norms are compared squared, in `[0, ∞]`; `|x - y|` is the euclidean distance of the torus (`torusDist`). -/
def SecondDerivativeLocality.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g →
    -- e.decay
    (∀ (k : TorusSite L) (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ),
      IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G → ∀ R : ℝ, 1 ≤ R →
        (∃ U : TorusField L → TorusSite L → TorusSite L → ℂ,
          ∀ x, IsWeakGrad (torusGibbs L mass g) (fun φ => G R φ x) (fun φ y => U φ x y)) ∧
        ∀ U : TorusField L → TorusSite L → TorusSite L → ℂ,
          (∀ x, IsWeakGrad (torusGibbs L mass g) (fun φ => G R φ x) (fun φ y => U φ x y)) →
          ∀ d d' : ℝ, 0 ≤ d → 0 ≤ d' →
            farNormSq (torusGibbs L mass g) U (d + d') ≤
              ENNReal.ofReal ((C * Real.exp (-c * d' / R)) ^ 2) * farNormSq (torusGibbs L mass g) U d) ∧
    -- e.offbond
    ∀ (f : TorusField L → ℂ) (v : TorusField L → TorusSite L → ℂ) (h : TorusField L → ℂ)
      (U : TorusField L → TorusSite L → TorusSite L → ℂ),
      IsWeakGenerator (torusGibbs L mass g) f v h →
      (∀ x, IsWeakGrad (torusGibbs L mass g) (fun φ => v φ x) (fun φ y => U φ x y)) → ∀ d : ℝ, 1 ≤ d →
        farNormSq (torusGibbs L mass g) U d ≤
          sqNorm (torusGibbs L mass g) h + ENNReal.ofReal (C / d ^ 2) * sqNormField (torusGibbs L mass g) v

end Phi44
