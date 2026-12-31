module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import SigmaModel.Defs.Excess.Spectral

/-! l.count.slope/continuation and l.count.slope (L7163–L7213). -/

@[expose] public section

open scoped InnerProductSpace

namespace SigmaModel

/-- The three bounds on a holomorphic continuation that enter the slit contraction. -/
def CountSlitData (u : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (Y : ℝ) (f : ℂ → ℂ), 0 < Y ∧
      DifferentiableOn ℂ f {z | (1 : ℝ) / 28 < z.re} ∧
      (∀ z : ℂ, (1 : ℝ) / 28 < z.re →
        ‖f z‖ ≤ Real.exp (Y * (u ((k : ℝ) / 4) + η))) ∧
      (∀ x : ℝ, 1 / 28 < x → x ≤ 1 / 2 →
        ‖f (x : ℂ)‖ ≤ Real.exp (Y * (u (7 * k) / 2 + η))) ∧
      Real.exp (Y * (24 / 25 * u (25 * k) - η)) ≤ ‖f ((24 : ℂ) / 7)‖

/-- One summand of the normalized twisted trace, L7164–L7170.
The complex power is zero on the null space. -/
noncomputable def CountSpectrum.shiftedTerm {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (U : Bg.OperatorL2 (productUnif (Fin w) n) →L[ℂ]
      Bg.OperatorL2 (productUnif (Fin w) n)) (z : ℂ) (i : D.Index) : ℂ :=
  Bg.TraceClass.complexWeight (D.weight i) z * ⟪D.basis i, U (D.basis i)⟫_ℂ

/-- The twisted trace of the mass-normalized transfer. -/
noncomputable def CountSpectrum.shiftedPower {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (U : Bg.OperatorL2 (productUnif (Fin w) n) →L[ℂ]
      Bg.OperatorL2 (productUnif (Fin w) n)) (z : ℂ) : ℂ :=
  ∑' i, D.shiftedTerm U z i

end SigmaModel
