module

public import Mathlib.Algebra.MvPolynomial.Eval
public import SigmaModel.Defs.Excess.Rows

/-!
# x.s1415.transferw, u.s1415.topsimple (L6560, L6570–L6576)

`CountSpectrum.weight` gives the normalized eigenvalues. The positive top mode
is specified by `CountSpectrum.IsGroundState`.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- The normalized row-transfer operator on the carrier used by Excess. -/
def CountSpectrum.normalized {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) :
    Bg.OperatorL2 (productUnif (Fin w) n) →L[ℂ] Bg.OperatorL2 (productUnif (Fin w) n) :=
  ((‖D.operator‖ : ℂ)⁻¹) • D.operator

/-- Row (x) of a periodic configuration, in the order of the transfer kernel. -/
def massCylinderRow {n t w : ℕ} (x : ℕ) (q : Config (Site t w) n) : Config (Fin w) n :=
  fun i => q ((x : ZMod t), (i.val : ZMod w))

/-- A polynomial in the ambient coordinates of one row, evaluated on the spins. -/
def massRowPolynomial {n w : ℕ} (P : MvPolynomial (Fin w × Fin n) ℝ)
    (q : Config (Fin w) n) : ℝ :=
  MvPolynomial.eval (fun a => (q a.1 : Amb n) a.2) P

end

end SigmaModel
