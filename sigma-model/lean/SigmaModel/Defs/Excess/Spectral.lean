module

public import SigmaModel.Defs.Plane
public import SigmaModel.Statements.Model.Trace

/-! x.s16.excess (L7115–L7119), u.s16.normlimit (L7139–L7148), u.s16.hs (L7282–L7286). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- Row spectral data from `RowTrace` and `Bg.JentzschTail`. The designated top mode
has eigenvalue equal to the operator norm. -/
structure CountSpectrum (n : ℕ) (β : ℝ) (w : ℕ) where
  operator : Bg.OperatorL2 (productUnif (Fin w) n) →L[ℂ]
    Bg.OperatorL2 (productUnif (Fin w) n)
  represents : Bg.RepresentsKernel (productUnif (Fin w) n) (productUnif (Fin w) n)
    (rowTransferKernel β) operator
  Index : Type
  basis : HilbertBasis Index ℂ (Bg.OperatorL2 (productUnif (Fin w) n))
  eigenvalue : Index → ℝ
  isEigenbasis : Bg.TraceClass.IsEigenbasis operator basis eigenvalue
  summable_sq : Summable (fun i => eigenvalue i ^ 2)
  top : Index
  norm_pos : 0 < ‖operator‖
  top_eq : eigenvalue top = ‖operator‖
  top_simple : ∀ i, eigenvalue i = ‖operator‖ → i = top

/-- The normalized eigenvalues of the row transfer. -/
def CountSpectrum.weight {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (i : D.Index) : ℝ :=
  D.eigenvalue i / ‖D.operator‖

/-- The count of excited states. The summability domain is real time at least two. -/
def CountSpectrum.excited {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (t : ℝ) : ℝ :=
  ∑' i : {i : D.Index // i ≠ D.top}, D.weight i.val ^ t

/-- The excess per unit length on the infinite cylinder. -/
def CountSpectrum.rate {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (p : ℝ) : ℝ :=
  Real.log ‖D.operator‖ - (w : ℝ) * p

/-- The spectral continuation of the excess at real time at least two. -/
def CountSpectrum.realExcess {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (p t : ℝ) : ℝ :=
  Real.log (1 + D.excited t) + t * D.rate p

/-- A simultaneous supply of row spectra at the legal widths and positive temperatures. -/
abbrev CountFamily (n : ℕ) :=
  ∀ (β : ℝ) (_ : 0 < β) (w : ℕ) (_ : 3 ≤ w), CountSpectrum n β w

/-- View a scalar quantity on legal row spectra as a function of temperature and width. -/
def CountFamily.eval {n : ℕ} (D : CountFamily n)
    (f : ∀ {β w}, CountSpectrum n β w → ℝ) (β : ℝ) (w : ℕ) : ℝ :=
  if hb : 0 < β then if hw : 3 ≤ w then f (D β hb w hw) else 0 else 0

/-- The real-time excess function indexed by temperature, time and integer width. -/
def CountFamily.g {n : ℕ} (D : CountFamily n) (p : ℝ → ℝ)
    (β t : ℝ) (w : ℕ) : ℝ :=
  D.eval (fun S => S.realExcess (p β) t) β w

/-- The normalized excited count indexed by temperature, time and integer width. -/
def CountFamily.s {n : ℕ} (D : CountFamily n) (β t : ℝ) (w : ℕ) : ℝ :=
  D.eval (fun S => S.excited t) β w

/-- The cylinder excess rate indexed by temperature and integer width. -/
def CountFamily.a {n : ℕ} (D : CountFamily n) (p : ℝ → ℝ) (β : ℝ) (w : ℕ) : ℝ :=
  D.eval (fun S => S.rate (p β)) β w

/-- The log trace concentration ratio, in which the largest eigenvalue cancels. -/
def CountFamily.ratio {n : ℕ} (D : CountFamily n) (β t : ℝ) (w : ℕ) : ℝ :=
  2 * Real.log (1 + D.s β t w) - Real.log (1 + D.s β (2 * t) w)

end

end SigmaModel
