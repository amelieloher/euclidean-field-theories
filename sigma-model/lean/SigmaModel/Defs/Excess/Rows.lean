module

public import SigmaModel.Defs.Excess.Spectral
public import SigmaModel.Statements.Bg.Lattice.Lattice
public import SigmaModel.Statements.Bg.Laws.TotalVariation

/-! u.s16.hs (L7282–L7286), u.s16.replace (L7295–L7305), l.count.bands (L7320–L7343). -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

noncomputable section

/-- The rank-one kernel uses the positive, L²-normalized ground state of the row transfer. -/
def CountSpectrum.IsGroundState {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
    (ψ : C(Config (Fin w) n, ℝ)) : Prop :=
  (∀ x, 0 < ψ x) ∧
  ∃ v : Bg.OperatorL2 (productUnif (Fin w) n),
    (v =ᵐ[productUnif (Fin w) n] fun x => (ψ x : ℂ)) ∧
    ‖v‖ = 1 ∧ D.operator v = (‖D.operator‖ : ℂ) • v

/-- The kernel of the normalized integer power, read at positive integers. -/
def CountSpectrum.kernel {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (j : ℕ)
    (x y : Config (Fin w) n) : ℝ :=
  (Bg.kernelPow (productUnif (Fin w) n) (rowTransferKernel β) j (x, y)).re /
    ‖D.operator‖ ^ j

/-- Retain (a) transitions, leaving (a+1) rows in their cyclic order starting at row zero. -/
def countStripRestrict {n a b w : ℕ} (q : Config (Site (a + b) w) n) :
    Fin (a + 1) → Config (Fin w) n :=
  fun i j => q ((i.val : ZMod (a + b)), (j.val : ZMod w))

/-- The density with the retained path closed by a supplied kernel. -/
def CountSpectrum.stripWeight {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) {a : ℕ}
    (close : Config (Fin w) n → Config (Fin w) n → ℝ)
    (q : Fin (a + 1) → Config (Fin w) n) : ℝ :=
  (∏ i : Fin a, D.kernel 1 (q i.castSucc) (q i.succ)) * close (q (Fin.last a)) (q 0)

/-- The strip law with the closing kernel replaced by the ground-state projection. -/
def CountSpectrum.openStrip {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (a : ℕ)
    (ψ : C(Config (Fin w) n, ℝ)) :
    Measure (Fin (a + 1) → Config (Fin w) n) :=
  (Measure.pi fun _ => productUnif (Fin w) n).withDensity fun q =>
    ENNReal.ofReal (D.stripWeight (fun x y => ψ x * ψ y) q)

/-- The right-hand side of L7304, at positive retained and closing powers. -/
def CountSpectrum.closingError {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w) (a b : ℕ) :
    ℝ :=
  (Real.sqrt (D.excited (2 * (b : ℝ)) * (1 + D.excited (2 * (a : ℝ)))) +
    D.excited (a + b : ℕ)) / 2

/-- The common finite-site projection of an integer rectangle and the plane. -/
def countRectMarginal {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ)
    (A : Finset (Site 0 0)) : Measure (Config A n) :=
  Measure.map (fun q (x : A) =>
    q (Bg.reduceSite t w ![coordInt x.val.1, coordInt x.val.2])) (torusLaw β t w n)

/-- Two row intervals given by a cyclic origin, their internal transition lengths (a,b),
and the two gaps (j,k). Empty marginals are admitted. -/
def CountBandsSeparated {R : ℕ} (s : ℕ) (S T : Finset (Site R R)) : Prop :=
  S = ∅ ∨ T = ∅ ∨
    ∃ (first : Bool) (o : ZMod R) (a b j k : ℕ), a + j + b + k = R ∧ s ≤ j ∧ s ≤ k ∧
      (∀ x ∈ S, ∃ i : ℕ, i ≤ a ∧ (if first then x.1 else x.2) = o + (i : ZMod R)) ∧
      (∀ x ∈ T, ∃ i : ℕ, i ≤ b ∧ (if first then x.1 else x.2) = o + ((a + j + i : ℕ) : ZMod R))

/-- Total variation between the joint restriction and the product of the two restrictions. -/
def countBandTV {n R : ℕ} [NeZero R] (β : ℝ) (S T : Finset (Site R R)) : ℝ≥0∞ :=
  let law := torusLaw β R R n
  let restrictS := fun (q : Config (Site R R) n) (x : S) => q x
  let restrictT := fun (q : Config (Site R R) n) (x : T) => q x
  Bg.tv (Measure.map (fun q => (restrictS q, restrictT q)) law)
    ((Measure.map restrictS law).prod (Measure.map restrictT law))

end

end SigmaModel
