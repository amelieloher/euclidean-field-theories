module

public import SigmaModel.Defs.Dynamics

/-! # u.s1719.limit-path (L8266) -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- The finite-profile limit identity, with all coordinates simultaneous at each fixed time.
The noise at each tested profile is defined under `FieldPast.Stmt`. -/
def IsLimitProfilePath {n k : ℕ} {T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n)
    (h : E2 → ℝ) (f : Fin k → E2 → ℝ) (Y : Ω → ProfilePath n k T) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ o ∂P, ∀ i c, Y o t (i, c) = limitField E W h t (f i) o c

end SigmaModel
