module

public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Defs.Hist.Deletion
public import SigmaModel.Defs.Grad.Cost

/-!
# x.del.finalCost, l.del.final, l.del.initial, P2:L3692–3696, L3850–3893
The no-noise stages use the same collection space as Hist. The restriction
is to histories whose full patches avoid the prescribed set: the words which meet it
(`avoiding`) are the excluded ones.
-/

@[expose] public section

namespace SigmaModel.Del

open MeasureTheory Compact Hist ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {R n : ℕ} [NeZero R] {I : Type} [Fintype I] [LinearOrder I]

abbrev NoNoise (R n : ℕ) (I : Type) [Fintype I] [LinearOrder I] :=
  StepData (Site R R) Empty (Site R R) I n

/-- The words which meet `P`: some site of the word lies in `P`. This is the set of words to be
excluded, so that the histories kept avoid `P`. P2:L1982, L3870–3871. -/
def avoiding (d : NoNoise R n I) (P : Finset (Site R R)) : Set d.Word :=
  {g | (g.sites ∩ P).Nonempty}

/-- The configuration `q^Γ`: the moves of the collection `γ` undone on `q`. P2:L1791, L3874–3877. -/
def restored (d : NoNoise R n I) (q : Spins R n) (γ : d.Collection) : Spins R n :=
  (Collection.undo γ (spinState q)).1

def finalRemovalAt (d : NoNoise R n I) (f : Spins R n → ℂ) (u : ℝ)
    (o : Site R R) (q : Spins R n) : ℝ :=
  Grad.historyRemoval d u (some o) f (spinState q)

def finalRemoval (d : NoNoise R n I) (f : Spins R n → ℂ) (u : ℝ)
    (ν : Finset (Bond R) → Measure (Spins R n)) (m : ℕ) : ℝ≥0∞ :=
  (∫⁻ q, ENNReal.ofReal (Grad.historyRemoval d u none f (spinState q)) ∂ν ∅) +
  ∑ o, ⨆ (D : Finset (Bond R)) (_ : D.card ≤ m),
    ∫⁻ q, ENNReal.ofReal (finalRemovalAt d f u o q) ∂ν D

end
end SigmaModel.Del


