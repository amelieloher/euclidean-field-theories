module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Defs.Lift.Square

/-!
# Forward averages and microscopic resampling sets

x.s1011.hist and l.lift.resample, L3807–L3845. The measure and the reverse law
are `TorusChain.locHistoryLaw` and `TorusChain.locBelow` from Section 8.
-/

@[expose] public section

open MeasureTheory
namespace SigmaModel

namespace TorusChain

variable (X : TorusChain) {n J : ℕ}

/-- The forward law with the bottom configuration supplied. -/
noncomputable def liftFutureLaw (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (q : Config (X.Grp 0) n) : Measure (∀ j : Fin J, Config (X.Grp (j.val + 1)) n) :=
  (Measure.pi fun j : Fin J => productUnif (X.Grp (j.val + 1)) n).withDensity fun V =>
    let h : X.LocHistory J n := Fin.cases q V
    ENNReal.ofReal (∏ j : Fin J, X.locTransition g b j (h j.castSucc) (h j.succ))

/-- The hat of L3813 is the literal forward average from the bottom spins. -/
noncomputable def liftHat (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (f : X.LocHistory J n → ℝ) (q : Config (X.Grp 0) n) : ℝ :=
  ∫ V, f (Fin.cases q V) ∂X.liftFutureLaw (J := J) g b q

/-- Union of the level-`l` blocks with labels in `S`, including wrapped blocks. -/
noncomputable def liftResamplingSites (g : ℕ → StepGrid) (l : ℕ)
    (S : Finset (X.Grp (0 + l))) : Finset (X.Grp 0) :=
  open Classical in
  Finset.univ.filter fun x => X.liftAncestor g 0 l x ∈ S

end TorusChain

/-- The resampling average of L3813 using the fixed microscopic conditional law. -/
noncomputable def liftExteriorAvg {t w n : ℕ} (β : ℝ) (D : Finset (Site t w))
    (F : Config (Site t w) n → ℝ) (q : Config (Site t w) n) : ℝ :=
  ∫ η, F (glue D η q) ∂condLaw β D q

end SigmaModel
