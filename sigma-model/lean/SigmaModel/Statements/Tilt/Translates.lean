module

public import SigmaModel.Defs.Tilt.Shift

/-!
# x.tilt.translates, P2:L5565–5573
The translation of labels on the reference grid is free, and translates of fixed patterns
collide at most `∑ N_l²` times. This is the degree hypothesis of `TiltFail` and
`TiltFailRuns`.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel

/-- P2:L5565–5569. Injectivity in the label, freeness in the anchor, and the collision degree of
the translates of fixed label sets over any set `I` of steps. The last clause also holds if
translates wrap around the period. -/
def TiltLabelTranslates.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid),
    (∀ (i : Fin s.J) (a : (s.grid hs true i).Y),
      Function.Injective (labelShift (s.grid hs true i) a)) ∧
    (∀ (i : Fin s.J) (x y : s.LevelSite true (Fin.last s.J)) (j : (s.grid hs true i).TestLabel),
      labelShift (s.grid hs true i) (anchorShift hs i x) j =
        labelShift (s.grid hs true i) (anchorShift hs i y) j → x = y) ∧
    ∀ (I : Finset (Fin s.J)) (A : Finset (s.LevelSite true (Fin.last s.J)))
      (S : ∀ i : Fin s.J, Finset (s.grid hs true i).TestLabel),
      ∀ x : A, (Finset.univ.filter fun y : A =>
        x ≠ y ∧ ∃ i ∈ I, (((S i).image (labelShift _ (anchorShift hs i x.val))) ∩
          ((S i).image (labelShift _ (anchorShift hs i y.val)))).Nonempty).card ≤
        ∑ i ∈ I, (S i).card^2

end SigmaModel
