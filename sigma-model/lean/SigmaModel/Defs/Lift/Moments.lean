module

public import SigmaModel.Defs.Lift.Products

/-!
# Differentiated defects

e.lift.offset, L4086–L4109; l.lift.moments, L4111–L4133.
Indices of the offset tensor are in one fixed rotation plane. The ordered word
acts with its last listed offset on the outside.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal
namespace SigmaModel

noncomputable section

/-- Ordered derivatives in a list of output rotations. The head acts last on the function. -/
def liftAlongWord {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) :
    List (LiftLabel Y n) → (Config X n → Config Y n → ℝ) → Config X n → Config Y n → ℝ
  | [], F => F
  | α :: w, F => open Classical in liftAlong U (Pi.single α 1) (liftAlongWord U w F)

namespace TorusChain

variable (X : TorusChain) {n : ℕ}

/-- One component of the offset tensor, before averaging in the history. -/
def liftOffsetTensor (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (τ : Bg.RotPlane n)
    (Y : X.Grp (i + 1)) {h : ℕ} (Z : Fin h → X.Grp (i + 1)) :
    Config (X.Grp i) n → Config (X.Grp (i + 1)) n → ℝ :=
  open Classical in
  liftAlongWord U (List.ofFn (fun j => (Z j, τ))).reverse
    (X.liftError g b β i U (Pi.single (Y, τ) 1))

/-- Diameter of a list of offsets in the quotient group. -/
def liftOffsetRadius (i : ℕ) {h : ℕ} (z : Fin h → X.Grp (i + 1)) : ℝ :=
  let r : ℝ≥0 := Finset.univ.sup fun j => ((X.per (i + 1)).dist 0 (z j)).toNNReal
  r

/-- Weighted counting norm of the tensor over the selected shortest offsets, L4096–L4098.
The offset type is the quotient group, so tied shortest representatives are counted once. -/
def liftOffsetNormOn {J : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin J)
    (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (τ : Bg.RotPlane n) (h : ℕ)
    (p : ℝ) (includeOffset : (Fin h → X.Grp (i.val + 1)) → Prop) : ℝ≥0∞ :=
  open Classical in
  ∑ z ∈ Finset.univ.filter includeOffset,
    ENNReal.ofReal ((1 + X.liftOffsetRadius i z) ^ 2) *
    ⨆ Y, eLpNorm (fun q : X.LocHistory J n =>
      X.liftOffsetTensor g b β i U τ Y (fun j => Y + z j) (q i.castSucc) (q i.succ))
      (ENNReal.ofReal p) (X.locHistoryLaw g b β J)

/-- The full offset norm of L4098. -/
def liftOffsetNorm {J : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin J)
    (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n) (τ : Bg.RotPlane n) (h : ℕ)
    (p : ℝ) : ℝ≥0∞ :=
  X.liftOffsetNormOn g b β i U τ h p (fun _ => True)

end TorusChain
end
end SigmaModel
