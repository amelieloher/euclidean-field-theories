module

public import SigmaModel.Defs.Pin.Local
public import SigmaModel.Defs.FormCalc.Box

/-! e.pin.transport and t.pin.primitive (L4577–L4624, L4685–L4710).
The recursion uses explicit local tensors and the same lift family at every level. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal
namespace SigmaModel

noncomputable section

/-- Transport from a to b on a small chord, smoothly made constant away from it. -/
def pinRotation {n : ℕ} (δ : ℝ) (a b : Sph n) : Amb n →L[ℝ] Amb n :=
  let χ := Bg.descendingCutoff (δ ^ 2) ((2 * δ) ^ 2) (‖(b : Amb n) - a‖ ^ 2)
  let v := (a : Amb n) + χ • ((b : Amb n) - a)
  Bg.shortestRotation a (‖v‖⁻¹ • v)

/-- All arguments for the recursion at one level. -/
abbrev PinPair (X : Type) (n : ℕ) :=
  (LiftLabel X n → ℝ) × Matrix (LiftLabel X n) (LiftLabel X n) ℝ

namespace LiftStepData

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

/-- The physical source for a general outgoing pair (L4378). -/
def pinFieldSource (X : TorusChain) (i : ℕ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (hT : PinPair (X.Grp (i + 1)) n) :
    LiftLabel (X.Grp i) n → ℝ :=
  let U := D.kernel X i
  U q V *ᵥ pinVertical V hT.1 + pinBracketTwo U hT.2 q V

/-- The signed transport average in L4616. The cutoff radius is in output units. -/
def pinTransport (K : ℝ) (X : TorusChain) (i : ℕ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    LiftLabel (X.Grp i) n → ℝ :=
  let s := Real.log D.strength
  let T := X.per i
  let T' := X.per (i + 1)
  let P := foldKernel T.lift T'.proj (liftTruncatedPred D.grid D.covariance s)
  fun a =>
    ∑ Y, let r := T'.dist (T.blockOf D.grid T' a.1) Y
         let O := Bg.spinMatrix (pinRotation (min (1 / 4) (K * spinNoise D.strength * s * (1 + r)))
           (V Y) (q a.1))
         P a.1 Y * (O * Bg.spinMatrix (liftGenerator h Y) * Oᵀ) a.2.1.2 a.2.1.1

/-- One recursion step. Its potential is the conditional input action of the whole history. -/
def pinStep (order : ℕ) (K : ℝ) (X : TorusChain) (i : ℕ)
    (U : Config (X.Grp i) n → ℝ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (hT : PinPair (X.Grp (i + 1)) n) :
    PinPair (X.Grp i) n :=
  let s := Real.log D.strength
  let H := D.pinTransport K X i q V hT.1
  let C := fun r => D.pinLocal order X i r V hT.1 hT.2
  let E := D.pinFieldSource X i q V hT - pinDiv U C q - H
  (fun a => H a + D.pinCutoff X i a.1 a.1 (s ^ 26) (s / 3) (s / 2) q V * pinVertical q E a,
    C q + liftTensor (D.kernel X i q V) hT.2)

end LiftStepData

namespace TorusChain

variable (X : TorusChain) {n L J : ℕ} [NeZero L]

/-- C_i of L4608, using the corresponding outgoing arrays. -/
def pinLocalAt (D : ℕ → LiftStepData n L) (order : ℕ) (i : Fin J) (q : X.LocHistory J n)
    (hT : PinPair (X.Grp (i.val + 1)) n) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ :=
  (D i).pinLocal order X i (q i.castSucc) (q i.succ) hT.1 hT.2

/-- ξ_i of L4605, read on the same one-step tensor and the transported field. -/
def pinStepError (D : ℕ → LiftStepData n L) (order : ℕ) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : Fin J) (q : X.LocHistory J n) (hT : PinPair (X.Grp (i.val + 1)) n)
    (a : LiftLabel (X.Grp i) n → ℝ) : LiftLabel (X.Grp i) n → ℝ :=
  let V := q i.succ
  let r := q i.castSucc
  fun α => (D i).pinFieldSource X i r V hT α -
    pinDiv (X.pinConditionalAction g b β i V)
      (fun u => (D i).pinLocal order X i u V hT.1 hT.2) r α - pinVertical r a α

/-- The downward recursion, indexed by the number of steps below the top observation. -/
def pinRecursion (D : ℕ → LiftStepData n L) (order : ℕ) (K : ℝ)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (k : Fin (J + 1))
    (A : LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n) :
    (d : ℕ) → PinPair (X.Grp (k.val - d)) n
  | 0 => (A, 0)
  | d + 1 =>
    if h : d < k.val then
      let i : Fin J := ⟨k.val - (d + 1), by omega⟩
      let hT := cast (congrArg (fun j => PinPair (X.Grp j) n)
        (show k.val - d = i.val + 1 by dsimp [i]; omega))
        (pinRecursion D order K g b β k A q d)
      (D i).pinStep order K X i (X.pinConditionalAction g b β i (q i.succ))
        (q i.castSucc) (q i.succ) hT
    else 0

/-- Read the recursion using absolute level indices. -/
def pinAt (D : ℕ → LiftStepData n L) (order : ℕ) (K : ℝ)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (k : Fin (J + 1))
    (A : LiftLabel (X.Grp k) n → ℝ) (q : X.LocHistory J n) (i : ℕ) : PinPair (X.Grp i) n :=
  if h : i ≤ k.val then
    cast (congrArg (fun j => PinPair (X.Grp j) n) (show k.val - (k.val - i) = i by omega))
      (X.pinRecursion D order K g b β k A q (k.val - i))
  else 0

/-- Descend the contractions in L4696 to the level of their scores. -/
def pinError (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (k : ℕ) (l : Fin J) (q : X.LocHistory J n)
    (C : ∀ i : Fin J, Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (ξ : LiftLabel (X.Grp l) n → ℝ) : LiftLabel (X.Grp l) n → ℝ :=
  ξ - ∑ i : Fin J, if l.val < i.val ∧ i.val < k then
    X.pinProduct D l i q *ᵥ pinInsert (X.pinScore D g b β l i q) (C i)
  else 0

/-- The microscopic descendant sites of a set of cells. -/
def pinDescendants (g : ℕ → StepGrid) (k : ℕ) (S : Set (X.Grp k)) : Set (X.Grp 0) :=
  fun x => cast (congrArg X.Grp (Nat.zero_add k)) (X.liftAncestor g 0 k x) ∈ S

/-- Every descendant of a supported label lies in the indicated microscopic collar.
The existential test leaves the collar of an empty set empty, including on a wrapped torus. -/
def pinNear (g : ℕ → StepGrid) (k : ℕ) (S : Set (X.Grp k)) (r : ℝ) : Set (X.Grp 0) :=
  {x | ∃ y ∈ X.pinDescendants g k S, (X.per 0).dist x y ≤ r}

/-- Averaged microscopic one-form for an arbitrary stopping level. -/
def pinHatOne (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ) (q : Config (X.Grp 0) n) :
    FormCalc.Idx (X.Grp 0) n 1 → ℝ :=
  fun I => X.liftHat g b (fun r => pinOne (X.pinProduct D 0 i r *ᵥ A r) (r 0) I) q

/-- Averaged microscopic two-form, in the same ordered-pair convention as Cost. -/
def pinHatTwo (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (C : X.LocHistory J n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (q : Config (X.Grp 0) n) : FormCalc.Idx (X.Grp 0) n 2 → ℝ :=
  fun I => X.liftHat g b (fun r => pinTwo (liftTensor (X.pinProduct D 0 i r) (C r)) (r 0) I) q

end TorusChain

/-- Parameters of the explicit primitive recursion on a fixed history. -/
structure PinRun (n L : ℕ) where
  /-- Observation grids. -/
  grid : ℕ → StepGrid
  /-- Strengths in the history law. -/
  strength : ℕ → ℝ
  /-- Microscopic inverse temperature. -/
  beta : ℝ
  /-- The same one-step lift at every occurrence. -/
  lift : ℕ → LiftStepData n L
  /-- Vector inverse order in the primitive. -/
  order : ℕ
  /-- Chord radius multiplier in the transport. -/
  transport : ℝ

namespace PinRun

variable {n L J : ℕ} [NeZero L] (R : PinRun n L) (X : TorusChain)
variable (k : Fin (J + 1)) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

/-- The recursively transported rotation and two-form. -/
def atLevel (i : ℕ) (q : X.LocHistory J n) : PinPair (X.Grp i) n :=
  X.pinAt R.lift R.order R.transport R.grid R.strength R.beta k (A q) q i

/-- The horizontal two-tensor created at level i. -/
def tensor (i : Fin J) (q : X.LocHistory J n) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ :=
  X.pinLocalAt R.lift R.order i q (R.atLevel X k A (i.val + 1) q)

/-- The one-step error before recentering the descent scores. -/
def stepError (i : Fin J) (q : X.LocHistory J n) : LiftLabel (X.Grp i) n → ℝ :=
  X.pinStepError R.lift R.order R.grid R.strength R.beta i q
    (R.atLevel X k A (i.val + 1) q) (R.atLevel X k A i q).1

/-- The total error at level i after the descent scores are moved down. -/
def error (i : Fin J) (q : X.LocHistory J n) : LiftLabel (X.Grp i) n → ℝ :=
  X.pinError R.lift R.grid R.strength R.beta k i q
    (fun j => R.tensor X k A j q) (R.stepError X k A i q)

end PinRun

end
end SigmaModel
