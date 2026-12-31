module

public import SigmaModel.Defs.Lift.Products
public import SigmaModel.Defs.FormCalc.RotLabels

/-! x.s1011.histfield, x.s1011.wedge, u.s1011.wedge-div and e.pin.bracket
(L4306–L4319, L4327–L4355). History coefficients use Lift's plane orientation. -/

@[expose] public section

open scoped Matrix ContDiff
namespace SigmaModel

universe u v

noncomputable section

/-- The unit coefficient array in the lift basis. -/
def pinBasis {Λ : Type u} (a : Λ) : Λ → ℝ :=
  open Classical in Pi.single a 1

/-- Pointwise matrix commutator in the fixed plane coefficients. -/
def pinComm {X : Type u} {n : ℕ} (A B : LiftLabel X n → ℝ) : LiftLabel X n → ℝ :=
  fun a => liftPlaneCoord a.2
    (liftGenerator A a.1 * liftGenerator B a.1 - liftGenerator B a.1 * liftGenerator A a.1)

/-- Sitewise vertical projection using the shared matrix formula. -/
def pinVertical {X : Type u} {n : ℕ} (q : Config X n) (A : LiftLabel X n → ℝ) :
    LiftLabel X n → ℝ :=
  fun a => FormCalc.verticalPart (q a.1) (Bg.spinMatrix (liftGenerator A a.1)) a.2.1.2 a.2.1.1

/-- Algebra divergence on the input level (L4340–L4344). -/
def pinDiv {X : Type u} [Fintype X] {n : ℕ} (D : Config X n → ℝ)
    (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ) (q : Config X n) :
    LiftLabel X n → ℝ :=
  fun a => liftDiv D (fun r b => C r b a) q +
    (∑ b, ∑ c, C q b c * pinComm (pinBasis b) (pinBasis c) a) / 2

/-- Contraction of the first coefficient index with a score. -/
def pinInsert {Λ : Type u} [Fintype Λ] (s : Λ → ℝ) (C : Matrix Λ Λ ℝ) : Λ → ℝ :=
  fun a => ∑ b, s b * C b a

/-- The bracket correction on a single observation, with fixed outgoing arrays. -/
def pinBracket {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (A B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n) :
    LiftLabel X n → ℝ :=
  fun a => (U q V *ᵥ pinComm A B) a - pinComm (U q V *ᵥ A) (U q V *ᵥ B) a +
    liftAlong U A (fun r W => (U r W *ᵥ B) a) q V -
    liftAlong U B (fun r W => (U r W *ᵥ A) a) q V

/-- The bracket correction on ordered pairs with weight one half. -/
def pinBracketTwo {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : LiftKernel X Y n) (T : Matrix (LiftLabel Y n) (LiftLabel Y n) ℝ)
    (q : Config X n) (V : Config Y n) : LiftLabel X n → ℝ :=
  fun a => (∑ b, ∑ c, T b c * pinBracket U (pinBasis b) (pinBasis c) q V a) / 2

/-- Skew coefficients on ordered pairs, including the zero diagonal. -/
def PinAlternating {Λ : Type u} (C : Matrix Λ Λ ℝ) : Prop :=
  ∀ a b, C a b = -C b a

/-- The second label is horizontal. For alternating arrays this also tests the first label. -/
def PinHorizontal {X : Type u} {n : ℕ} (q : Config X n)
    (C : Matrix (LiftLabel X n) (LiftLabel X n) ℝ) : Prop :=
  ∀ a, pinVertical q (C a) = 0

/-- A scalar on the spin product admitting a smooth ambient extension. -/
def PinSmooth {X : Type u} [Fintype X] {n : ℕ} (f : Config X n → ℝ) : Prop :=
  ∃ F : (X → Amb n) → ℝ, ContDiff ℝ ∞ F ∧ ∀ q, F (Bg.ambientConfig q) = f q

/-- The tangent field associated to a lift coefficient array. -/
def pinOne {X : Type u} {n : ℕ} (A : LiftLabel X n → ℝ) (q : Config X n) :
    FormCalc.Idx X n 1 → ℝ :=
  FormCalc.oneArr fun x j => liftGenerator A x (q x) j

/-- Read the lifted two-vector in the shared form coordinates. -/
def pinTwo {X : Type u} [Fintype X] {n : ℕ}
    (C : Matrix (LiftLabel X n) (LiftLabel X n) ℝ) (q : Config X n) :
    FormCalc.Idx X n 2 → ℝ :=
  FormCalc.rotWedge (fun a x => liftGenerator (pinBasis a) x.1 (q x.1) x.2) C

namespace TorusChain

variable (X : TorusChain) {n J L : ℕ} [NeZero L]

/-- All history sites, with the level retained in the label. -/
abbrev PinSite (J : ℕ) := Σ i : Fin (J + 1), X.Grp i

/-- Flatten the history into the carrier of the shared form calculus. -/
def pinConfig (q : X.LocHistory J n) : Config (X.PinSite J) n := fun x => q x.1 x.2

/-- Unflatten a configuration of history sites. -/
def pinHistory (q : Config (X.PinSite J) n) : X.LocHistory J n := fun i x => q ⟨i, x⟩

/-- Lift from level i to level l, using absolute level indices. -/
def pinProduct (D : ℕ → LiftStepData n L) (l i : ℕ) (q : X.LocHistory J n) :
    Matrix (LiftLabel (X.Grp l) n) (LiftLabel (X.Grp i) n) ℝ :=
  open Classical in
  if e : l = i then
    (1 : Matrix (LiftLabel (X.Grp l) n) (LiftLabel (X.Grp l) n) ℝ).submatrix id
      (cast (congrArg (fun k => LiftLabel (X.Grp k) n) e.symm))
  else if h : l ≤ i then
    (X.liftHistoryProduct D l (i - l) q).submatrix id
      (cast (congrArg (fun k => LiftLabel (X.Grp k) n) (Nat.add_sub_of_le h).symm))
  else 0

/-- Lift to absolute levels. Above i the history field has zero coefficients. -/
def pinField (D : ℕ → LiftStepData n L) (i : ℕ) (A : LiftLabel (X.Grp i) n → ℝ)
    (q : X.LocHistory J n) : LiftLabel (X.PinSite J) n → ℝ :=
  fun a => (X.pinProduct D a.1.1.val i q *ᵥ A) (a.1.2, a.2)

/-- The coefficient map X_i of L4309 at a fixed history. -/
def pinFieldMatrix (D : ℕ → LiftStepData n L) (i : ℕ) (q : X.LocHistory J n) :
    Matrix (LiftLabel (X.PinSite J) n) (LiftLabel (X.Grp i) n) ℝ :=
  Matrix.of fun a b => X.pinField D i (pinBasis b) q a

/-- Score from level l in descent from i, with the lifted output held fixed. -/
def pinScore (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (l : Fin J) (i : ℕ) (q : X.LocHistory J n) (a : LiftLabel (X.Grp i) n) : ℝ :=
  X.liftHistoryError D g b β l
    (fun r => X.pinProduct D (l + 1) i r *ᵥ pinBasis a) q

/-- Total score of descent (L4368). -/
def pinTotalScore (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (i : ℕ) (q : X.LocHistory J n) (a : LiftLabel (X.Grp i) n) : ℝ :=
  ∑ l : Fin J, if l.val < i then X.pinScore D g b β l i q a else 0

/-- Negative log joint density relative to product area. -/
def pinHistoryAction (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (q : Config (X.PinSite J) n) : ℝ :=
  let r := X.pinHistory q
  X.locAction g b β 0 (r 0) - ∑ l : Fin J, Real.log (X.locTransition g b l (r l.castSucc)
    (r l.succ))

/-- Minus the log of the conditional input law, up to an output constant (L4553). -/
def pinConditionalAction (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (V : Config (X.Grp (i + 1)) n) (q : Config (X.Grp i) n) : ℝ :=
  X.locAction g b β i q - Real.log (X.locTransition g b i q V)

/-- At a nonterminal level the next spin is fixed. At the endpoint only the marginal remains. -/
def pinLevelAction (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin (J + 1))
    (q : X.LocHistory J n) : Config (X.Grp i) n → ℝ :=
  if h : i.val < J then
    X.pinConditionalAction g b β i (q (Fin.succ (⟨i.val, h⟩ : Fin J)))
  else X.locAction g b β i

/-- At level i freeze the future, varying only the spins at i. -/
def pinLevelDiv (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin (J + 1))
    (C : X.LocHistory J n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (q : X.LocHistory J n) : LiftLabel (X.Grp i) n → ℝ :=
  open Classical in
  pinDiv (X.pinLevelAction g b β i q) (fun r => C (Function.update q i r)) (q i)

end TorusChain

end
end SigmaModel
