module

public import SigmaModel.Defs.Pin.History
public import SigmaModel.Statements.Bg.Gauss2.WedgeAlgebra

/-! x.s1011.histfield, l.pin.descent, x.s1011.wedge, u.s1011.wedge-div,
e.pin.diagonal, e.pin.bracket and e.pin.wedge (L4306–L4368). -/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix Topology ENNReal
namespace SigmaModel

universe u

/-- x.s1011.histfield, L4306–L4311, L4362. The product is Lift's history product.
The endpoint and zero claims hold also for a history of length zero. -/
def PinHistoryField.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (X : TorusChain) (D : ℕ → LiftStepData n L)
    (i : Fin (J + 1)) (A : LiftLabel (X.Grp i) n → ℝ) (q : X.LocHistory J n),
    (∀ x τ, X.pinField D i A q (⟨i, x⟩, τ) = A (x, τ)) ∧
    ∀ (l : Fin (J + 1)), i.val < l.val → ∀ x τ, X.pinField D i A q (⟨l, x⟩, τ) = 0

/-- l.pin.descent, L4313–L4325. LocHistoryKernels gives the reverse laws.
Derivatives of the smooth restrictions are measurable and bounded on the spin product. -/
def PinDescent.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (X : TorusChain) (D : ℕ → LiftStepData n L)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ), 3 ≤ n →
    X.IsCompatible g J → (∃ A : ℕ → ℝ, ∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
    (∀ (i : Fin (J + 1)), PinSmooth (X.locAction (n := n) g b β i)) →
    ∀ (i : Fin (J + 1)),
    (∀ (j : Fin J), j.val < i.val → ∀ a c, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep D (X.pinHistory q) j a c)) →
    ∀ (a : LiftLabel (X.Grp i) n),
      (∀ (l : Fin J), l.val < i.val →
        X.IsLocFuture l.val (fun q => X.pinScore D g b β l i q a) ∧
        MemLp (fun q => X.pinScore D g b β l i q a) 2 (X.locHistoryLaw g b β J)) ∧
      ∀ q : X.LocHistory J n,
        liftDiv (X.pinHistoryAction g b β)
          (fun r => X.pinField D i (pinBasis a) (X.pinHistory r)) (X.pinConfig q) =
          liftBasisDeriv a (X.pinLevelAction g b β i q) (q i) + X.pinTotalScore D g b β i q a

/-- u.s1011.wedge-div, L4334–L4344. Bg.WedgeDivergence and rotation words give
this instance. A finite weighted product carries the smooth, bounded integrands. -/
def PinWedgeDivergence.Stmt : Prop :=
  ∀ (n : ℕ) (X : Type u) [Fintype X] (D : Config X n → ℝ), PinSmooth D →
    ∀ (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ),
      (∀ a b, PinSmooth (fun q => C q a b)) → (∀ q, PinAlternating (C q)) →
      ∀ ψ : FormCalc.Smooth ℝ X n 1,
        let μ := (productUnif X n).withDensity fun q => ENNReal.ofReal (Real.exp (-D q))
        let left := fun q => (∑ I, pinTwo (C q) q I * ψ.ext (fun _ => 1) q I) / 2
        let right := fun q => ∑ I, pinOne (pinDiv D C q) q I * ψ.val q I
        Integrable left μ ∧ Integrable right μ ∧ (∫ q, left q ∂μ) = ∫ q, right q ∂μ

/-- e.pin.diagonal, L4345–L4348. Differentiate horizontality in the second index.
Off-site derivatives of the projection vanish, as do off-site brackets. -/
def PinDiagonal.Stmt : Prop :=
  ∀ n, ∃ K : ℝ, 0 < K ∧ ∀ (X : Type u) [Fintype X] (D : Config X n → ℝ),
    PinSmooth D →
    ∀ (C : Config X n → Matrix (LiftLabel X n) (LiftLabel X n) ℝ),
      (∀ q, PinAlternating (C q) ∧ PinHorizontal q (C q)) →
      (∀ a b, PinSmooth (fun q => C q a b)) →
      ∀ q x, ‖liftAtSite (pinVertical q (pinDiv D C q)) x‖ ≤
        K * Real.sqrt (∑ a : Bg.RotPlane n, ∑ b : Bg.RotPlane n, (C q (x, a) (x, b)) ^ 2)

/-- e.pin.bracket, L4350–L4355. Differentiate the rotation identity near one pair.
Use `LiftOneEquivariance` on the cut kernel, and `LiftUncutEquivariance` and
`LiftUncutSmooth` on an open chart (L4400, L4528). -/
def PinBracketConstants.Stmt : Prop :=
  ∀ {n : ℕ} (X Y : Type) [Fintype X] [Fintype Y] (U : LiftKernel X Y n)
    (p : Config (X ⊕ Y) n),
    (∀ᶠ v in 𝓝 p, let q := v ∘ Sum.inl; let V := v ∘ Sum.inr
      (∀ a : Bg.RotPlane n → ℝ, U q V *ᵥ (fun y => a y.2) = fun x => a x.2) ∧
      ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) B,
        U (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B = liftConj r (U q V *ᵥ B)) →
    (∀ a b, ∃ G : (X ⊕ Y → Amb n) → ℝ, ContDiffAt ℝ ∞ G (Bg.ambientConfig p) ∧
      ∀ᶠ v in 𝓝 p, G (Bg.ambientConfig v) = U (v ∘ Sum.inl) (v ∘ Sum.inr) a b) →
    ∀ (a : Bg.RotPlane n → ℝ) B,
      pinBracket U (fun y => a y.2) B (p ∘ Sum.inl) (p ∘ Sum.inr) = 0 ∧
      pinBracket U B (fun y => a y.2) (p ∘ Sum.inl) (p ∘ Sum.inr) = 0

/-- e.pin.wedge, L4357–L4361. The bracket recursion uses the product rule on
the two arguments of the one-step lift. -/
def PinBracketRecurrence.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (X : TorusChain) (D : ℕ → LiftStepData n L),
    ∀ (i : Fin (J + 1)),
    (∀ (j : Fin J), j.val < i.val → ∀ a b, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep D (X.pinHistory q) j a b)) →
    ∀ (A B : LiftLabel (X.Grp i) n → ℝ),
      let fieldA := fun r => X.pinField D i A (X.pinHistory r)
      let fieldB := fun r => X.pinField D i B (X.pinHistory r)
      let F := (fun (l : Fin (J + 1)) (q : X.LocHistory J n) (a : LiftLabel (X.Grp l) n) =>
        let r := X.pinConfig q
        (-pinComm (X.pinProduct D l i q *ᵥ A) (X.pinProduct D l i q *ᵥ B) a) +
          ∑ b, (fieldA r b * liftBasisDeriv b (fun z => fieldB z (⟨l, a.1⟩, a.2)) r -
            fieldB r b * liftBasisDeriv b (fun z => fieldA z (⟨l, a.1⟩, a.2)) r))
      (∀ q, F i q = -pinComm A B) ∧
      ∀ (l : Fin J), l.val < i.val → ∀ q : X.LocHistory J n,
        F l.castSucc q = X.liftHistoryStep D q l *ᵥ F l.succ q +
          pinBracket ((D l).kernel X l) (X.pinProduct D (l + 1) i q *ᵥ A)
            (X.pinProduct D (l + 1) i q *ᵥ B) (q l.castSucc) (q l.succ)

/-- e.pin.wedge, L4362–L4368. PinDescent, PinBracketRecurrence and
Bg.WedgeBracket give the identity. x.s1011.wedge is Bg.WedgePushForward applied
to liftTensor. Smoothness is required for each coefficient. -/
def PinHistoryWedge.Stmt : Prop :=
  ∀ {n L J : ℕ} [NeZero L] (X : TorusChain) (D : ℕ → LiftStepData n L)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ), 3 ≤ n →
    X.IsCompatible g J → (∃ A : ℕ → ℝ, ∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
    (∀ (i : Fin (J + 1)), PinSmooth (X.locAction (n := n) g b β i)) →
    ∀ (i : Fin (J + 1)),
    (∀ (j : Fin J), j.val < i.val → ∀ a c, PinSmooth (fun q : Config (X.PinSite J) n =>
      X.liftHistoryStep D (X.pinHistory q) j a c)) →
    ∀ (C : X.LocHistory J n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ),
      (∀ q, PinAlternating (C q)) → X.IsLocFuture i.val C →
      (∀ a c, PinSmooth (fun q => C (X.pinHistory q) a c)) →
      ∀ q, pinDiv (X.pinHistoryAction g b β)
          (fun r => liftTensor (X.pinFieldMatrix D i (X.pinHistory r)) (C (X.pinHistory r)))
          (X.pinConfig q) =
        X.pinField D i
          (X.pinLevelDiv g b β i C q + pinInsert (X.pinTotalScore D g b β i q) (C q)) q -
          ∑ l : Fin J, if l.val < i.val then
            X.pinField D l (pinBracketTwo ((D l).kernel X l)
              (liftTensor (X.pinProduct D (l + 1) i q) (C q)) (q l.castSucc) (q l.succ)) q
          else 0

end SigmaModel

