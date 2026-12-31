module

public import SigmaModel.Defs.Lift.Products
public import SigmaModel.Defs.Point.Prediction

/-!
# e.point.weak and e.point.project (L7541–L7556, L7560–L7566, L7580–L7587)

Use the existing rotation coordinates, product of lifts, and forward hat. A column is frozen
in the score at each lower step, and the accumulated score is linear in the original array.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

noncomputable section

/-- The coefficients of `U_y q_yᵀ - q_y U_yᵀ` in the lift planes. -/
def pointRotation {ι : Type*} {n : ℕ} (q : Config ι n) (U : ι → Amb n)
    (a : LiftLabel ι n) : ℝ :=
  U a.1 a.2.1.2 * (q a.1 : Amb n) a.2.1.1 - (q a.1 : Amb n) a.2.1.2 * U a.1 a.2.1.1

namespace TorusChain

variable (X : TorusChain) {n J : ℕ}

/-- `𝒰_{h,i} A` at one history. -/
def pointLiftedArray {L : ℕ} [NeZero L] (D : ℕ → LiftStepData n L)
    (q : X.LocHistory J n) (h i : ℕ) (hi : h ≤ i)
    (A : LiftLabel (X.Grp i) n → ℝ) : LiftLabel (X.Grp h) n → ℝ :=
  X.liftHistoryProduct D h (i - h) q *ᵥ
    (Eq.mp (congrArg (fun k => LiftLabel (X.Grp k) n → ℝ)
      (show i = h + (i - h) by omega)) A)

/-- The copy to level zero with the canonical equality `0 + i = i`. -/
def pointCopiedArray (g : ℕ → StepGrid) (i : ℕ)
    (A : LiftLabel (X.Grp i) n → ℝ) : LiftLabel (X.Grp 0) n → ℝ :=
  X.liftCopy g 0 i *ᵥ
    (Eq.mp (congrArg (fun k => LiftLabel (X.Grp k) n → ℝ) (Nat.zero_add i).symm) A)

/-- The averaged microscopic rotation, for either the product of lifts or the copy. -/
def pointLifted {i : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (K : X.LocHistory J n → (LiftLabel (X.Grp i) n → ℝ) → LiftLabel (X.Grp 0) n → ℝ)
    (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (q : Config (X.Grp 0) n) (x : X.Grp 0) : Amb n :=
  WithLp.toLp 2 fun k => X.liftHat g b
    (fun h => liftGenerator (K h (A h)) x (h 0 x) k) q

/-- `𝓔_i(A)`, with each lower step applied to the lifted array at its output,
holding that array fixed in `liftError`. The sum is empty at depth zero. -/
def pointLiftErrors {L : ℕ} [NeZero L] (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (D : ℕ → LiftStepData n L)
    (i : ℕ) (hi : i ≤ J) (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (q : X.LocHistory J n) : ℝ :=
  ∑ h : Fin i, X.liftHistoryError (J := J) D g b β ⟨h.val, by omega⟩
    (fun v => X.pointLiftedArray D v (h.val + 1) i (by omega) (A v)) q

end TorusChain

/-- The reverse law at depth `i`, using the marginal if the history ends there. -/
def pointInputLaw (X : TorusChain) {n J : ℕ}
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : ℕ) (q : X.LocHistory J n) :
    Measure (Config (X.Grp i) n) :=
  if h : i < J then X.locBelow g b β i (q ⟨i + 1, by omega⟩)
  else X.locMarginal g b β i

/-- Conditional weak identity (e.point.weak), L7559–L7566. Complex tests extend
the real identity componentwise. The two first factors are real. -/
def PointWeakIdentity {n R : ℕ} (β : ℝ) (Q : Finset (Site R R))
    (μ : Measure (Config (Site R R) n)) (f e : Config (Site R R) n → ℝ)
    (V : Config (Site R R) n → Site R R → Amb n) : Prop :=
  ∀ᵐ η ∂μ, ∀ G : LocalFun Q n,
    let ν := condLaw β Q η
    (∫ q, (f (glue Q q η) : ℂ) * G.val q ∂ν) =
      (∫ q, ∑ x : Q, ∑ k, (V (glue Q q η) x k : ℂ) * G.grad q x k ∂ν) -
        ∫ q, (e (glue Q q η) : ℂ) * G.val q ∂ν

end

end SigmaModel
