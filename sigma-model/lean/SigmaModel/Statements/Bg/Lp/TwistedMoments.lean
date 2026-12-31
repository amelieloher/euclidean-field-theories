module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
# b.twisted-moments

`l.lift.moments` uses the differentiated conditional normalisation at L4111–L4117
and the expansion at L4129–L4132. Use the smooth functions of input and output as
the input algebra, and the smooth functions of the output as the output algebra.
At each fixed coefficient array the conditional density identity and input
integration by parts supply the intertwining equation. L4115 then allows
substitution of the realised output-measurable coefficients.

The normalisation proof is that of the
declaration `S1011.twisted_power`. The integer coefficients of the expansion
depend only on the moment order.
-/

@[expose] public section

namespace SigmaModel.Bg.TwistedMoments

/-- The output derivative annihilates the normalisation and hence every positive twisted power. -/
def Normalization : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (X : Derivation ℝ A A) (Y : Derivation ℝ B B) (Z : A) (E : A →ₗ[ℝ] B),
    E 1 = 1 → (∀ g, E (X g - Z * g) = Y (E g)) →
    ∀ p : ℕ, E ((fun g => X g - Z * g)^[p + 1] 1) = 0

/-- Each correction is a product of derivatives of the score. A derivative of order `h`
has weight `h + 1`. At least one factor is differentiated, so a correction has at most
`p - 2` undifferentiated score factors. -/
def Expansion : Prop :=
  ∀ p : ℕ, ∃ terms : List (ℤ × List ℕ),
    (∀ term ∈ terms, (term.2.map (· + 1)).sum = p ∧ ∃ h ∈ term.2, 0 < h) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] (X : Derivation ℝ A A) (Z : A),
      (fun g => X g - Z * g)^[p] 1 =
        (-Z) ^ p + (terms.map fun term =>
          (term.1 : A) * (term.2.map fun h => ((fun g => X g)^[h]) Z).prod).sum

def Stmt : Prop := Normalization ∧ Expansion

end SigmaModel.Bg.TwistedMoments
