/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7) and the helper files in `Formal`
(SpecialUnitary, Simple, Slope); nothing is copied from them.
-/
import YMFlowBridge.Defs.Read
import Simple
import Slope

/-!
# T0. Group facts

The group facts: "for N ≥ 2 and G = YM.HS.SU.group (N−2): (a) G.Simple; (b) G.slopeConstant = 11N²/(12π²);
(c) colorMat is an isometry from color coordinates onto su(N) with the inner product −N⁻¹ Re tr(XY);
(d) Gauge.price u = 1 − Re tr(u)/N and Gauge.chord u = (2 price u)^{1/2}; (e) the Haar probability of G
corresponds to the Haar probability of SU(N) under the matrix isomorphism."
A-correspondence.tex:6: "The group $\SU$, $N\ge2$, in its defining representation is of this kind ... the
coefficient is $\kappa=\nf{11N^2}{12\pi^2}$."

Every statement is for `N = n + 2`. (a) and (b) are `YM.HS.SU.simple` and `YM.HS.SU.slope` of the helper files
(standard axioms only); (c)–(e) are new.
-/

noncomputable section

namespace Bridge

open YMFlow MeasureTheory

/-- **T0(a).** The Lie algebra of `SU(n+2)` is simple and not abelian, in OpenAI's sense. -/
def T0a.Stmt : Prop := ∀ n : ℕ, (G n).Simple

/-- **T0(b).** OpenAI's one-loop coefficient of `SU(n+2)` is the Core's `κ = 11N²/(12π²)` (
A-correspondence.tex:6). -/
def T0b.Stmt : Prop := ∀ n : ℕ, (G n).slopeConstant = kappa (n + 2)

/-- **T0(c).** OpenAI's colour coordinates (`EuclideanSpace ℝ ColorIndex`) are carried by `colorMat` isometrically
onto the Core's Lie algebra `Lie (n+2)` with the inner product `-N⁻¹ Re tr(XY)`, and OpenAI's
exponential `lieExp` is the Core's `expSU` in these coordinates. -/
def T0c.Stmt : Prop :=
  ∀ n : ℕ, ∃ e : (G n).Color ≃ₗᵢ[ℝ] Lie (n + 2),
    (∀ c, (e c).mat = (G n).colorMat c) ∧ ∀ c, fromEl ((G n).lieExp c) = expSU (e c)

/-- **T0(d).** `price` and `chord` are the Core's `ρ` and `|·|`. -/
def T0d.Stmt : Prop :=
  ∀ (n : ℕ) (V : SU (n + 2)), (G n).price (toEl V) = rho V ∧ (G n).chord (toEl V) = absSU V

/-- **T0(e).** The Haar probability of `SU(n+2)` is carried by `toEl` to OpenAI's `probHaar`, and the product over
the links of a torus by `read` to OpenAI's `prior`. -/
def T0e.Stmt : Prop :=
  ∀ n : ℕ, (haarSU (n + 2)).map toEl = (G n).probHaar ∧
    ∀ L : ℕ+, (haarField (N := n + 2) L).map read = YM.Wilson.prior (G n) L

end Bridge
