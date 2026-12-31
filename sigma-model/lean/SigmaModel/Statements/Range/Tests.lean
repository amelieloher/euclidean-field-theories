module

public import SigmaModel.Defs.Range.Tests
public import SigmaModel.Statements.Range.Spectral
public import SigmaModel.Statements.Point.Tests
public import SigmaModel.Statements.Point.Limit

/-!
# t.range/lower, u.range.plane-pair, u.range.gradient-support
P2:L6355, L6462–6481, L6551–6555.
The local heat limit replaces the conditional wave passage at positive shift.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

/-- P2:L6353–6355, L774–782 and P1:L6273–6281.
Bridge the finite mass pairing to the scalar heat formula on smooth local pairs.
Use LinkGradient, MassPairing and the weak shifted scalar resolvent. -/
def RelaxMassPairingBridge.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ β : ℝ, 0 < β →
    let μ := torusLaw β R R n
    ∀ [IsProbabilityMeasure μ], ∀ (F G : LocalFun (Site R R) n) (f g : RangeState μ),
      f.fst =ᵐ[μ] F.val → g.fst =ᵐ[μ] G.val →
      f.snd =ᵐ[μ.prod Measure.count] (fun z => F.grad z.1 z.2) →
      g.snd =ᵐ[μ.prod Measure.count] (fun z => G.grad z.1 z.2) →
      ∀ v : ℝ, 0 ≤ v →
        FormCalc.massPairing μ v (FormCalc.funCls μ G.val) (FormCalc.funCls μ F.val) =
          relaxScalarPairing v g.fst f.fst

/-- P2:L6355, L774–782. Convert the proved RangeTests.Stmt and
FormCalc.MassPairing to the scalar heat pairing and L² graph carriers.
The common plane patch is preserved. -/
def RelaxSmallShiftTests.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C₀ c C β₀ : ℝ, 2 ≤ C₀ ∧ 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ (β z : ℝ), β₀ ≤ β → 0 ≤ z → z ≤ β / C₀ ^ 2 →
        ∃ F G : LocalFun (Site 0 0) n, RelaxCommonTestPair n a β z c C F G

/-- u.range.plane-pair, P2:L6462–6475. The bounded common observables
and bounded smooth derivatives pass through local convergence.
For v>0 use PointLocalHeatLimit at fixed v and dominated convergence
against exp(-vt); at zero use covariance. No wave smoothness needed. -/
def RelaxPlaneTests.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (a β z c C : ℝ), 0 < a → 0 < β → 0 ≤ z → z ≤ β →
    0 < c → 0 < C → ∀ (F G : LocalFun (Site 0 0) n),
    RelaxCommonTestPair n a β z c C F G →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ],
      IsPlaneLimit β μ → ∃ f g : RangeState μ,
        RelaxTestPair μ β z c C F.sites G.sites f g

/-- The smooth-test case of the mask identity used in P2:L6477–6479.
This follows directly from LocalFun.grad, including when A is empty. -/
def RelaxTestMask.Stmt : Prop :=
  ∀ {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    (μ : Measure (Config ι n)) (A : Finset ι) (G : RangeState μ),
      IsInvariantTest μ A G → ∀ X : FormL2 μ,
        ⟪G.snd, X⟫_ℂ = ⟪G.snd, formRestrict A X⟫_ℂ

end SigmaModel
