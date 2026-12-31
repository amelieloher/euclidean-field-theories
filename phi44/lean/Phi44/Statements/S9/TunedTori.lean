module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.P1.Critical

/-!
# Theorem 9.4 (`t.crit`, paper line 2858), part B: the tuned tori
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44

/-- **Theorem 9.4, part B** (`t.crit`, paper `phi44.tex` lines 2858–2870, proof 2800–2834): (i) and the convergence of the
tuned tori in (iv). Part A is `Phi44.CriticalPoint.Stmt`.

Paper: "(i) `λ_M → λ_c` as `M → ∞`. … (iv) The Gibbs measures on the tuned tori converge locally, with all moments, to the
tempered Gibbs measure at `λ_c`, which is mixing."

Objects. The setup `D : TunedSetup` and the tuned torus of depth `M` (side `D.side M = Q b^M`) of
`Phi44.Defs.S9.TunedFlow`. The tuned masses are not chosen; the statement holds for every
family `lam` with `IsTunedMass … (lam M)` at every `M ≥ 1` (Theorem 8.15, `Phi44.TunedMass.Stmt`, asserts that
the tuned mass exists and is unique, so such a family exists and is unique at `M ≥ 1`). This is stronger than the form over
`T : TunedFlow D g` (apply it to `T.lam`, `T.isTunedMass`), and it is the form that the proof of Proposition 9.5 needs, which
uses this theorem before the limits of the coordinates are known (line 2940). The Gibbs measure `torusGibbs L λ_M g`
(`= T.gibbs M`) is read on `ℤ⁴` through `torusLaw` (periodic fields, line 2705). `λ_c` is `criticalMass g` and the limit is
`criticalLaw g` (Part I); part A states that it is the tempered Gibbs measure at `λ_c`, and that it is mixing.

`IsTunedMass` reads `flowEnergy` and the statement reads `torusGibbs` at the side `levelSide Q b M 0`; for
`g > 0` and every mass these are the paper's objects by `Phi44.FlowDomain.Stmt`. `ConvergesLocallyWithMoments`
contains the integrability of the tested functions.

Order of the constants: `TunedSetup.Eventually` (`κ`, unused here; `b` odd and large,
`θ` small, `Q` with `Q² ≥ b²/θ`, then `C̄`, `K'` large), then `g` small. The constants of Section 7.2, `K` and `A` do not appear
in the objects and are fixed inside the proof. The limit does not depend on the setup. -/
def TunedTori.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ lam : ℕ → ℝ, (∀ M : ℕ, 1 ≤ M → IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (lam M)) →
      Tendsto lam atTop (𝓝 (criticalMass g)) ∧
      ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (lam M) g)) (criticalLaw g)

/-- Part B read for a tuned flow `T` (the form of Sections 10–14). -/
theorem TunedTori.Stmt.tunedFlow {D : TunedSetup} {g : ℝ}
    (h : ∀ lam : ℕ → ℝ, (∀ M : ℕ, 1 ≤ M → IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (lam M)) →
      Tendsto lam atTop (𝓝 (criticalMass g)) ∧
      ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (lam M) g)) (criticalLaw g))
    (T : TunedFlow D g) :
    Tendsto T.lam atTop (𝓝 (criticalMass g)) ∧
      ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g) :=
  h T.lam T.isTunedMass

end Phi44
