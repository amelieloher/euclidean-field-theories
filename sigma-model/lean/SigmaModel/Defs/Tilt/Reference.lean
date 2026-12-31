module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Defs.Tilt.Windows

/-!
# x.tilt.anchor, p.tilt.moments (P2:L5219–5221,L5288–5298)
Uniform small-entropy quantifiers over the Cal experiment. Here j is a reversed
level. The square lives on grid zero, at forward index J.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.Tilt

/-- The regular free tower of t.grad.scales (P2:L5461), as supplied by CompactStiffness. As a
hypothesis it is redundant: `Cal.Rules.Valid` contains the same clauses
(`Tilt.freeInput_of_valid` in `Statements/Tilt/LargeRules.lean`). -/
def FreeInput (r : Cal.Rules) : Prop :=
  r.κ₀ 0 = laplaceForm ∧ (∀ i, IsForm r.F (r.κ₀ i)) ∧
  ∃ C₀ : ℕ → Lattice → Lattice → ℝ,
    IsFreeTower (fun _ => ordinaryGrid r.φ r.L) r.κ₀ C₀

def ForLargeRules (P : Cal.Rules → Prop) : Prop :=
  Cal.ForLargeRules fun r => FreeInput r → P r

/-- P2:L4567,L5310–5312. Every seed gives a supported spin output.
As a hypothesis beside `E.Valid r` it is redundant for a valid `r`: `CalOutputSupport.proof` derives
it from the strictly positive piece weights of `Cal.Samplers.PiecesValid`. -/
def PointwiseOutputSupport {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D true) (r : Cal.Rules) : Prop :=
  ∀ (i : Fin (s.J+1)) (ω : Cal.VArray s true i),
    Cal.output (K := s.mesh) E.samplers ω ∈ Cal.outputSupport s true i r.a₂ r.cut

/-- Uniform version of the joint h,beta limit under entropy o(h²).
The fixed level j is chosen before any cutoff on beta, entropy or period.
The premise `PointwiseOutputSupport E r` follows from `E.Valid r` if `r` is valid
(`CalOutputSupport.proof`). -/
def UniformTilts (r : Cal.Rules) (H : ℝ) (j : ℕ)
    (P : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      Cal.Reference D true → j ≤ s.J → Measure (Cal.Run s true) →
      s.LevelSite true (Fin.last s.J) → ℕ → Prop) : Prop :=
  ∃ (h₀ : ℕ) (β₀ ε : ℝ), 0 < h₀ ∧ H ≤ β₀ ∧ 0 < ε ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      s.H = H → β₀ ≤ s.β → ∀ hj : j ≤ s.J,
      ∀ E : Cal.Reference D true, E.Valid r → PointwiseOutputSupport E r →
      ∀ (o : s.LevelSite true (Fin.last s.J)) (h : ℕ),
        h₀ ≤ h → 2*h ≤ s.sideAt true s.J →
      ∀ (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T],
        klDiv T E.P ≤ ENNReal.ofReal (ε*(h : ℝ)^2) →
        P s hs D E hj T o h

end SigmaModel.Tilt
