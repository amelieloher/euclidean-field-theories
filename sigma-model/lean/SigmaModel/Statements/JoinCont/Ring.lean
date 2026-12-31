module

public import SigmaModel.Defs.JoinCont.Annulus

/-! # C2, P2:L4158–4219, referee repairs 4–5
The collar has width strictly less than its supporting band. The crude
form fixes the strip and closeness before enlarging the energy tolerance.
-/

@[expose] public section

namespace SigmaModel

/-- Ring-or-release, with radius independent of the particular field.
Local unit disk bounds only near the annulus are needed. -/
def JoinContRingOrRelease.Stmt : Prop :=
  ∀ G α a : ℝ, 1 ≤ G → 0 < α → α ≤ 1 → 1 ≤ a →
    ∃ b : ℝ, a < b ∧ ∀ R : ℝ, b < R →
    ∀ v : JoinContField, JoinContRegular R v →
    (∀ z ∈ joinContAnnulus a b, joinContEnergy v (Metric.closedBall z 1) ≤ G) →
    ∀ (c : Sph 3) (ν : ℝ), 0 < ν → ν ≤ α / 4 →
    ∃ w p, JoinContHomotopy R (joinContAnnulus a b)
      (joinContEnergy v (joinContDisk R) + α) v w p ∧
      (joinContEnergy w (joinContDisk R) ≤ joinContEnergy v (joinContDisk R) - ν ∨
        ∃ r, a < r ∧ r < b ∧ JoinContCollar w r c)

/-- Crude C2 with a fixed outer radius and arbitrary large excess. -/
def JoinContCrudeRing.Stmt : Prop :=
  ∀ a G : ℝ, 1 ≤ a → 1 ≤ G →
    ∃ F : ℝ, 0 < F ∧ ∀ R : ℝ, Real.exp 4 * a < R →
    ∀ v : JoinContField, JoinContRegular R v →
    (∀ z ∈ joinContAnnulus a (Real.exp 4 * a),
      joinContEnergy v (Metric.closedBall z 1) ≤ G) →
    ∀ c : Sph 3, ∃ w p r, a < r ∧ r < Real.exp 4 * a ∧
      JoinContHomotopy R (joinContAnnulus a (Real.exp 4 * a))
        (joinContEnergy v (joinContDisk R) + F) v w p ∧ JoinContCollar w r c

/-- C2 collar smoothing, referee item 4. The estimate includes both
precomposition with the mollified radial maps and the normalized interpolation. -/
def JoinContCollarCost.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R ρ s B ε : ℝ,
    0 < s → s < 1 / 16 → 1 ≤ B → 0 < ε → ε ≤ 1 / 12 →
    Real.exp (ρ + 4 * s) < R →
    ∀ (v : JoinContField) (c : Sph 3), JoinContRegular R v →
    joinTraceDefect v c ρ 0 ≤ ε → joinTraceEnergy v ρ ≤ 256 * B →
    joinContEnergy v (joinContBand ρ s) ≤ 1024 * s * B →
    ∃ p w, JoinContHomotopy R (joinContBand ρ s)
      (joinContEnergy v (joinContDisk R) + C * (s * B + ε ^ 2 / s)) v w p ∧
      JoinContCollar w (Real.exp ρ) c

end SigmaModel

