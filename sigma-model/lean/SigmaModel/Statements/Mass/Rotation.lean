module

public import SigmaModel.Defs.Mass.Tests
public import SigmaModel.Statements.Mass.Local
public import SigmaModel.Defs.Screen.Profiles

/-!
# e.mass.tests (L6300–L6306, L6308–L6340)

The exterior weight is a bounded measurable function on the complement of the box.
The form derivative is read in the real closed graph at unit speed.
-/

@[expose] public section

open MeasureTheory SigmaModel.FormCalc
open scoped InnerProductSpace

namespace SigmaModel

/-- Rotation score control before pairing with a graph-domain function,
L6308–L6317. Use the disjoint trials, `ScreenBallEnergy.Stmt`, and the
form-calculus score. Conditional score norms are measurable by the fibred
form calculus. -/
def MassTestScoreEnergy.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧
  ∀ (β : ℝ) (B : ℕ → ℝ) (j k R : ℕ) [NeZero R], 0 < β → 0 < B j →
    1 ≤ k → 64 ≤ L ^ k → 4 * (L ^ k * L ^ j + 2) ≤ R →
    MassTraceControl n L j R β 2 K B →
    ∀ (o : Site R R) (a : Fin n × Fin n), a ∈ planes n →
    let ℓ := L ^ j
    let M := L ^ k * ℓ
    let X := massRotationBox o ℓ M
    let A := planeGen a.1 a.2
    let E := fun η : Config (Site R R) n =>
      let ν := condLaw β X η
      let S := funCls (𝕜 := ℝ) ν fun q =>
        screenBoxScore β X A (massRotationProfile o ℓ M) (glue X q η)
      ⟪S, (minPair (extGraph ℝ ν (fun _ => (ℓ : ℝ) / Real.sqrt β) 0) S).fst⟫_ℝ
    Integrable E (torusLaw β R R n) ∧ (∫ η, E η ∂torusLaw β R R n) ≤ C * (B j / k)

/-- e.mass.tests, the first bound at L6304–L6305 and L6318.
Use conditional Cauchy–Schwarz and `MassTestScoreEnergy.Stmt` at speed ℓ. -/
def MassTestScoreBound.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j k R : ℕ) [NeZero R], 0 < β → 1 ≤ B j →
      1 ≤ k → 64 ≤ L ^ k → 4 * (L ^ k * L ^ j + 2) ≤ R →
      MassTraceControl n L j R β 2 K B →
      MassRotationEstimate n R β (L ^ j) (L ^ k * L ^ j) (fun f d =>
        C * Real.sqrt (B j / k) * (f + (L : ℝ) ^ j / Real.sqrt β * d))

/-- e.mass.tests, the second bound at L6306 and L6320–L6340.
Use telescoping over nested tile averages and conditional adjunction.
The weight is fixed on every tile and the exterior derivative vanishes on gradients. -/
def MassTestResidualBound.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ K slope : ℝ, 0 < K → 0 < slope →
    ∃ C : ℝ, 0 < C ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j k R : ℕ) [NeZero R], 0 < β → 1 ≤ B j →
      1 ≤ k → 64 ≤ L ^ k → 4 * (L ^ k * L ^ j + 2) ≤ R →
      (∀ i ≤ j, 0 < B i ∧ B i ≤ B j + slope * (j - i : ℕ)) →
      MassTraceControl n L j R β 2 K B →
      MassRotationEstimate n R β (L ^ j) (L ^ k * L ^ j) (fun _ d =>
        C * (L ^ k * L ^ j : ℕ) * Real.sqrt (B j / β) * d)

/-- Both estimates in e.mass.tests, L6303–L6306, for use in the same trial. -/
def MassTests.Stmt : Prop := MassTestScoreBound.Stmt ∧ MassTestResidualBound.Stmt

end SigmaModel



