module

public import Phi44.Proofs.S7b.Ord5.LocalJets
public import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Error coefficients and the final size cutoff

The quartic error coefficient is normalized by ε². Its limiting value
is proportional to ς² (paper lines 1485 and 1503). The curvature error
vanishes at size zero.
-/

namespace Phi44.Proofs.Ord24

/-- Curvature error coefficient from Step 4. -/
@[expose] public noncomputable def curvatureCost (K : AdmConstants) (C ε : ℝ) : ℝ :=
  let L := ordFiveLocalCost K.ϱ'
  let d := K.Λ * L
  let a := K.Λ' * ε ^ 2 * L
  let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
  let q := t + a
  (C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a) + C * a) * convexExpMass K.ϱ +
    C * L ^ 2 * convexExpMass K.ϱ / 2 * ε ^ 2

/-- The nonvanishing coefficient of the base-energy contribution to
the normalized quartic error. -/
@[expose] public noncomputable def baseQuarticCost (ρ' Λ C : ℝ) : ℝ :=
  C * Λ * (ordFiveLocalCost ρ') ^ 2 * convexExpMass (4 * ρ')

/-- The quartic error from Step 5 divided by the size squared, with
its continuous extension to zero. -/
@[expose] public noncomputable def quarticCost (K : AdmConstants) (C B Q ε : ℝ) : ℝ :=
  let L := ordFiveLocalCost K.ϱ'
  let d := K.Λ * L
  let a := K.Λ' * L
  let t := (K.ς ^ 2 + ε) * L
  let q := t + a
  (C * (q * d * t) * ε ^ 2 + C * (d * t) + C * (a * t) * ε ^ 2 + C * (q * a) * ε ^ 2 +
      (C * ((2 + K.Λ') * L ^ 3 + 2 * L ^ 2) / 2) * ε) * convexExpMass (4 * K.ϱ') +
    (4 * Real.exp (2 * B) * (convexExpMass K.ϱ') ^ 2) * √ε * Q

public theorem curvatureCost_continuous (K : AdmConstants) (C : ℝ) :
    Continuous (curvatureCost K C) := by
  unfold curvatureCost
  fun_prop

public theorem curvatureCost_zero (K : AdmConstants) (C : ℝ) :
    curvatureCost K C 0 = 0 := by
  norm_num [curvatureCost]

public theorem quarticCost_continuous (K : AdmConstants) (C B Q : ℝ) :
    Continuous (quarticCost K C B Q) := by
  unfold quarticCost
  fun_prop

public theorem quarticCost_zero (K : AdmConstants) (C B Q : ℝ) :
    quarticCost K C B Q 0 = baseQuarticCost K.ϱ' K.Λ C * K.ς ^ 2 := by
  norm_num [quarticCost, baseQuarticCost]
  ring

/-- The normalized error recovers the raw coefficient of the
quartic decomposition after multiplication by ε². -/
public theorem quarticCost_scale (K : AdmConstants) (C B Q ε : ℝ) :
    let L := ordFiveLocalCost K.ϱ'
    let d := K.Λ * L
    let a := K.Λ' * ε ^ 2 * L
    let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
    let q := t + a
    (C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a) +
        (C * ((2 + K.Λ') * L ^ 3 + 2 * L ^ 2) / 2) * ε ^ 3) * convexExpMass (4 * K.ϱ') +
      (4 * Real.exp (2 * B) * (convexExpMass K.ϱ') ^ 2) * (ε ^ 2 * √ε) * Q =
      quarticCost K C B Q ε * ε ^ 2 := by
  dsimp only [quarticCost]
  ring

end Phi44.Proofs.Ord24
