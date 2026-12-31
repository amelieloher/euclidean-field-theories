module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Proofs.SHF.Stationary.Proposition.Step5Obs
import KPZ.Proofs.SHF.LimitProps.Law

/-!
# Step 5 of Proposition 4.1: the identities in law pass to the limit

`paper-shf/sections/04-stationary.tex:166-170`: "the identity in law … holds for every `k`, and it
passes to the limit by (iii)". If the observables of `(ν^{(k)}, Z^{(k)})` converge in
finite-dimensional law to those of `(ν, Z)`, and for every `k` the moved observables have the law
of the observables, then so do the moved limit observables:

* `sameFddLaw_shifted_limit`: `shiftedMeasures R s z` and `translate s z` (P4.1(vi) for `z = 0`,
  P4.1(vii) translations for `s = 0`), given `∫ p_{R²}(z - x) ν_s(dx) > 0` almost surely;
* `sameFddLaw_rotated_limit`: images under a linear isometry (P4.1(vii)).
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace KPZ.SHF.StationaryProof

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {νk : ∀ k, ℝ≥0 → Ωk k → Measure Plane} {Zk : ∀ k, Flow (Ωk k)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}

/-- **Stationarity modulo scalars and translations pass to the limit.** -/
public theorem sameFddLaw_shifted_limit
    (hconv : FddTendsto Pk (fun k => stationaryObs (νk k) (Zk k)) P (stationaryObs ν Z))
    (R : ℝ) (s : ℝ≥0) (z : Plane) (hpos : ∀ᵐ ω ∂P, 0 < (heatMass (R ^ 2) (ν s ω) z).toReal)
    (hk : ∀ k, SameFddLaw (Pk k) (stationaryObs (shiftedMeasures R s z (νk k)) (translate s z (Zk k)))
      (Pk k) (stationaryObs (νk k) (Zk k))) :
    SameFddLaw P (stationaryObs (shiftedMeasures R s z ν) (translate s z Z)) P
      (stationaryObs ν Z) := by
  have h1 : FddTendsto Pk
      (fun k => stationaryObs (shiftedMeasures R s z (νk k)) (translate s z (Zk k))) P
      (stationaryObs (shiftedMeasures R s z ν) (translate s z Z)) := by
    simp only [stationaryObs_shifted]
    exact fddTendsto_scaleBy hconv (massIndex R s z) (shiftIndex s z) massFlag hpos
  exact LimitProps.sameFddLaw_of_fddTendsto h1 hconv hk

/-- **The lattice isometries pass to the limit.** -/
public theorem sameFddLaw_rotated_limit
    (hconv : FddTendsto Pk (fun k => stationaryObs (νk k) (Zk k)) P (stationaryObs ν Z))
    (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hk : ∀ k, SameFddLaw (Pk k)
      (stationaryObs (fun t ω => (νk k t ω).map A) (rotate A (Zk k)))
      (Pk k) (stationaryObs (νk k) (Zk k))) :
    SameFddLaw P (stationaryObs (fun t ω => (ν t ω).map A) (rotate A Z)) P
      (stationaryObs ν Z) := by
  have h1 : FddTendsto Pk
      (fun k => stationaryObs (fun t ω => (νk k t ω).map A) (rotate A (Zk k))) P
      (stationaryObs (fun t ω => (ν t ω).map A) (rotate A Z)) := by
    simp only [stationaryObs_rotated]
    exact LimitProps.fddTendsto_comp hconv (rotIndex A)
  exact LimitProps.sameFddLaw_of_fddTendsto h1 hconv hk

end KPZ.SHF.StationaryProof
