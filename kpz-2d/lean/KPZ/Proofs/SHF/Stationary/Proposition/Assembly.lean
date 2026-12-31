module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Proofs.SHF.Stationary.Proposition.EvolNumbers
public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedClose
import KPZ.Proofs.SHF.Stationary.Proposition.Core
import KPZ.Proofs.SHF.Stationary.Proposition.DelayedLimit
import KPZ.Proofs.SHF.Stationary.Proposition.DelayedRemoval
import KPZ.Proofs.SHF.Stationary.Proposition.RegularitySup
import KPZ.Proofs.SHF.Stationary.Proposition.Step5
import KPZ.Proofs.SHF.Stationary.Proposition.Tight
import KPZ.Proofs.SHF.Stationary.Pieces
import KPZ.Proofs.SHF.Stationary.Torus.Identities

/-!
# Proposition 4.1 (the stationary measure): Step 5 and the assembly

`paper-shf/sections/04-stationary.tex:31-53` (statement), Step 5 `:166-170`, Step 6 `:172-192`.

* `StationaryProof.step5`: (vi) stationarity modulo scalars and (vii) the symmetries for limit
  data along a strictly increasing `φ`. For every `k` the identities hold in law at the torus level
  (`TorusProof.sameFddLaw_shift`, `sameFddLaw_translate`, `sameFddLaw_rotate`), and they pass to
  the limit by (iii) (`sameFddLaw_shifted_limit`, `sameFddLaw_rotated_limit`) since the heat
  masses of the limit measures are almost surely positive (`ae_heatMass_all`).
* `StationaryProof.SecondLimit η`: the second limit of (iv) for the limit data of
  `StationaryProof.core`.
* `KPZ.SHF.stationary_of`: `Stationary.Stmt` from the second limit of (iv): `core` (Steps 1, 3,
  4), the tightness (`StationaryProof.tight`) and Step 5.
* `KPZ.SHF.stationary_of_removal`: `Stationary.Stmt` from the delayed-noise removal bound of
  Step 6 (`DelayedRemovalBound`), by `second_limit_of`.
* `KPZ.SHF.stationary`: `Stationary.Stmt` unconditionally, with the removal bound
  `StationaryProof.delayedRemovalBound` (`DelayedRemoval.lean`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF

namespace StationaryProof

variable {η : Mollifier}

/-- **Step 5 of Proposition 4.1**: (vi) stationarity modulo scalars and (vii) the symmetries for
limit data along a strictly increasing `φ` (`04-stationary.tex:166-170`). -/
public theorem step5 {S : StationarySequence η (unitLength η (thetaStar η))} (hS : IsSeq S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
    (hconv : FddTendsto (fun k => S.P (φ k))
      (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
      (stationaryObs ν Z)) :
    (∀ s : ℝ≥0, SameFddLaw P (stationaryObs (shiftedMeasures (unitLength η (thetaStar η)) s 0 ν)
      (translate s 0 Z)) P (stationaryObs ν Z)) ∧
    (∀ z : Plane, SameFddLaw P (stationaryObs (shiftedMeasures (unitLength η (thetaStar η)) 0 z ν)
      (translate 0 z Z)) P (stationaryObs ν Z)) ∧
    (∀ A : Plane ≃ₗᵢ[ℝ] Plane, (∀ x ∈ lattice 1, A x ∈ lattice 1) →
      SameFddLaw P (stationaryObs (fun t ω => (ν t ω).map A) (rotate A Z)) P
        (stationaryObs ν Z)) := by
  have hR : 0 < unitLength η (thetaStar η) ^ 2 := by
    rw [unitLength_thetaStar]
    norm_num
  have hpos (s : ℝ≥0) (z : Plane) : ∀ᵐ ω ∂P,
      0 < (heatMass (unitLength η (thetaStar η) ^ 2) (ν s ω) z).toReal := by
    filter_upwards [ae_heatMass_all (thetaStar η) S hφ hconv s] with ω hω
    exact ENNReal.toReal_pos (hω _ hR z).1.ne' (hω _ hR z).2.ne
  refine ⟨fun s => sameFddLaw_shifted_limit hconv _ s 0 (hpos s 0) fun k => ?_,
    fun z => sameFddLaw_shifted_limit hconv _ 0 z (hpos 0 z) fun k => ?_,
    fun A hA => sameFddLaw_rotated_limit hconv A fun k => ?_⟩
  · obtain ⟨-, hlt, hdl⟩ := side_facts hS (φ k)
    exact TorusProof.sameFddLaw_shift (S.eps_pos _) (S.v_pos _).le hdl hlt hR (S.white _)
      (S.stationary _) s
  · obtain ⟨-, hlt, hdl⟩ := side_facts hS (φ k)
    exact TorusProof.sameFddLaw_translate (S.eps_pos _) (S.v_pos _).le hdl hlt hR (S.white _)
      (S.stationary _) z
  · obtain ⟨-, hlt, hdl⟩ := side_facts hS (φ k)
    exact TorusProof.sameFddLaw_rotate (S.eps_pos _) (S.v_pos _).le hdl hlt hR (S.white _)
      (S.stationary _) A hA

/-- **The second limit of Proposition 4.1(iv)** (Step 6, `04-stationary.tex:172-192`) for the
limit data of `core`: a random flow `Z`, locally finite measures `ν_t` and (e.hypH) along `φ` for
all times; then `ν_s •_ς Z_{s,t} → ν_t` vaguely in probability as `ς → 0+`, for `s < t`. -/
public def SecondLimit (η : Mollifier) : Prop :=
  ∀ (S : StationarySequence η (unitLength η (thetaStar η))), IsSeq S →
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω),
    IsRandomFlow Z → (∀ t ω, IsLocallyFiniteMeasure (ν t ω)) →
    Hyp S φ univ (J := Empty) (fun _ => Empty.elim) P ν Z Empty.elim →
    ∀ s t : ℝ≥0, s < t →
      VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z s t ω)) (𝓝[>] 0) (ν t)

/-- The second limit of (iv) from the delayed-noise removal bound (`second_limit_of`). -/
public theorem secondLimit_of (hrem : DelayedRemovalBound η) : SecondLimit η := by
  intro S hS φ hφ Ω _ P _ ν Z hZ hlf hyp s t hst
  exact second_limit_of hrem pieces hS hφ (mem_univ s) (mem_univ t) hZ hyp hst (hlf t)

end StationaryProof

open StationaryProof

/-- **Proposition 4.1 (The stationary measure)** (`04-stationary.tex:31-53`), given the second
limit of (iv) (Step 6): tightness, and along a further subsequence of every subsequence the limit
data with (iii)-(vii). -/
public theorem stationary_of (h : ∀ η, SecondLimit η) : Stationary.Stmt := by
  intro η S hv hside
  have hS : IsSeq S := ⟨hv, hside⟩
  have hR : unitLength η (thetaStar η) ≠ 0 := by
    rw [unitLength_thetaStar]
    exact one_ne_zero
  refine ⟨tight hR S, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, Ω, mΩ, P, hP, ν, Z, Ψ, hZ, hlf, hyp, hlim, hmeas, hind, hev, hevae, hfirst,
    hpast⟩ := core pieces hS hφ
  have h5 := step5 hS (hφ.comp hψ) hlim.2.2
  exact ⟨ψ, hψ, Ω, mΩ, P, hP, ν, Z, Ψ, hlim, hmeas, hind, hev, hevae,
    fun s t hst => ⟨hfirst s t hst, h η S hS (φ ∘ ψ) (hφ.comp hψ) Ω P ν Z hZ hlf hyp s t hst⟩,
    hpast, h5.1, h5.2.1, h5.2.2⟩

/-- **Proposition 4.1**, conditional on the delayed-noise removal bound of Step 6
(`DelayedRemovalBound`, the bound 2 of `04-stationary.tex:176-184`). -/
public theorem stationary_of_removal (hrem : ∀ η, DelayedRemovalBound η) : Stationary.Stmt :=
  stationary_of fun η => secondLimit_of (hrem η)

/-- **Proposition 4.1 (The stationary measure)** (`04-stationary.tex:31-53`), unconditionally. -/
public theorem stationary : Stationary.Stmt :=
  stationary_of_removal delayedRemovalBound

end KPZ.SHF
