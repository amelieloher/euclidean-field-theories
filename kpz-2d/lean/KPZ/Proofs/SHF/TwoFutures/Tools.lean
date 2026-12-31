module

public import KPZ.Defs.SHF.Stationary

/-!
# Corollary 4.2: almost sure modifications of the observables

Convergence in finite-dimensional law only sees laws, so it is unchanged when every coordinate is
modified on a null set (`fddTendsto_congr_ae`); the observables of Theorem A(iii) and of (e.hypH)
are unchanged on a null set when the measures (at each time) and the kernels (at nonnegative
times, on one null set) are (`stationaryObs_ae_congr`, `basicObsOn_ae_congr`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace KPZ.SHF.TwoFuturesProof

section Fdd

variable {J : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Almost sure modifications** do not change the convergence in finite-dimensional law. -/
public theorem fddTendsto_congr_ae {X X' : ∀ k, J → Ωk k → ℝ} {Y Y' : J → Ω' → ℝ}
    (h : FddTendsto Pk X P' Y) (hX : ∀ k j, X k j =ᵐ[Pk k] X' k j)
    (hY : ∀ j, Y j =ᵐ[P'] Y' j) : FddTendsto Pk X' P' Y' := by
  intro n j
  refine (h n j).congr (fun k => ?_) ?_
  · filter_upwards [ae_all_iff.2 fun i => hX k (j i)] with ω hω
    funext i
    exact hω i
  · filter_upwards [ae_all_iff.2 fun i => hY (j i)] with ω hω
    funext i
    exact hω i

end Fdd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν ν' : ℝ≥0 → Ω → Measure Plane}
  {Z Z' : Flow Ω}

/-- The observables of Theorem A(iii) under almost sure modifications. -/
public theorem stationaryObs_ae_congr (hν : ∀ t, ν t =ᵐ[P] ν' t)
    (hZ : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → Z s t ω = Z' s t ω) (j : StationaryObs) :
    stationaryObs ν Z j =ᵐ[P] stationaryObs ν' Z' j := by
  rcases j with q | q | q
  · filter_upwards [hν q.1] with ω h
    simp only [stationaryObs, Sum.elim_inl, h]
  · filter_upwards [hν q.1] with ω h
    simp only [stationaryObs, Sum.elim_inl, Sum.elim_inr, h]
  · filter_upwards [hZ] with ω h
    simp only [stationaryObs, Sum.elim_inr, flowPairings, pairing, h _ _ q.2]

/-- The observables of (e.hypH) under almost sure modifications. -/
public theorem basicObsOn_ae_congr {F : Set ℝ≥0} (hν : ∀ t ∈ F, ν t =ᵐ[P] ν' t)
    (hZ : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → Z s t ω = Z' s t ω) (j : BasicObsOn F) :
    basicObsOn F ν Z j =ᵐ[P] basicObsOn F ν' Z' j := by
  rcases j with q | q
  · filter_upwards [hν q.1.1 q.2] with ω h
    simp only [basicObsOn, Sum.elim_inl, h]
  · filter_upwards [hZ] with ω h
    simp only [basicObsOn, Sum.elim_inr, flowPairings, pairing, h _ _ q.2]

end KPZ.SHF.TwoFuturesProof
