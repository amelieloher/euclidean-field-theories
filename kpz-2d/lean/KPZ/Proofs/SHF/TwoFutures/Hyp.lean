module

public import KPZ.Proofs.SHF.Stationary.Proposition.HypAll
public import KPZ.Proofs.SHF.TwoFutures.Tools
import KPZ.Proofs.SHF.Stationary.Proposition.FddTools

/-!
# Corollary 4.2: (e.hypH) with the other future as the extra family

`paper-shf/sections/04-stationary.tex:194`: Steps 3 and 4 "applied to the two futures at once".
Lemma 4.5 and the steps of the proof of Proposition 4.1 allow an arbitrary extra family `Y` jointly
with (e.hypH) (`StationaryProof.Hyp`). Here:
* `fddTendsto_reindex`: reindexing a convergent family, up to almost sure modifications;
* `hyp_congr_zero`: (e.hypH) at the time `0` only sees `ν_0`;
* `stationaryObs_tendsto_extra`: from (e.hypH) for all times jointly with `Y`, all the
  observables of Theorem A(iii) converge jointly with `Y` (`StationaryProof.stationaryObs_tendsto`
  for an arbitrary extra family).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.TwoFuturesProof

open StationaryProof

section Reindex

variable {J J' : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Reindexing**, up to almost sure modifications: if `X → Y`, then every family whose
coordinates are almost surely those of `X` (and `Y`) at the indices `σ j` converges. -/
public theorem fddTendsto_reindex {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω' → ℝ}
    (h : FddTendsto Pk X P' Y) (σ : J' → J) {X' : ∀ k, J' → Ωk k → ℝ} {Y' : J' → Ω' → ℝ}
    (hX : ∀ k j, X k (σ j) =ᵐ[Pk k] X' k j) (hY : ∀ j, Y (σ j) =ᵐ[P'] Y' j) :
    FddTendsto Pk X' P' Y' :=
  fddTendsto_congr_ae (fddTendsto_comp_index h σ) hX hY

/-- Exchanging the two parts of a joint family. -/
public theorem fddTendsto_swap {A : ∀ k, J → Ωk k → ℝ} {B : ∀ k, J' → Ωk k → ℝ} {A' : J → Ω' → ℝ}
    {B' : J' → Ω' → ℝ} (h : FddTendsto Pk (fun k => Sum.elim (A k) (B k)) P' (Sum.elim A' B')) :
    FddTendsto Pk (fun k => Sum.elim (B k) (A k)) P' (Sum.elim B' A') :=
  fddTendsto_reindex h Sum.swap (fun k j => ae_of_all _ fun ω => by rcases j with j | j <;> rfl)
    fun j => ae_of_all _ fun ω => by rcases j with j | j <;> rfl

end Reindex

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ}
  {Y : J → Ω → ℝ}

/-- (e.hypH) at the time `0` only sees `ν_0`. -/
public theorem hyp_congr_zero {ν' : ℝ≥0 → Ω → Measure Plane} (h0 : ν 0 = ν' 0)
    (hyp : Hyp S φ {0} Yk P ν Z Y) : Hyp S φ {0} Yk P ν' Z Y := by
  have e : Sum.elim Y (basicObsOn {0} ν Z) = Sum.elim Y (basicObsOn {0} ν' Z) := by
    funext j ω
    rcases j with j | q | q
    · rfl
    · have hq : q.1.1 = 0 := q.2
      simp only [Sum.elim_inr, basicObsOn, Sum.elim_inl, hq, h0]
    · rfl
  change FddTendsto _ _ _ (Sum.elim Y (basicObsOn {0} ν' Z))
  rw [← e]
  exact hyp

/-- **The convergence of Theorem A(iii) jointly with an extra family**: from (e.hypH) for all
times jointly with `Y`, the measure pairings, the heat masses and the flow pairings converge
jointly with `Y` (`StationaryProof.stationaryObs_tendsto` with an extra family). -/
public theorem stationaryObs_tendsto_extra (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    (hZ : IsRandomFlow Z) (hyp : Hyp S φ univ Yk P ν Z Y) :
    FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Yk k) (stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim Y (stationaryObs ν Z)) := by
  intro n j
  let e : Fin n → ℝ≥0 × ℝ × Plane := fun l =>
    Sum.elim (fun _ => ((0 : ℝ≥0), (0 : ℝ), (0 : Plane)))
      (Sum.elim (fun _ => ((0 : ℝ≥0), (0 : ℝ), (0 : Plane)))
        (Sum.elim (fun p => p) fun _ => ((0 : ℝ≥0), (0 : ℝ), (0 : Plane)))) (j l)
  have H := hyp_iterate (F := univ) (heatK S φ) (heatL ν)
    (fun p _ Yk Y hyp => add_heat hP hS hφ hZ p (mem_univ _) hyp) n e _ _ hyp
  let σ : Fin n → (Fin n ⊕ J) ⊕ BasicObsOn univ := fun l =>
    Sum.elim (fun jj => Sum.inl (Sum.inr jj))
      (Sum.elim (fun q => Sum.inr (Sum.inl ⟨q, mem_univ _⟩))
        (Sum.elim (fun _ => Sum.inl (Sum.inl l)) fun r => Sum.inr (Sum.inr r))) (j l)
  refine tendsto_of_pointwise H σ j (fun k i ω => ?_) (fun i ω => ?_)
  · rcases hj : j i with jj | q | p | r
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr]
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr, basicObsOn, stationaryObs]
    · simp only [σ, e, hj, Sum.elim_inl, Sum.elim_inr, stationaryObs, heatK]
    · simp only [σ, hj, Sum.elim_inr, basicObsOn, stationaryObs]
  · rcases hj : j i with jj | q | p | r
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr]
    · simp only [σ, hj, Sum.elim_inl, Sum.elim_inr, basicObsOn, stationaryObs]
    · simp only [σ, e, hj, Sum.elim_inl, Sum.elim_inr, stationaryObs, heatL]
    · simp only [σ, hj, Sum.elim_inr, basicObsOn, stationaryObs]

end KPZ.SHF.TwoFuturesProof
