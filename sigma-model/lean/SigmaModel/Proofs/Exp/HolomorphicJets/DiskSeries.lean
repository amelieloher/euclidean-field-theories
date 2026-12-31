module

public import SigmaModel.Proofs.Exp.HolomorphicJets.TupleSeries
public import SigmaModel.Proofs.Exp.HolomorphicJets.LogDomain

/-! The fixed-step disk estimates for HolomorphicJetOutput, L6982 and L7030–L7037. -/

public section

namespace SigmaModel.HolomorphicJets

open Filter Bg.Polymer

theorem disk_series {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X₀ : StepData) (T : Periods G) (T' : Periods G')
    (F : ℂ → TermFamily ℂ n G) (k : ℂ → WeightFamily ℂ n G) (U : Set ℂ) (r : ℕ)
    (hU : IsOpen U) :
    let X : ℂ → StepOn ℂ n G G' := fun z => ⟨X₀, T, T', F z, k z⟩
    (∀ z ∈ U, TupleDomain (X z) r) →
    (∀ C V, DifferentiableOn ℂ (fun z => (X z).selections.weight C V) U) →
    ∀ (sel : Tuple (Finset (StepLabel G G')) → Prop) o P E V,
      (∀ f ∈ E, ‖T'.diff V f‖ < 4 * X₀.u') →
      ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
        let jet := fun (f : Config G' n → ℂ) => iteratedFDeriv ℝ j
          (fun v : Fin j → ℝ => f (rotateSpins A v V)) 0 (fun i => Pi.single i 1)
        let output := fun z => jet ((X z).selections.smoothPart T' X₀.u' sel o P E)
        DifferentiableOn ℂ output U ∧ TendstoLocallyUniformlyOn
          (fun (Y : Finset (Tuple (Finset (StepLabel G G')))) z =>
            -∑ c ∈ Y, jet ((X z).selections.smoothSummand T' sel o P E c)) output atTop U := by
  classical
  dsimp only
  let X : ℂ → StepOn ℂ n G G' := fun z => ⟨X₀,T,T',F z,k z⟩
  intro hTuple hw sel o P E V hV j hj A
  by_cases hnon : U.Nonempty
  · obtain ⟨z₀,hz₀⟩ := hnon
    have hu : 0 < X₀.u' := (hTuple z₀ hz₀).positive
    choose N hN hsite hjet using fun z : U => (hTuple z z.property).envelope
    let S : ℂ → Selections ℂ n G' (StepLabel G G') := fun z => (X z).selections
    have hgeom (z : ℂ) : S z = {S 0 with weight := (S z).weight} := by
      have hv : (X z).ValidSel = (X 0).ValidSel := by
        funext C
        apply propext
        constructor <;> intro h <;> exact
          ⟨h.declared, h.old, h.disjoint, h.assigned, h.power⟩
      dsimp only [S, StepOn.selections]
      rw [hv]
      rfl
    exact tuple_series (M := X₀.M') (X := X₀.big) hU hu hgeom hw
      (fun z hz => (hTuple z hz).localWeights) (fun z hz => (hTuple z hz).bounds)
      N hN zero_le_one hsite hjet sel o P E V hV j hj A
  · refine ⟨fun z hz => (hnon ⟨z,hz⟩).elim, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
    intro ε hε z hz
    exact (hnon ⟨z,hz⟩).elim

end SigmaModel.HolomorphicJets
