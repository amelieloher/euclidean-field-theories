module

public import Phi44.Proofs.P1.DynExist.Master
public import Phi44.Proofs.P1.DynExist.ProdSlice

/-!
# Stationarity and reversibility of every solution

Given a solution on `Ω`, lift it to `Ω × (ℕ → I)`, where the limit of the tori is another solution with the same noise and the
same initial field; pathwise uniqueness identifies them, and the limit is reversible at all horizons.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Phi44.Proofs.DynExist

theorem IsLangevinSolution.comp_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} {μ : Measure Field} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}
    (h : IsLangevinSolution m g μ ξ φ P) :
    IsLangevinSolution m g μ (liftNoise ξ) (fun t (q : Ω × Rnd) => φ t q.1) (P.prod rnd) := by
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × Rnd → Ω) (P.prod rnd) P :=
    Measure.quasiMeasurePreserving_fst
  exact
    { noise := liftNoise_white h.noise
      initial_law := hasLaw_comp_fst h.initial_law
      indep := indepFun_comp_fst h.indep
      continuous := hq.ae h.continuous
      growth := hq.ae h.growth
      integral_eq := fun t ht x => hq.ae (h.integral_eq t ht x) }

theorem target2 (h1 : CriticalPoint.Stmt) (h2 : TunedTori.Stmt) (h4 : TunedFlowExists.Stmt)
    (h6 : FreeStateLaw.Stmt) (h7 : FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    (h8 : TorusLangevinExists.Stmt) (h10 : TorusLangevinStationaryReversible.Stmt)
    (h11 : RestrictNoiseIsWhite.Stmt) (h12 : WalkBounds.Stmt) (h13 : CriticalLangevinUnique.Stmt) :
    CriticalLangevinStationaryReversible.Stmt := by
  obtain ⟨g₁, hg₁, hmaster⟩ := master h1 h2 h4 h6 h7 h8 h10 h11 h12
  obtain ⟨g₂, hg₂, huniq⟩ := h13
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun g hg => ?_⟩
  obtain ⟨hW, hM⟩ := hmaster g ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  obtain ⟨-, hU⟩ := huniq g ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  refine ⟨hW, fun Ω _ P _ ξ φ hφ => ?_⟩
  have hl := hφ.initial_law
  have hae : φ 0 =ᵐ[P] hl.aemeasurable.mk (φ 0) := hl.aemeasurable.ae_eq_mk
  have hl' : HasLaw (hl.aemeasurable.mk (φ 0)) (criticalLaw g) P := hl.congr hae.symm
  have hind' : IndepFun (hl.aemeasurable.mk (φ 0)) (noiseLpCoordinates latticeNoiseIntensity ξ) P :=
    hφ.indep.congr hae (Filter.EventuallyEq.refl _ _)
  obtain ⟨Y, hY, hY0, hYm, hYrev⟩ := hM Ω P ξ _ hl.aemeasurable.measurable_mk hφ.noise hl' hind'
  have hφ' : IsCriticalLangevin g (liftNoise ξ) (fun t (q : Ω × Rnd) => φ t q.1) (P.prod rnd) :=
    IsLangevinSolution.comp_fst hφ
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × Rnd → Ω) (P.prod rnd) P :=
    Measure.quasiMeasurePreserving_fst
  have hini : ∀ᵐ q ∂(P.prod rnd), φ 0 q.1 = Y 0 q := by
    filter_upwards [hq.ae hae, hY0] with q h1 h2
    rw [h2]; exact h1
  have heq := hU (Ω × Rnd) (P.prod rnd) (liftNoise ξ) _ _ hφ' hY hini
  have hm : ∀ t, 0 ≤ t → AEMeasurable (φ t) P := fun t ht =>
    aemeasurable_of_comp_fst ((hYm t ht).congr (heq.mono fun q hq => (hq t ht).symm))
  have hrev : RevLaw φ P := by
    intro T hT n t ht
    have mG : ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → AEMeasurable (fun ω i => φ (s i) ω) P := fun s hs =>
      aemeasurable_pi_iff.mpr fun i => hm _ (hs i)
    have hnt : ∀ i, 0 ≤ t i := fun i => (ht i).1
    have hnT : ∀ i, 0 ≤ T - t i := fun i => sub_nonneg.mpr (ht i).2
    rw [← map_eq_prod_map_comp_fst (ρ := rnd) (mG _ hnT), ← map_eq_prod_map_comp_fst (ρ := rnd) (mG _ hnt),
      Measure.map_congr (g := fun q i => Y (T - t i) q) (heq.mono fun q hq => funext fun i => hq _ (hnT i)),
      Measure.map_congr (g := fun q i => Y (t i) q) (heq.mono fun q hq => funext fun i => hq _ (hnt i))]
    exact hYrev T hT n t ht
  exact isStationary_isReversible_of_revLaw hm hrev

end Phi44.Proofs.DynExist
