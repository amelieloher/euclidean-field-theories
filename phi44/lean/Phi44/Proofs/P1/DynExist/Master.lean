module

public import Phi44.Proofs.P1.DynExist.CoreLimit
public import Phi44.Proofs.P1.DynExist.Data
public import Phi44.Proofs.P1.DynExist.Tuned
public import Phi44.Proofs.P1.DynExist.Stationary

/-!
# Existence of the critical dynamics on the product space

For `g` small, on `Ω × (ℕ → I)`: a solution of the critical Langevin equation for the lifted noise with `Y(0) = φ₀`, whose times
are a.e. measurable and whose finite-dimensional laws are reversible at every horizon.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Phi44.Proofs.DynExist

theorem master (h1 : CriticalPoint.Stmt) (h2 : TunedTori.Stmt) (h4 : TunedFlowExists.Stmt)
    (h6 : FreeStateLaw.Stmt) (h7 : FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    (h8 : TorusLangevinExists.Stmt) (h10 : TorusLangevinStationaryReversible.Stmt)
    (h11 : RestrictNoiseIsWhite.Stmt) (h12 : WalkBounds.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀, CriticalLawWellDefined g ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ₀ : Ω → Field), Measurable φ₀ →
        IsWhiteNoise latticeNoiseIntensity ξ P → HasLaw φ₀ (criticalLaw g) P →
        IndepFun φ₀ (noiseLpCoordinates latticeNoiseIntensity ξ) P →
        ∃ Y : ℝ → Ω × Rnd → Field, IsCriticalLangevin g (liftNoise ξ) Y (P.prod rnd) ∧
          (∀ᵐ q ∂(P.prod rnd), Y 0 q = φ₀ q.1) ∧ (∀ t, 0 ≤ t → AEMeasurable (Y t) (P.prod rnd)) ∧
          RevLaw Y (P.prod rnd) := by
  obtain ⟨g₁, hg₁, hwd⟩ := criticalLawWellDefined_of h1 h6 h7
  obtain ⟨D, u, hb, hu, hdata⟩ := exists_tuned_data h2 h4
  refine ⟨min g₁ u, lt_min hg₁ hu, fun g hg => ?_⟩
  have hgu : g ∈ Set.Ioo 0 u := ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  have hW : CriticalLawWellDefined g := hwd g hg.1 (hg.2.le.trans (min_le_left _ _))
  refine ⟨hW, fun Ω _ P _ ξ φ₀ hφ₀ hξ hlawφ hind => ?_⟩
  obtain ⟨lam, hlam, hconv⟩ := hdata g hgu
  obtain ⟨N, C, C6, Λ2, hC0, hC60, hC, hC6, hΛ⟩ := exists_tuned_sequence D hlam hconv
  have := hW.isProbabilityMeasure_criticalLaw
  have hconv' := ConvergesLocallyWithMoments.shift hconv N
  have hL : Tendsto (fun M => D.side (M + N)) atTop atTop :=
    (tendsto_side D (by omega)).comp (tendsto_add_atTop_nat N)
  have hmono : ∀ M M', M ≤ M' → D.side (M + N) ≤ D.side (M' + N) := fun M M' h => side_mono D (by omega)
  have hlam' : Tendsto (fun M => lam (M + N)) atTop (𝓝 (criticalMass g)) :=
    hlam.comp (tendsto_add_atTop_nat N)
  obtain ⟨φT, m, hsys, hm, hu', hrev, hY0, hsol⟩ := exists_limit_solution (L := fun M => D.side (M + N))
    (lam := fun M => lam (M + N)) hg.1 hlam' hL hconv' hmono hC0 hC60 hC hC6 hΛ h8 h10 h11 h12 hξ hφ₀
    hlawφ.map_eq hind
  exact ⟨limY φT m, hsol, hY0, fun t ht => hsys.aemeasurable_limY' hu' ht, hsys.revLaw_limY hu' hrev⟩

end Phi44.Proofs.DynExist
