module

public import Phi44.Proofs.P1.OU.TorusInfinitePast
public import Phi44.Proofs.P1.OU.TunedHeatCharacteristic
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Gaussian law of the sampled tuned-torus observations

The explicit finite-past estimate and torus stationarity give the
annular finite-dimensional limit of Step 4.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- At each fixed observation scale take the torus volume sufficiently
large, then send the observation scale to infinity. The resulting
annular characteristic limit has the continuum heat variance. -/
public theorem ou_tuned_sampled_torus_gaussian
    (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt) (hAll : ResponseAllMomenta.Stmt)
    (hComp : ResponseComparison.Stmt) (hFlow : CriticalFlow.Stmt)
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hBridge : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (hPoisson : TorusPoissonSummation.Stmt) (hTori : TunedTori.Stmt)
    (hLocal : CorrectorLocalApproximation.Stmt) (hRev : TorusLangevinStationaryReversible.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ [IsProbabilityMeasure (criticalLaw g)],
      IsTranslationInvariant (criticalLaw g) → IsMixing (criticalLaw g) →
      ∀ (η ν : ℝ), 0 < η → 0 < ν → dynInverseMobility φ P = η⁻¹ →
        (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
          |symbolAtInfinity φ P p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) →
      ∀ (a : ℝ), 0 < a → ∀ (K : ℕ) (t : ℕ → ℝ≥0), Monotone t →
      ∀ (f : ℕ → SchwartzTestFn),
      (∀ j, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ᶠ M in atTop,
        ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (ξ' : (ℝ × TorusSite (D.side M) → ℝ) → Ω' → ℝ) (ψ : ℝ → Ω' → TorusField (D.side M)),
          IsTorusLangevinSolution (D.side M) (T.lam M) g (T.gibbs M) ξ' ψ P' →
        let Y := fun w => (∑ k ∈ range K, ∑ j, ouSampledCoeff (f k) R j *
          wave j (ψ (R ^ 2 * t (k + 1)) w)).re
        ‖(∫ w, Complex.exp ((Y w : ℂ) * Complex.I) ∂P') -
          (Real.exp (-ouSpectralHeatVariance (range K) η ν (fun j => t (j + 1)) f / 2) : ℂ)‖ < ε := by
  have hBase := ou_tuned_sampled_heat_characteristic hInf hMob hAll hComp hFlow hEx hId
    hBridge hH hPoisson hTori hLocal hRev
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b hBase)
  intro D ⟨hb, hBase⟩
  filter_upwards [hBase, self_mem_nhdsWithin] with g hBase hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ _ hShift hMix η ν hη hν hInv hStiff a ha K t ht f hf
  by_cases hK : 0 < K
  · have hm₀ (R : ℝ) (hR : 1 ≤ a * R) : ∃ m : ℕ, a * R ∈ Icc (D.ell m) (D.ell (m + 1)) := by
      obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hR (show 1 < (D.b : ℝ) by exact_mod_cast (show 1 < D.b by omega))
      exact ⟨m, hm, hm'.le⟩
    classical
    let m (R : ℝ) := if hR : 1 ≤ a * R then (hm₀ R hR).choose else 0
    have hm : ∀ᶠ R in atTop, a * R ∈ Icc (D.ell (m R)) (D.ell (m R + 1)) := by
      filter_upwards [eventually_ge_atTop (a⁻¹)] with R hR
      have hh := mul_le_mul_of_nonneg_left hR ha.le
      rw [mul_inv_cancel₀ ha.ne'] at hh
      simpa only [m, dite_eq_left hh] using (hm₀ R hh).choose_spec
    have hs (j : ℕ) (_ : j ∈ range K) (q : Fin 4 → ℝ)
        (hq : ouAngularFourier (f j) q ≠ 0) : euclidNorm q ∈ Icc a a⁻¹ := hf j q hq
    have hLimit := ou_torus_heat_limit_from_delays hRev (L := D.side) T.lam hg₀ t ht hη hν ha f hs (by
      intro n δ hδ
      let τ := ouDelayedSchedule t (n : ℝ≥0)
      have hτ := ou_delayed_schedule_mono t ht (n : ℝ≥0)
      obtain ⟨v, hvc, hv⟩ := ou_backward_heat_piece_tests (fun j => (τ j : ℝ)) K (η * ν) a⁻¹ f
        (fun j q hq => (hf j q hq).2)
      have hS := ou_delayed_heat_slabs_energy hK t ht (n : ℝ≥0) hη hν ha f v hs hv
      have hbase := hBase T Ω P ξ φ hφ hShift hMix η ν hη hν hInv hStiff a ha K τ hτ f v hs hvc hv m hm δ hδ
      filter_upwards [hbase] with R hR
      filter_upwards [hR] with M hM Ω' _ P' _ ξ' ψ hψ
      have h := hM Ω' P' ξ' ψ hψ
      dsimp only at h ⊢
      rw [hS] at h
      simpa only [τ, ouDelayedSchedule, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_zero, sub_zero] using h)
    simpa only [Nat.cast_zero, add_zero, TunedFlow.gibbs] using hLimit
  · have hK0 : K = 0 := by omega
    subst K
    intro ε hε
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ _ _ _ _ => by
      simpa [ouSpectralHeatVariance, ouSpectralHeat] using hε

end Phi44.Proofs
