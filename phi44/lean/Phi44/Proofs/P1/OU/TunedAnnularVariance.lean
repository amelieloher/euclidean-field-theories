module

public import Phi44.Proofs.P1.OU.AnnularGrid
public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Annular variance bound on the tuned tori

The continuum stiffness and the uniform volume limit give an upper
bound on the variance of each nonzero spin wave in the observation
annulus. This is the static bound needed at the initial heat endpoint.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

/-- On the observation annulus, the inverse variance is at least half
the limiting stiffness times squared momentum, at large volume and
observation scale in that order. -/
public theorem ou_tuned_annular_inverse_variance (hInf : InfiniteVolume.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (ν : ℝ), 0 < ν →
        (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
          |symbolAtInfinity φ P p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) →
      ∀ (a : ℝ), 0 < a → ∀ᶠ R : ℝ in atTop, ∀ᶠ M in atTop,
        ∀ j : TorusSite (D.side M), torusMomentumBZ j ∈ brillouinZone →
          euclidNorm (torusMomentumBZ j) ∈ Icc (a / R) (a * R)⁻¹ →
        ν / 2 * euclidNorm (torusMomentumBZ j) ^ 2 ≤ ((sqNorm (T.gibbs M) (wave j)).toReal)⁻¹ := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b hInf.1)
  intro D ⟨hb, hInf⟩
  refine hInf.mono fun g hInf T Ω _ P _ ξ φ hφ ν hν hStiff a ha => ?_
  have hν' : 0 < ν / 4 := by positivity
  obtain ⟨d, hd, hNear⟩ := ou_relative_continuum_symbol _ hν hStiff (ν / 4) hν'
  filter_upwards [eventually_gt_atTop (max 1 (d⁻¹ / a))] with R hR
  have hR₀ : 0 < R := zero_lt_one.trans ((le_max_left _ _).trans_lt hR)
  have hSmall : (a * R)⁻¹ < d := by
    have hh := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hR)
    exact (inv_lt_comm₀ (mul_pos ha hR₀) hd).2 (by simpa only [mul_comm] using hh)
  let S := brillouinZone ∩ euclidNorm ⁻¹' Icc (a / R) (a * R)⁻¹
  have hClosed : IsClosed (euclidNorm ⁻¹' Icc (a / R) (a * R)⁻¹) :=
    isClosed_Icc.preimage (by unfold euclidNorm; fun_prop)
  have hS : IsCompact S := isCompact_Icc.inter_right hClosed
  have hI := hInf T Ω P ξ φ hφ
  let X := fun M (j : TorusSite (D.side M)) => ((sqNorm (T.gibbs M) (wave j)).toReal)⁻¹
  have ht := ou_uniform_momentum_limit D.side (tendsto_tunedSide_atTop D (by omega))
    hS inter_subset_left X (symbolAtInfinity φ P) hI.2.2.2.2.1.continuousOn
    (fun p hp j hj => (hI.1 p hp.1 j hj 1 zero_lt_one).2.1)
    (show 0 < ν / 4 * (a / R) ^ 2 by positivity)
  filter_upwards [ht] with M hM j hj hAnn
  have hVol := (abs_le.mp (hM j ⟨hj, hAnn⟩).le).1
  have hErr := (abs_le.mp (hNear _ (hAnn.2.trans_lt hSmall))).1
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ha.le hR₀.le) hAnn.1 2) hν'.le
  linarith only [hVol, hErr, hsq]

end Phi44.Proofs
