module

public import Phi44.Proofs.P1.OU.FoldedCorrectorConcentration
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.P1.OU.CorrectorComparison
import Phi44.Proofs.P1.OU.ResponseWitnesses
import Phi44.Proofs.S1314.Mobility.Eventually
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Periodized zero-mode concentration from the tuned-torus hypotheses

The local corrector approximation and mixing of the limiting law give
the concentration statement for the actual test multiplying the
fixed-radius zero mode in paper lines 4971–4987.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

/-- At fixed radius the zero-mode corrector bracket with the Poisson
weights concentrates on tuned tori. -/
public theorem ou_tuned_folded_corrector_concentration (hTori : TunedTori.Stmt)
    (hApprox : CorrectorLocalApproximation.Stmt) (hBridge : TorusSectorResponseBridge.Stmt)
    (hResp : ResponseFamily.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
      ∀ [IsProbabilityMeasure (criticalLaw g)],
      IsTranslationInvariant (criticalLaw g) → IsMixing (criticalLaw g) →
      ∀ r : ℝ, 1 ≤ r →
      ∀ (v : ∀ M, TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (V : ∀ M, TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, IsCorrector (T.gibbs M) (T.lam M) g r (v M) (V M)) →
      ∀ (h : SchwartzTestFn), ∀ ε > (0 : ℝ),
        let a := fun R (x : Site) => ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (x k : ℝ))) : ℝ) : ℂ)
        let Θ := fun (R : ℝ) M φ => ∑ y,
          ‖ouFold (toTorusSite (D.side M)) (a R) y‖ ^ 2 *
            ‖torusShift (D.side M) y (fun ψ => v M ψ 0) φ‖ ^ 2
        ∀ᶠ R in atTop, ∀ᶠ M in atTop,
          (∫ φ, |Θ R M φ - ∫ ψ, Θ R M ψ ∂T.gibbs M| ∂T.gibbs M) < ε := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and hTori hApprox))
  intro D ⟨hb, hTori, hApprox⟩
  filter_upwards [hTori, hApprox, self_mem_nhdsWithin] with g hTori hApprox hg
  have hg₀ : 0 < g := hg
  intro T _ hShift hMix r hr v V hv h ε hε
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hLocal := (TunedTori.Stmt.tunedFlow hTori T).2
  have hSize : Tendsto D.side atTop atTop := by
    change Tendsto (fun M => D.Q * D.b ^ M) atTop atTop
    exact (tendsto_pow_atTop_atTop_of_one_lt (show 1 < D.b by omega)).const_mul_atTop' D.Q_pos
  have hV : ∀ M, lpNorm (fun ψ => v M ψ 0) 2 (T.gibbs M) ≤ 1 := by
    intro M
    obtain ⟨A, Z, G, hF⟩ := ou_response_families (L := D.side M) hResp (T.lam M) g hg₀
    have hZ := hF 0 r hr'
    have hZero {N : ℕ} [NeZero N] (x : TorusSite N) :
        Complex.exp (wavePhase (0 : TorusSite N) x * Complex.I) = 1 := by simp [wavePhase]
    have hv' : IsHResolvent (T.gibbs M) (T.lam M) g r
        (fun _ x => Complex.exp (wavePhase (0 : TorusSite _) x * Complex.I)) (v M) (V M) := by
      simpa only [hZero, IsCorrector] using hv M
    have hSec := (hBridge _ (T.lam M) g hg₀ r hr' 0 (A 0 r) (Z 0 r) (G 0 r)
      hZ (v M) (V M) hv').2.1
    exact ou_corrector_zero_component_le_one (T.lam M) g hg₀ hr' (hv M) fun x =>
      by simpa only [hZero, one_mul] using hSec x
  apply ou_folded_corrector_concentration hg₀ T hSize hLocal hShift hMix (fun M ψ => v M ψ 0)
    (fun M => ((hv M).2.2.1 0).1.1) (Eventually.of_forall hV) _ h hε
  intro δ hδ
  obtain ⟨ρ, M₀, f, hf, hB, hNear⟩ := hApprox T r hr δ hδ
  refine ⟨ρ, f, hf, hB, ?_⟩
  filter_upwards [eventually_ge_atTop M₀, eventually_ge_atTop (1 : ℕ)] with M hM hM₁
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hδ.le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hNear M hM hM₁ (v M) (V M) (hv M))

end Phi44.Proofs
