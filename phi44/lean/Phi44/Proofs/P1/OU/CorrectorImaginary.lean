module

public import Phi44.Statements.S1314.Columns
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Imaginary part of the zero-mode corrector

The local approximate corrector of paper lines 4981–4985 is real.
Consequently the imaginary part of the complex resolvent representative
has square norm tending to zero at fixed radius.
-/

open Filter MeasureTheory Topology

namespace Phi44.Proofs

/-- The imaginary part of the fixed-radius zero-mode corrector vanishes
in L² as the tuned torus volume tends to infinity. -/
public theorem ou_tuned_corrector_imaginary_small (hLocal : CorrectorLocalApproximation.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
      ∀ r : ℝ, 1 ≤ r → ∀ ε > (0 : ℝ), ∀ᶠ M in atTop,
        ∀ (v : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
          (V : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g r v V →
        lpNorm (fun ψ => (v ψ 0).im) 2 (T.gibbs M) ≤ ε := by
  refine MobilityAux.tunedEventually_mono ?_ hLocal
  intro D hD
  filter_upwards [hD] with g hg T r hr ε hε
  obtain ⟨ρ, M₀, f, _, _, hNear⟩ := hg T r hr ε hε
  filter_upwards [eventually_ge_atTop (max 1 M₀)] with M hM v V hv
  let w := fun ψ : TorusField (D.side M) => f (fun x => ψ (toTorusSite (D.side M) x.1))
  have he := hNear M ((le_max_right _ _).trans hM) ((le_max_left _ _).trans hM) v V hv
  change eLpNorm (fun ψ => v ψ 0 - (w ψ : ℂ)) 2 (T.gibbs M) ≤ _ at he
  have hm : MemLp (fun ψ => v ψ 0 - (w ψ : ℂ)) 2 (T.gibbs M) :=
    he.trans_lt ENNReal.ofReal_lt_top
  have hb : lpNorm (fun ψ => (v ψ 0).im) 2 (T.gibbs M) ≤
      lpNorm (fun ψ => ‖v ψ 0 - (w ψ : ℂ)‖) 2 (T.gibbs M) := by
    refine lpNorm_mono_real hm.norm fun ψ => ?_
    rw [Real.norm_eq_abs, show (v ψ 0).im = (v ψ 0 - (w ψ : ℂ)).im by simp]
    exact Complex.abs_im_le_norm _
  rw [lpNorm_norm hm.aestronglyMeasurable, ← toReal_eLpNorm] at hb
  exact hb.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hε.le))

end Phi44.Proofs
