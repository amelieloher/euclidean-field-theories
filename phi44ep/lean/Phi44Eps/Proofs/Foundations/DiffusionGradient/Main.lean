module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Flow
import Phi44Eps.Proofs.Foundations.DiffusionGradient.TimeDerivative
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The gradient of the averages along a diffusion

`DiffusionGradient.Stmt` (background for paper `paper/phi44eps.tex`, lines 5747, 6512, 6592, 8136; e.vol.form, line 5731). For almost
every sample the given flow is `S t u (noiseDriver W ω)` with the flow `S` of `exists_randomFlow`, and the path of the noise has the
Wiener law. So the statement is the one for averages over `S`: `RandomFlow.moment`, `RandomFlow.isPolyC1`, `RandomFlow.hasFDerivAt` and
`RandomFlow.paired_derivative`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

open Reversible _root_.Phi44Eps.Proofs.DiffusionGradient

/-- **The gradient of `P_t f`.** -/
public theorem diffusionGradient : Phi44Eps.DiffusionGradient.Stmt := by
  intro X _ _ B U hB hU Ω _ P _ W Φ hΦ
  have hprob := hU.isProbabilityMeasure
  have hμ := integrable_rho_pow hU.moments
  obtain ⟨S, hS, hid, hcomp⟩ := exists_randomFlow hB hU
  have hZ : AEMeasurable (noiseDriver W) P := aemeasurable_noiseDriver hΦ.noise
  have hlaw := map_noiseDriver hΦ.noise
  have hflow : ∀ᵐ ω ∂P, ∀ t, (fun u => Φ ω u t) = fun u => S t u (noiseDriver W ω) := by
    filter_upwards [ae_continuous_noise hΦ.noise, hΦ.solution] with ω hω hs t
    funext u
    have h := hid (noisePath W ω) (noiseDriver W ω) (noiseDriver_apply hω) (Φ ω u) (hs u).2 t
    rwa [(hs u).1] at h
  -- means over the samples are means over the paths of the noise
  have key (H : Wiener.WienerPath X → ℝ) (H' : Ω → ℝ) (hH : AEStronglyMeasurable H (Wiener.wienerMeasure X))
      (he : ∀ᵐ ω ∂P, H' ω = H (noiseDriver W ω)) :
      (Integrable H (Wiener.wienerMeasure X) → Integrable H' P) ∧ ∫ ω, H' ω ∂P = ∫ w, H w ∂Wiener.wienerMeasure X := by
    rw [← hlaw] at hH ⊢
    refine ⟨fun hi => ((integrable_map_measure hH hZ).1 hi).congr (he.mono fun ω h => h.symm), ?_⟩
    rw [integral_map hZ hH]
    exact integral_congr_ae he
  have hSw (t : ℝ≥0) (u : X → ℝ) : Continuous fun w => S t u w := (hS.continuous t).comp (continuous_const.prodMk continuous_id)
  refine ⟨fun p T => ?_, fun f hf => ?_⟩
  · obtain ⟨C, _, hC⟩ := hS.moment hμ p T
    refine ⟨C, p, fun t ht u => ?_⟩
    obtain ⟨h1, h2⟩ := hC t ht u
    have hc : Continuous fun w => ‖S t u w‖ ^ p := (hSw t u).norm.pow p
    have hle (w : Wiener.WienerPath X) : ‖S t u w‖ ^ p ≤ (1 + ‖S t u w‖) ^ p :=
      pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) p
    have hi : Integrable (fun w => ‖S t u w‖ ^ p) (Wiener.wienerMeasure X) :=
      h1.mono' hc.aestronglyMeasurable (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
        exact hle w)
    obtain ⟨k1, k2⟩ := key _ (fun ω => ‖Φ ω u t‖ ^ p) hc.aestronglyMeasurable (hflow.mono fun ω h => by rw [← congrFun (h t) u])
    exact ⟨k1 hi, k2.trans_le ((integral_mono hi h1 hle).trans h2)⟩
  · have hav (t : ℝ≥0) {f : (X → ℝ) → ℝ} (hf : Continuous f) : flowAverage Φ P t f = average (Wiener.wienerMeasure X) S t f := by
      funext u
      exact (key (fun w => f (S t u w)) _ (hf.comp (hSw t u)).aestronglyMeasurable (hflow.mono fun ω h => by rw [← congrFun (h t) u])).2
    refine ⟨fun t => ?_, fun t u y => ?_, fun g hg t ht => ?_⟩
    · rw [hav t hf.contDiff.continuous]
      exact hS.isPolyC1 hμ hf t
    · obtain ⟨hi, hd, -⟩ := hS.hasFDerivAt hμ hf t u
      have hiy : Integrable (fun w => RandomFlow.integrand S t f u w (Pi.single y 1)) (Wiener.wienerMeasure X) := hi.apply_continuousLinearMap _
      obtain ⟨k1, k2⟩ := key _ (fun ω => ∑ x, spinGradient f (Φ ω u t) x * fderiv ℝ (fun v => Φ ω v t) u (Pi.single y 1) x)
        hiy.aestronglyMeasurable (hflow.mono fun ω h => by
          rw [h t, congrFun (h t) u]
          exact (fderiv_apply_eq_sum f _ _).symm)
      refine ⟨k1 hiy, ?_⟩
      rw [k2, hav t hf.contDiff.continuous, spinGradient, hd.fderiv]
      exact ContinuousLinearMap.integral_apply hi _
    · simp only [hav _ hf.contDiff.continuous]
      exact hS.paired_derivative hμ B hcomp hf hg ht

end Phi44Eps.Proofs
