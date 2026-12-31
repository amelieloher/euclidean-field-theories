module

public import Phi44Eps.Statements.Foundations.P1b.Dynamics
import Phi44Eps.Proofs.Foundations.Noise.Brownian
import Mathlib.Probability.Independence.InfinitePi

/-!
# White noise and an independent initial field

The initial field and the family of Brownian motions occupy the two factors
of a product probability space, as required by the setup of Theorem F
(paper, lines 357–363).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Phi44Eps.Proofs

/-- Realise the initial field and independent site Brownian motions on one probability space. -/
public theorem noiseWithInitialField : NoiseWithInitialField.Stmt := by
  intro X _ μ _
  obtain ⟨P, B, hP, hB, hBm, hBc⟩ := Noise.exists_continuousBrownian
  let Ω₀ := ℝ≥0 → ℝ
  let Q : Measure (X → Ω₀) := Measure.infinitePi fun _ => P
  let Ω := (X → ℝ) × (X → Ω₀)
  let R : Measure Ω := μ.prod Q
  have instNoiseCoordinatesProbability : IsProbabilityMeasure Q := by
    dsimp only [Q]
    infer_instance
  have instNoiseProductProbability : IsProbabilityMeasure R := by
    dsimp only [R]
    infer_instance
  let W (x : X) (t : ℝ≥0) (ω : Ω) := B t (ω.2 x)
  let path (ω : Ω₀) (t : ℝ≥0) := B t ω
  have hpath : Measurable path := Measurable.of_eval hBm
  have hsnd : MeasurePreserving Prod.snd R Q := measurePreserving_snd
  have hcoord (x : X) : MeasurePreserving (fun ω : Ω => ω.2 x) R P :=
    (measurePreserving_eval_infinitePi (fun _ : X => P) x).comp hsnd
  have hsiteLaw (x : X) : HasLaw (fun ω t => W x t ω) (P.map path) R :=
    (show HasLaw path (P.map path) P from ⟨hpath.aemeasurable, rfl⟩).comp (hcoord x).hasLaw
  let process (q : X → Ω₀) (x : X) := path (q x)
  have hprocess : Measurable process :=
    Measurable.of_eval fun x => hpath.comp (measurable_pi_apply x)
  have hprocessLaw : HasLaw process (Measure.infinitePi fun _ : X => P.map path) Q :=
    ⟨hprocess.aemeasurable, Measure.infinitePi_map_pi _ fun _ => hpath⟩
  have hnoiseLaw : HasLaw (noisePath W) (Measure.infinitePi fun _ : X => P.map path) R :=
    hprocessLaw.comp hsnd.hasLaw
  refine ⟨Ω, inferInstance, R, W, Prod.fst, instNoiseProductProbability, ?_⟩
  refine ⟨?_, measurePreserving_fst.hasLaw, indepFun_prod measurable_id hprocess⟩
  refine ⟨?_, (iIndepFun_iff_hasLaw_Pi_infinitePi hsiteLaw hnoiseLaw.aemeasurable).2 hnoiseLaw⟩
  intro x
  exact ⟨⟨fun I => (hB.hasLaw I).fun_comp (hcoord x).hasLaw⟩, ae_of_all _ fun ω => hBc (ω.2 x)⟩

end Phi44Eps.Proofs
