module

public import SigmaModel.Proofs.Cal.SamplingPosterior.Joint
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof
public import SigmaModel.Proofs.Tilt.DescentRuns.Joint

/-!
# CalSamplingPosterior, P2:L4585–4586, P2:L4604

The energy in the vertex density is read from the sampled spin field, including
the piece normalisers. Weighting by that energy keeps the product posterior.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

namespace CalSamplingPosterior

open Cal

variable {R K n : ℕ} [NeZero (R/K)] (D : Data R K n)

private noncomputable def spinEnergy (W : Field R n → ℝ) (q : Field R n) : ℝ :=
  W q -
    (∑ y : Grid R K, ∑ i : Fin 2,
      Real.log (pieceZ K D.a₂ D.cut (readSideBd q y i))) -
    ∑ y : Grid R K, Real.log (pieceZ K D.a₂ D.cut (readFaceBd q y))

private theorem measurable_spinEnergy [IsProbabilityMeasure (sphUnif n)]
    {W : Field R n → ℝ} (hW : Measurable W) : Measurable (spinEnergy D W) := by
  have hs (y : Grid R K) (i : Fin 2) :
      Measurable (fun q : Field R n => readSideBd q y i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold spinEnergy
  exact (hW.sub (Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun i _ =>
    (CalSamplingLaw.measurable_pieceZ.comp (hs y i)).log)).sub
    (Finset.measurable_sum _ fun y _ =>
      (CalSamplingLaw.measurable_pieceZ.comp (measurable_readFaceBd y)).log)

private theorem spinEnergy_output (W : Field R n → ℝ) (ω : Vertices R K n) :
    spinEnergy D W (output D.samplers ω) = energy D.samplers W D.a₂ D.cut ω := by
  simp only [spinEnergy, energy, readSideBd_output D.mesh D.grid D.valid,
    readFaceBd_output D.mesh D.grid D.valid]

private theorem weighted_joint [NeZero R] [IsProbabilityMeasure (sphUnif n)]
    {W : Field R n → ℝ} (hW : Measurable W)
    (hout : Measurable (output D.samplers : Vertices R K n → Field R n)) :
    (vertexLaw (K := K) D.samplers W D.a₂ D.cut).map (fun ω => (output D.samplers ω,ω)) =
      (vertexLaw (K := K) D.samplers W D.a₂ D.cut).map (output D.samplers) ⊗ₘ D.posterior := by
  have : IsProbabilityMeasure (vertexProduct R K n) := by
    unfold vertexProduct
    infer_instance
  let w (q : Field R n) := ENNReal.ofReal (Real.exp (-spinEnergy D W q))
  have hw : Measurable w := (Real.continuous_exp.measurable.comp
    (measurable_spinEnergy D hW).neg).ennreal_ofReal
  let μ : Measure (Vertices R K n) := vertexProduct R K n
  let F : Vertices R K n → Field R n := output D.samplers
  let c := (μ.withDensity (fun ω => w (F ω)) Set.univ)⁻¹
  have he (ω : Vertices R K n) :
      ENNReal.ofReal (Real.exp (-energy D.samplers W D.a₂ D.cut ω)) = w (F ω) := by
    rw [← spinEnergy_output D W ω]
  have hn : vertexLaw (R := R) (K := K) D.samplers W D.a₂ D.cut =
      μ.withDensity (fun ω => c * w (F ω)) := by
    simp only [vertexLaw, he, normalize]
    exact (withDensity_smul (μ := μ) c (hw.comp hout)).symm
  rw [hn]
  apply TiltDescentRuns.map_pair_withDensity μ (X := F) (Z := id) (w := fun q => c * w q)
    hout measurable_id D.posterior
  · exact D.product_disintegration hout
  · exact measurable_const.mul hw

end CalSamplingPosterior

open Cal CalSamplingPosterior in
/-- The product conditional law of the vertex draws given their terminal spin output. -/
theorem CalSamplingPosterior.proof : CalSamplingPosterior.Stmt := by
  intro n hn K R hK hR _ _ a₂ cut ha cK hc S hS
  let D : Data R K n := ⟨hK, by omega, a₂, cK, cut, S, hS⟩
  refine ⟨D.posterior, D.vertexPosterior, inferInstance, fun _ => inferInstance,
    D.posterior_apply, ?_, ?_⟩
  · intro y q q' _ _ h
    exact D.vertexPosterior_local y h
  · intro W hW hB
    have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
    obtain ⟨hout, -, -, hmap, -⟩ := CalSamplingLaw.proof n hn K R hK hR
      a₂ cut ha cK hc S hS W hW hB
    rw [← hmap]
    exact (weighted_joint D hW hout).symm

end SigmaModel
