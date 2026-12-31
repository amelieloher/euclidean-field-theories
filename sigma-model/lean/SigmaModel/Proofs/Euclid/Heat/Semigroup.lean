module

public import SigmaModel.Proofs.Euclid.Heat.Restart
public import SigmaModel.Proofs.Euclid.Flow.Regularity

/-!
# EuclidHeatSemigroup, P2:L2616–2620.
The noise restart law gives the Markov composition of the heat operators.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SigmaModel
namespace EuclidHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem integrable_one_add_norm_pow {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → E} {k : ℕ}
    (hg : MemLp g (k : ℝ≥0∞) μ) : Integrable (fun ξ => (1 + ‖g ξ‖)^k) μ := by
  have hc : MemLp (fun _ : Ω => (1 : ℝ)) (k : ℝ≥0∞) μ := memLp_const 1
  have hm := hc.add hg.norm
  have he (ξ : Ω) : ‖1 + ‖g ξ‖‖ = 1 + ‖g ξ‖ := Real.norm_of_nonneg (by positivity)
  simpa only [Pi.add_apply, he] using hm.integrable_norm_pow'

theorem flow_test_integrable (hr : EuclidFlowRegularity.Stmt)
    {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} {N : EuclidNoise ι d}
    {X : EuclidFlow N} (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    (hf : Bg.HasPolynomialJets f) (z : EuclidCoords ι d) (t : ℝ) (ht : 0 ≤ t) :
    letI := N.space
    Integrable (fun ξ => f (X ξ z t)) N.law := by
  let _ := N.space
  have _ := hN.1
  obtain ⟨C,k,hC,hf0⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hf0
  have hm : Measurable (fun ξ => X ξ z t) := hX.1.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  obtain ⟨D,l,hD,hLp⟩ := (hr d γ b W N X hb hN hW hX).2 0
    (k+1 : ℝ≥0) t (by exact le_add_of_nonneg_left (by positivity)) ht
  have hLp' := (hLp z t ⟨ht,le_rfl⟩).1
  simp only [norm_iteratedFDeriv_zero] at hLp'
  have hnorm : MemLp (fun ξ => ‖X ξ z t‖) (k : ℝ≥0∞) N.law := by
    apply hLp'.mono_exponent
    simp [ENNReal.coe_add]
  have hXmom : MemLp (fun ξ => X ξ z t) (k : ℝ≥0∞) N.law :=
    (memLp_norm_iff hm.aestronglyMeasurable).mp hnorm
  have hp := integrable_one_add_norm_pow hXmom
  exact (hp.const_mul C).mono' (hf.1.continuous.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun ξ => hf0 _)

private theorem semigroup_core (hr : EuclidFlowRegularity.Stmt) :
    EuclidHeatSemigroup.Stmt := by
  intro ι _ _ d γ b W f N X hb hN hW hX hf s t hs ht
  let _ := N.space
  have _ := hN.1
  funext z
  let A ξ := X ξ z (s+t)
  let B (p : N.Ω × N.Ω) := X p.2 (X p.1 z s) t
  have hmA : Measurable A := hX.1.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hmB : Measurable B := hX.1.comp (measurable_snd.prodMk
    ((hX.1.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_const))).prodMk
      measurable_const))
  have he : N.law.map A = (N.law.prod N.law).map B :=
    flow_restart_law hW hN hX z s t hs ht
  have hiA := flow_test_integrable hr hb hN hW hX hf z (s+t) (add_nonneg hs ht)
  have hfmap : Integrable f (N.law.map A) :=
    (integrable_map_measure hf.1.continuous.aestronglyMeasurable hmA.aemeasurable).mpr hiA
  have hfprod : Integrable (f ∘ B) (N.law.prod N.law) :=
    (integrable_map_measure hf.1.continuous.aestronglyMeasurable hmB.aemeasurable).mp
      (he ▸ hfmap)
  have h := congrArg (fun μ => ∫ u, f u ∂μ) he
  rw [integral_map hmA.aemeasurable hf.1.continuous.aestronglyMeasurable,
    integral_map hmB.aemeasurable hf.1.continuous.aestronglyMeasurable] at h
  change (∫ ξ, f (A ξ) ∂N.law) = ∫ p, (f ∘ B) p ∂N.law.prod N.law at h
  rw [integral_prod _ hfprod] at h
  exact h

end EuclidHeatTools

theorem EuclidHeatSemigroup.proof : EuclidHeatSemigroup.Stmt :=
  EuclidHeatTools.semigroup_core EuclidFlowRegularity.proof

end SigmaModel
