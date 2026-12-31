module

public import SigmaModel.Proofs.Exp.WeightFactor.CampaignInputs
public import SigmaModel.Proofs.Exp.WeightFactor.RegionalWalkDomain
public import SigmaModel.Proofs.Exp.WeightFactor.LocalTestsAny
public import SigmaModel.Proofs.Exp.WeightFactor.TransferOuter
public import SigmaModel.Proofs.Exp.Components.WeightLocal
public import SigmaModel.Proofs.Exp.WeightFactor.BallMono
public import SigmaModel.Proofs.Exp.IntegralBase.MarginalMoment
import SigmaModel.Proofs.Exp.Invariant.Sample

/-! # Local domain, moments and output-dependence inputs for the mixed selection (L7080–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory ExpRegion ExpComponents IntegralBase

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Restricted subsets of any term label lie in that label's support. -/
theorem wide_term_subset (X : StepOn 𝕜 n G G') (k : TermKind) (o : G') (P R : Finset G')
    (i : Fin 3) (hR : R ⊆ P) (hk : k = .res ∨ ∃ j, k = .mat j) :
    wide X.g X.T' X.M 1 R ⊆ X.supp (.term k o P i) := by
  have h : X.place (.term k o P i) = insert o P := by
    rcases hk with rfl|⟨j,rfl⟩ <;> rfl
  change wide X.g X.T' X.M 1 R ⊆
    wide X.g X.T' X.M (if (StepLabel.term k o P i : StepLabel G G').IsMark then 50 else 20)
      (X.place (.term k o P i))
  simp only [StepLabel.IsMark,h]
  intro y hy
  obtain ⟨v,hv,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_insert_of_mem (hR hv),?_⟩
  refine Finset.mem_image.mpr ⟨z,planeBall_mono ?_ hz,rfl⟩
  gcongr
  norm_num

theorem good_subset (X : StepOn 𝕜 n G G') (s : StepState n G G') {S B : Finset G'}
    (hS : S ⊆ B) (hB : X.IsGood s B) : X.IsGood s S := by
  intro e he hm
  apply hB e _ hm
  have h := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨hS (Finset.mem_product.mp h.1).1,Finset.mem_univ _⟩,hS h.2⟩

/-- Output locality of the integrand itself, needed before changing the sampling law. -/
theorem integrand_out_local (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (hR : ReadScales X.toStepData) (hc : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u') (hm : (X.g.side:ℝ)*(X.S.rStar*Real.log (2/X.u')) ≤ X.M/8)
    (A : G' → Option Lattice) (q : Config G n) :
    DependsOn (fun V => X.integrand (X.selections.support C) C V A q)
      (X.selections.support C : Set G') := by
  intro V W hVW
  exact (show OutputContext X C V W from ⟨hR,hc,hu,hm,hVW⟩).integrand_eq A q

/-- Integrability of the second factor integral under its own probability law. -/
theorem self_integrable (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G')) (hn : 0 < n)
    (hb : ∀ V, X.GoodOutput C V → ∀ A : G' → Option Lattice,
      Measurable (fun p : Config (X.fixed (X.selections.support C) (StepOn.patternOf C)) n ×
        (X.free (X.selections.support C) (StepOn.patternOf C) × Fin n → ℝ) =>
          X.integrand (X.selections.support C) C V A
            (X.sample (X.selections.support C) (StepOn.patternOf C) V p.1 p.2)) ∧
      ∃ M, ∀ q, ‖X.integrand (X.selections.support C) C V A q‖ ≤ M) :
    X.WeightWithIntegrable X C := by
  intro V hV B m σ
  let _ : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let _ : IsProbabilityMeasure (productUnif (X.fixed B m) n) := by
    unfold productUnif
    infer_instance
  let _ : IsProbabilityMeasure (X.noise n B m) := ExpInvariant.probability_noise X B m
  obtain ⟨hm,M,hM⟩ := hb V hV (X.choice B m σ)
  exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => hM _)

/-- The zeroth failure test (the empty family) bounds the Gaussian moment. -/
theorem moment_from_empty (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (md : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ Z, ENNReal.ofReal ((1+noiseSize X C V Z)^md) ∂X.noise n (X.selections.support C)
      (StepOn.patternOf C) ≤ ENNReal.ofReal M) :
    Integrable (fun Z => (1+noiseSize X C V Z)^md) (X.noise n (X.selections.support C)
      (StepOn.patternOf C)) ∧
    ∫ Z, (1+noiseSize X C V Z)^md ∂X.noise n (X.selections.support C) (StepOn.patternOf C) ≤ M := by
  have H := event_moment (X.noise n (X.selections.support C) (StepOn.patternOf C)) Set.univ
    MeasurableSet.univ (noiseSize X C V) (noiseSize_measurable X C V) (noiseSize_nonneg X C V)
    md M 1 hM zero_le_one (by simpa only [Measure.restrict_univ] using h)
  simpa only [Set.indicator_univ,one_mul] using H

end SigmaModel.WeightFactor

