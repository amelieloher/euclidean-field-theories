module

public import Phi44.Statements.S1011.OneLink
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Extending a coupling by one backward link

The kernel construction in Step 1 of Theorem C, paper lines 3293–3301.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

/-- Pull a link kernel back along the interacting conditional mean. Under the
extended law its residual is independent of the entire upper state. -/
public theorem coupling_link_residual (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → X → ℝ} (ha : Measurable a)
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ]
    (S : Matrix X X ℝ)
    (hκ : ∀ u, (κ u).map (fun p => p.2 - u) = centredGaussian S) :
    (P ⊗ₘ κ.comap a ha).map (fun t => (t.1, t.2.2 - a t.1)) =
      P.prod (centredGaussian S) := by
  have : IsProbabilityMeasure (centredGaussian S) := by
    unfold centredGaussian
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_lintegral _ ?_
  intro f hf
  have hm : Measurable (fun t : Ω × ((X → ℝ) × (X → ℝ)) => (t.1, t.2.2 - a t.1)) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_snd).sub (ha.comp measurable_fst))
  have hmf : Measurable (fun t : Ω × ((X → ℝ) × (X → ℝ)) => f (t.1, t.2.2 - a t.1)) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hmf, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun w => ?_
  change (∫⁻ p, f (w, p.2 - a w) ∂κ (a w)) = ∫⁻ z, f (w, z) ∂centredGaussian S
  rw [← hκ (a w)]
  exact (lintegral_map (hf.comp (measurable_const.prodMk measurable_id))
    (measurable_snd.sub measurable_const)).symm

/-- The extension has the prescribed interacting marginal at the new level,
stated against nonnegative tests. -/
public theorem coupling_link_interacting (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → X → ℝ} (ha : Measurable a)
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ]
    (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (hκ : ∀ᵐ u ∂P.map a, (κ u).map Prod.fst = linkLaw S V u)
    {f : (X → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t.2.1 ∂(P ⊗ₘ κ.comap a ha)) =
      ∫⁻ u, ∫⁻ z, f z ∂linkLaw S V u ∂P.map a := by
  have hmf : Measurable (fun t : Ω × ((X → ℝ) × (X → ℝ)) => f t.2.1) :=
    hf.comp (measurable_fst.comp measurable_snd)
  rw [Measure.lintegral_compProd hmf]
  have hmeas : Measurable (fun u => ∫⁻ p, f p.1 ∂κ u) :=
    (hf.comp measurable_fst).lintegral_kernel
  change (∫⁻ w, ∫⁻ p, f p.1 ∂κ (a w) ∂P) =
    ∫⁻ u, ∫⁻ z, f z ∂linkLaw S V u ∂P.map a
  rw [← lintegral_map hmeas ha]
  refine lintegral_congr_ae (hκ.mono fun u hu => ?_)
  change (∫⁻ p, f p.1 ∂κ u) = ∫⁻ z, f z ∂linkLaw S V u
  rw [← hu, lintegral_map hf measurable_fst]

omit [DecidableEq X] in
/-- The error in the new link, before the mean correction of line 3295, has
the same integrated cost as in the random-mean link estimate. -/
public theorem coupling_link_cost (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → X → ℝ} (ha : Measurable a)
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ] (v : X → ℝ) :
    (∫⁻ t, ENNReal.ofReal ((v ⬝ᵥ (t.2.1 - t.2.2)) ^ 2) ∂(P ⊗ₘ κ.comap a ha)) =
      ∫⁻ u, ∫⁻ p, ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2) ∂κ u ∂P.map a := by
  have hcost : Measurable (fun p : (X → ℝ) × (X → ℝ) =>
      ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2)) := by
    refine Measurable.ennreal_ofReal ((Finset.measurable_sum _ fun x _ => ?_).pow_const 2)
    exact measurable_const.mul
      (((measurable_pi_apply x).comp measurable_fst).sub ((measurable_pi_apply x).comp measurable_snd))
  have hmc : Measurable (fun t : Ω × ((X → ℝ) × (X → ℝ)) =>
      ENNReal.ofReal ((v ⬝ᵥ (t.2.1 - t.2.2)) ^ 2)) := hcost.comp measurable_snd
  rw [Measure.lintegral_compProd hmc, lintegral_map hcost.lintegral_kernel ha]
  rfl

omit [DecidableEq X] in
/-- Algebra for the telescope (paper lines 3295 and 3299). The conditional
means at the two upper states are images under the same regression matrix. -/
public theorem coupling_link_telescope {Y : Type*} [Fintype Y]
    (A : Matrix X Y ℝ) (v φ ψ' : X → ℝ) (φup ψup : Y → ℝ) :
    v ⬝ᵥ (φ - (ψ' + A *ᵥ (ψup - φup))) =
      v ⬝ᵥ (φ - ψ') + (Aᵀ *ᵥ v) ⬝ᵥ (φup - ψup) := by
  have h : φ - (ψ' + A *ᵥ (ψup - φup)) =
      (φ - ψ') + A *ᵥ (φup - ψup) := by
    rw [show ψup - φup = -(φup - ψup) by abel, Matrix.mulVec_neg]
    abel
  rw [h, dotProduct_add, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

end Phi44.Proofs
