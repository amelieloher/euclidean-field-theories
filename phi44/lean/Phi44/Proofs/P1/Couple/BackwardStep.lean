module

public import Phi44.Proofs.P1.Couple.LinkExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# One step of the descending coupling construction

Coupling the next pair of fields and transporting the directional error,
paper lines 3293–3301 and 3322–3326.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

omit [Fintype X] [DecidableEq X] in
public theorem coupling_mulVec_measurable (A : Matrix X Y ℝ) :
    Measurable (fun z => A *ᵥ z) :=
  Measurable.of_eval fun i => Finset.measurable_sum _ fun j _ =>
    (measurable_const (a := A i j)).mul (measurable_pi_apply j)

private theorem measurable_pair_dotSub {Z : Type*} [Fintype Z] (v : Z → ℝ) :
    Measurable (fun p : (Z → ℝ) × (Z → ℝ) => v ⬝ᵥ (p.1 - p.2)) :=
  Finset.measurable_sum _ fun x _ => measurable_const.mul
    (((measurable_pi_apply x).comp measurable_fst).sub ((measurable_pi_apply x).comp measurable_snd))

/-- The kernel extension and mean correction give a coupling on the lower
level. Its error is bounded by the raw link error plus the upper error
tested against the adjoint regression matrix. -/
public theorem coupling_backward_step (P : Measure ((Y → ℝ) × (Y → ℝ))) [IsProbabilityMeasure P]
    (A : Matrix X Y ℝ) (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ)
    (κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ))) [IsMarkovKernel κ]
    (hGauss : ∀ a, (κ a).map (fun p => p.2 - a) = centredGaussian S)
    (hGibbs : ∀ᵐ a ∂P.map (fun p => A *ᵥ p.1), (κ a).map Prod.fst = linkLaw S V a)
    (μ : Measure (X → ℝ))
    (hμ : ∀ f : (X → ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ a, ∫⁻ x, f x ∂linkLaw S V a ∂P.map (fun p => A *ᵥ p.1)) = ∫⁻ x, f x ∂μ) :
    let a := fun p : (Y → ℝ) × (Y → ℝ) => A *ᵥ p.1
    let ha := (coupling_mulVec_measurable A).comp measurable_fst
    let R := P ⊗ₘ κ.comap a ha
    ∃ Q : Measure ((X → ℝ) × (X → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ ∧
      Q.map Prod.snd = (P.prod (centredGaussian S)).map (fun p => p.2 + A *ᵥ p.1.2) ∧
      ∀ v : X → ℝ,
        eLpNorm (fun p : (X → ℝ) × (X → ℝ) => v ⬝ᵥ (p.1 - p.2)) 2 Q ≤
          eLpNorm (fun p => v ⬝ᵥ (p.2.1 - p.2.2)) 2 R +
          eLpNorm (fun p : (Y → ℝ) × (Y → ℝ) => (Aᵀ *ᵥ v) ⬝ᵥ (p.1 - p.2)) 2 P := by
  intro a ha R
  let e := fun p : ((Y → ℝ) × (Y → ℝ)) × ((X → ℝ) × (X → ℝ)) =>
    (p.2.1, p.2.2 + A *ᵥ (p.1.2 - p.1.1))
  have he : Measurable e := (measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).add
      ((coupling_mulVec_measurable A).comp
        ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst))))
  have hR : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  let Q := R.map e
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 hR
  refine ⟨Q, hQ, ?_, ?_, fun v => ?_⟩
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [show Q = R.map e by rfl, Measure.map_map measurable_fst he,
      lintegral_map hf (measurable_fst.comp he)]
    change (∫⁻ p, f p.2.1 ∂R) = ∫⁻ x, f x ∂μ
    exact (coupling_link_interacting P ha κ S V hGibbs hf).trans (hμ f hf)
  · let r := fun p : ((Y → ℝ) × (Y → ℝ)) × ((X → ℝ) × (X → ℝ)) =>
      (p.1, p.2.2 - a p.1)
    let k := fun p : ((Y → ℝ) × (Y → ℝ)) × (X → ℝ) => p.2 + A *ᵥ p.1.2
    have hr : Measurable r := measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).sub (ha.comp measurable_fst))
    have hk : Measurable k := measurable_snd.add
      ((coupling_mulVec_measurable A).comp (measurable_snd.comp measurable_fst))
    have hcomp : Prod.snd ∘ e = k ∘ r := by
      funext p
      change p.2.2 + A *ᵥ (p.1.2 - p.1.1) = p.2.2 - A *ᵥ p.1.1 + A *ᵥ p.1.2
      rw [Matrix.mulVec_sub]
      abel
    have hres : R.map r = P.prod (centredGaussian S) :=
      coupling_link_residual P (a := a) ha κ S hGauss
    rw [show Q = R.map e by rfl, Measure.map_map measurable_snd he, hcomp,
      ← Measure.map_map hk hr, hres]
  · let test := fun p : (X → ℝ) × (X → ℝ) => v ⬝ᵥ (p.1 - p.2)
    let testUp := fun p : (Y → ℝ) × (Y → ℝ) => (Aᵀ *ᵥ v) ⬝ᵥ (p.1 - p.2)
    have htest := measurable_pair_dotSub v
    have htestUp := measurable_pair_dotSub (Aᵀ *ᵥ v)
    have htel : test ∘ e = (test ∘ Prod.snd) + (testUp ∘ Prod.fst) := by
      funext p
      exact coupling_link_telescope A v p.2.1 p.2.2 p.1.1 p.1.2
    change eLpNorm test 2 (R.map e) ≤ eLpNorm (test ∘ Prod.snd) 2 R + eLpNorm testUp 2 P
    rw [eLpNorm_map_measure htest.aestronglyMeasurable he.aemeasurable, htel]
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq ?_
    rw [← eLpNorm_map_measure htestUp.aestronglyMeasurable measurable_fst.aemeasurable]
    change _ + eLpNorm testUp 2 R.fst = _
    rw [show R.fst = P from Measure.fst_compProd P _]

end Phi44.Proofs
