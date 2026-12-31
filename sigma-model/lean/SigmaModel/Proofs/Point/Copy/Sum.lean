module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Cost.PathLength.LossNorm
public import SigmaModel.Proofs.Cost.TraceLow.Norms
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.KernelLimits
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools

/-! `PointProjectLift.Stmt`, L7582–L7587 and L8004–L8012.
The slow component of the conditional graph projection obeys finite Minkowski. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.PointCopy

open FormCalc Bg

/-- Square moments of the local array imply square moments of the conditional
array on almost every fibre. -/
theorem restricted_memLp_ae {n t w d : ℕ} (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site t w)) {μ : Measure (Config (Site t w) n)}
    (hμ : μ.bind (condUpdate β Q) = μ)
    (V : Config (Site t w) n → Idx (Site t w) n d → ℝ)
    (hV : Measurable V)
    (hm : MemLp (fun q => arr (boxArr Q V q (Q.restrict q))) 2 μ) :
    ∀ᵐ η ∂μ, MemLp (fun q => arr (boxArr Q V η q)) 2 (condLaw β Q η) := by
  let f (q : Config (Site t w) n) := arr (fun I : Idx Q n d =>
    V q (fun k => ((I k).1.val, (I k).2)))
  have hf : Measurable f := FibreFields.continuous_arr.measurable.comp
    (Measurable.of_eval fun I => (measurable_pi_apply _).comp hV)
  have he (η : Config (Site t w) n) : glue Q (Q.restrict η) η = η := by
    funext x
    by_cases hx : x ∈ Q <;> simp [glue, hx]
  have hm' : MemLp f 2 μ := by
    have eq : (fun q => arr (boxArr Q V q (Q.restrict q))) = f := by
      funext η
      change arr (fun I : Idx Q n d => V (glue Q (Q.restrict η) η)
        (fun k => ((I k).1.val, (I k).2))) = f η
      rw [he]
    exact eq ▸ hm
  obtain ⟨κ, _, hk⟩ := CondUpdateKernel.proof n t w hn β Q
  have hinv : κ ∘ₘ μ = μ := by
    change μ.bind (fun η => κ η) = _
    simpa only [hk] using hμ
  filter_upwards [ae_memLp_two_kernel κ hf (hinv.symm ▸ hm')] with η hη
  rw [hk, condUpdate] at hη
  exact hη.comp_of_map (continuous_glue Q η).measurable.aemeasurable

/-- The conditional slow component is linear on finite sums of square-integrable arrays. -/
theorem slow_component_sum {n t w d : ℕ} (β r : ℝ) (Q : Finset (Site t w))
    {ι : Type} [Fintype ι]
    (V : ι → Config (Site t w) n → Idx (Site t w) n d → ℝ)
    (η : Config (Site t w) n)
    (hV : ∀ j, MemLp (fun q => arr (boxArr Q (V j) η q)) 2 (condLaw β Q η)) :
    (boxPair β r Q (fun q I => ∑ j, V j q I) η).fst =
      ∑ j, (boxPair β r Q (V j) η).fst := by
  classical
  have hc : boxCls β Q (fun q I => ∑ j, V j q I) η = ∑ j, boxCls β Q (V j) η := by
    change cls (condLaw β Q η) (fun q I => ∑ j, boxArr Q (V j) η q I) = _
    exact CostBudget.cls_finsetSum Finset.univ (fun j => boxArr Q (V j) η)
      (fun j _ => hV j)
  have he : WithLp.toLp 2
      (∑ j, boxCls β Q (V j) η, (0 : FormSp ℝ (condLaw β Q η) (d + 1))) =
      ∑ j, WithLp.toLp 2
        (boxCls β Q (V j) η, (0 : FormSp ℝ (condLaw β Q η) (d + 1))) := by
    rw [← WithLp.toLp_sum]
    congr 1
    apply Prod.ext
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]
      simp
  simp only [boxPair, minPair, hc, he, map_sum]
  rw [← WithLp.ofLp_fst, WithLp.ofLp_sum, Prod.fst_sum]
  simp only [WithLp.ofLp_fst]

end SigmaModel.PointCopy
