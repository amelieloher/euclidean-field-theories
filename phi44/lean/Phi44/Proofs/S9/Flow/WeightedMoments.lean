module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Phi44.Proofs.S9.Flow.WeightedField

/-!
# Weighted field moment bounds

Minkowski's inequality upgrades summable envelopes for the coordinate
moments to moments of the weighted field norm, as used in lines
2940 and 2952.
-/

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- A summable majorant for the coordinate Lᵖ norms bounds the Lᵖ norm
of the ℓ¹ field. Coordinates here already include their site weights. -/
public theorem criticalFlow_weightedMoments {ι : Type*} [Countable ι]
    [MeasurableSpace ((lp (fun _ : ι => ℝ) 1))] [BorelSpace ((lp (fun _ : ι => ℝ) 1))] {μ : Measure ((lp (fun _ : ι => ℝ) 1))}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ι → ℝ} (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    (h : ∀ i, eLpNorm (fun x : (lp (fun _ : ι => ℝ) 1) => x i) p μ ≤ ENNReal.ofReal (B i)) :
    MemLp (id : (lp (fun _ : ι => ℝ) 1) → (lp (fun _ : ι => ℝ) 1)) p μ ∧
      eLpNorm (id : (lp (fun _ : ι => ℝ) 1) → (lp (fun _ : ι => ℝ) 1)) p μ ≤ ENNReal.ofReal (∑' i, B i) := by
  classical
  let : SeparableSpace ((lp (fun _ : ι => ℝ) 1)) := criticalFlow_separableField
  let : SecondCountableTopology ((lp (fun _ : ι => ℝ) 1)) := UniformSpace.secondCountable_of_separable _
  let G (i : ι) (x : (lp (fun _ : ι => ℝ) 1)) := ‖x i‖
  let F (s : Finset ι) := ∑ i ∈ s, G i
  have hc (i : ι) : Continuous (fun x : (lp (fun _ : ι => ℝ) 1) => x i) :=
    (lp.evalCLM ℝ (fun _ : ι => ℝ) 1 i).continuous
  have hG (i : ι) : eLpNorm (G i) p μ ≤ ENNReal.ofReal (B i) := by
    exact (eLpNorm_norm _ (hc i).aestronglyMeasurable).trans_le (h i)
  have hF (s : Finset ι) : eLpNorm (F s) p μ ≤ ENNReal.ofReal (∑' i, B i) := by
    refine (eLpNorm_sum_le hp).trans ?_
    have hs : ∑ i ∈ s, ENNReal.ofReal (B i) ≤ ENNReal.ofReal (∑' i, B i) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hB0 i)]
      exact ENNReal.ofReal_le_ofReal (hB.sum_le_tsum s fun i _ => hB0 i)
    exact (Finset.sum_le_sum fun i _ => hG i).trans hs
  have hm (s : Finset ι) : AEStronglyMeasurable (F s) μ := by
    let H : (lp (fun _ : ι => ℝ) 1) → ℝ := fun x => ∑ i ∈ s, G i x
    have hh : Continuous H := continuous_finsetSum _ fun i _ => (hc i).norm
    have he : F s = H := by
      funext x
      simp only [F, Finset.sum_apply, H]
    rw [he]
    exact hh.aestronglyMeasurable
  have ht (x : (lp (fun _ : ι => ℝ) 1)) : Tendsto (fun s => F s x) atTop (𝓝 ‖x‖) := by
    have hs := lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x
    change Tendsto _ atTop _ at hs
    simpa only [ENNReal.toReal_one, Real.rpow_one, F, G, Finset.sum_apply] using hs
  have hn := Lp.eLpNorm_le_of_ae_tendsto (μ := μ) (.of_forall hF) hm
    continuous_norm.aestronglyMeasurable (ae_of_all _ ht)
  have hn' : eLpNorm (id : (lp (fun _ : ι => ℝ) 1) → (lp (fun _ : ι => ℝ) 1)) p μ ≤ ENNReal.ofReal (∑' i, B i) :=
    (eLpNorm_norm _ continuous_id.aestronglyMeasurable).symm.trans_le hn
  exact ⟨hn'.trans_lt ENNReal.ofReal_lt_top, hn'⟩

end Phi44.Proofs
