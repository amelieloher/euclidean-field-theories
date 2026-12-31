module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Phi44.Proofs.S9.Flow.WeightedField
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted weak limits from finite-coordinate Fourier tests

Tightness gives a cluster law. Finite-coordinate Fourier tests
determine that law, because any continuous linear functional on ℓ¹
can be tested on the finite truncations of its argument.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

namespace Phi44.Proofs

private noncomputable def test {ι : Type*} (s : Finset ι) (a : ι → ℝ) : (lp (fun _ : ι => ℝ) 1) →ᵇ ℂ := by
  let L (x : (lp (fun _ : ι => ℝ) 1)) := ∑ i ∈ s, a i * x i
  have hc : Continuous L := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (lp.evalCLM ℝ (fun _ : ι => ℝ) 1 i).continuous
  refine ⟨⟨fun x => Complex.exp ((L x : ℂ) * Complex.I),
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul continuous_const)⟩, ⟨2, ?_⟩⟩
  intro x y
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)

private theorem test_norm {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : (lp (fun _ : ι => ℝ) 1)) :
    ‖test s a x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem finite_test_tendsto {ι : Type*} [DecidableEq ι] (L : StrongDual ℝ ((lp (fun _ : ι => ℝ) 1))) (x : (lp (fun _ : ι => ℝ) 1)) :
    Tendsto (fun s : Finset ι => test s (fun i => L (lp.single 1 i 1)) x) atTop
      (𝓝 (Complex.exp ((L x : ℂ) * Complex.I))) := by
  classical
  let a (i : ι) := L (lp.single 1 i 1)
  have hh := L.continuous.continuousAt.tendsto.comp
    (lp.hasSum_single (show (1 : ℝ≥0∞) ≠ ⊤ from ENNReal.one_ne_top) x)
  change Tendsto _ atTop _ at hh
  have hs (s : Finset ι) : L (∑ i ∈ s, lp.single 1 i (x i)) = ∑ i ∈ s, a i * x i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hsingle : (lp.single 1 i (x i) : (lp (fun _ : ι => ℝ) 1)) = x i • lp.single 1 i 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  have hsum : Tendsto (fun s : Finset ι => ∑ i ∈ s, a i * x i) atTop (𝓝 (L x)) := by
    simpa only [Function.comp_def, hs] using hh
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hsum).mul_const Complex.I)

private theorem finite_tests_determine {ι : Type*} [Countable ι]
    [MeasurableSpace ((lp (fun _ : ι => ℝ) 1))] [BorelSpace ((lp (fun _ : ι => ℝ) 1))] [SecondCountableTopology ((lp (fun _ : ι => ℝ) 1))]
    {μ ν : ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1))}
    (h : ∀ (s : Finset ι) (a : ι → ℝ), (∫ x, test s a x ∂(μ : Measure ((lp (fun _ : ι => ℝ) 1)))) =
      ∫ x, test s a x ∂(ν : Measure ((lp (fun _ : ι => ℝ) 1)))) : μ = ν := by
  classical
  have he (ξ : ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1))) (L : StrongDual ℝ ((lp (fun _ : ι => ℝ) 1))) :
      Tendsto (fun s : Finset ι => ∫ x, test s (fun i => L (lp.single 1 i 1)) x
        ∂(ξ : Measure ((lp (fun _ : ι => ℝ) 1)))) atTop (𝓝 (charFunDual (ξ : Measure ((lp (fun _ : ι => ℝ) 1))) L)) := by
    rw [charFunDual_apply]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact .of_forall fun s => (test s _).continuous.aestronglyMeasurable
    · exact .of_forall fun s => ae_of_all _ fun x => (test_norm s _ x).le
    · exact integrable_const _
    · exact ae_of_all _ fun x => finite_test_tendsto L x
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_charFunDual (funext fun L => tendsto_nhds_unique (he μ L) ?_)
  exact (he ν L).congr fun s => (h s _).symm

/-- If all finite-coordinate Fourier expectations have limits, a tight
sequence of weighted field laws converges weakly. -/
public theorem criticalFlow_weightedLimit {ι : Type*} [Countable ι]
    [MeasurableSpace ((lp (fun _ : ι => ℝ) 1))] [BorelSpace ((lp (fun _ : ι => ℝ) 1))]
    (μ : ℕ → ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1)))
    (hT : IsTightMeasureSet (range fun n => (μ n : Measure ((lp (fun _ : ι => ℝ) 1)))))
    (h : ∀ (s : Finset ι) (a : ι → ℝ), ∃ l : ℂ,
      Tendsto (fun n => ∫ x : (lp (fun _ : ι => ℝ) 1), Complex.exp ((↑(∑ i ∈ s, a i * x i) : ℂ) * Complex.I)
        ∂(μ n : Measure ((lp (fun _ : ι => ℝ) 1)))) atTop (𝓝 l)) :
    ∃ ν : ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1)), Tendsto μ atTop (𝓝 ν) := by
  let : SeparableSpace ((lp (fun _ : ι => ℝ) 1)) := criticalFlow_separableField
  let : SecondCountableTopology ((lp (fun _ : ι => ℝ) 1)) := UniformSpace.secondCountable_of_separable _
  have hcompact := isCompact_closure_of_isTightMeasureSet (S := range μ) (by
    rcases hT with hT
    convert hT using 1
    ext x
    simp only [mem_ofPred_eq, mem_range, exists_exists_eq_and])
  have hmem : ∀ᶠ n in atTop, μ n ∈ closure (range μ) :=
    .of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨ν, _, hν⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
  refine ⟨ν, hcompact.tendsto_nhds_of_unique_mapClusterPt hmem fun ξ _ hξ => ?_⟩
  refine finite_tests_determine fun s a => ?_
  let G (ρ : ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1))) := ∫ x, test s a x ∂(ρ : Measure ((lp (fun _ : ι => ℝ) 1)))
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro ρ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (tendsto_id (x := 𝓝 ρ)) (test s a)
  obtain ⟨l, hl⟩ := h s a
  have htest (ρ : ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1))) (hρ : MapClusterPt ρ atTop μ) : G ρ = l := by
    obtain ⟨u, hu, hg⟩ := (hρ.continuousAt_comp hG.continuousAt).tendsto_subseq
    exact tendsto_nhds_unique hg (hl.comp hu.tendsto_atTop)
  exact (htest ξ hξ).trans (htest ν hν).symm

end Phi44.Proofs
