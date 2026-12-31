module

public import SigmaModel.Proofs.Point.Quadratic.HarmonicEnergy
public import SigmaModel.Proofs.Point.OffSupport.Energy

/-! The supported one-site harmonic gradient at time zero, L7748 and L7760.
The singleton local test is adapted from Point/Quadratic/HarmonicEnergy.lean in this repository. -/

public section

open MeasureTheory

namespace SigmaModel.PointEarlyWeightTools

open Bg

/-- The initial harmonic gradients can be chosen supported at the source site. -/
theorem harmonic_supported_energy {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n l : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ]
    (hG : Spectrum.IsClosedGraph (gradGraph μ)) (x : ι) :
    ∃ d : (Fin l → Fin n) → FormL2 μ,
      (∀ i, WithLp.toLp 2 (harmonicL2 μ l x i, d i) ∈ gradGraph μ) ∧
      (∑ i, ‖d i‖ ^ 2) = spinEigenvalue n l ∧
      ∀ i, ∀ᵐ z ∂μ.prod Measure.count, z.2 ≠ x → d i z = 0 := by
  classical
  obtain ⟨d, hd, he⟩ := PointQuadratic.harmonicL2_energy hn μ x (l := l)
  refine ⟨d, hd, he, fun i => ?_⟩
  obtain ⟨P, c, hc⟩ := Harmonics.proof n l hn
  let H := spinHarmonic P c
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := (HarmonicIdentities.proof n l hn P c hc).1
  let F : LocalFun ι n :=
    { sites := {x}
      toFun := fun u => (H (u ⟨x, Finset.mem_singleton_self x⟩) i : ℝ)
      smooth := Complex.ofRealCLM.contDiff.comp
        ((show Tensor n l →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp
          (hH.comp (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ({x} : Finset ι) => Amb n)
            ⟨x, Finset.mem_singleton_self x⟩).contDiff)) }
  let g (z : Config ι n × ι) := F.grad z.1 z.2
  have hzero (z : Config ι n × ι) (hz : z.2 ≠ x) : g z = 0 := by
    have hn : z.2 ∉ F.sites := by simpa [F] using hz
    ext j
    simp [g, LocalFun.grad, LocalFun.ambGrad, hn]
  have hm : Measurable g := measurable_from_prod_countable_left fun y =>
    (ModelClosable.continuous_grad F y).measurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (ModelClosable.continuous_grad F x).continuousOn
  have hg : MemLp g 2 (μ.prod Measure.count) := by
    apply MemLp.of_bound hm.aestronglyMeasurable |C|
    filter_upwards with z
    by_cases hz : z.2 = x
    · change ‖F.grad z.1 z.2‖ ≤ |C|
      rw [hz]
      exact (hC z.1 trivial).trans (le_abs_self C)
    · simp [hzero z hz]
  have hgraph : WithLp.toLp 2 (harmonicL2 μ l x i, hg.toLp g) ∈ gradGraph μ := by
    apply Submodule.le_topologicalClosure _ (Submodule.subset_span _)
    refine ⟨F, ?_, hg.coeFn_toLp⟩
    filter_upwards [(memLp_harmonic μ l x i).coeFn_toLp] with q hq
    change (harmonicL2 μ l x i : Config ι n → ℂ) q = _
    rw [harmonicL2, hq]
    simp [F, LocalFun.val, H, (HarmonicDefs.proof n l P c hc).2 (q x)]
  rw [RangeOffSupport.gradient_unique hG (hd i) hgraph]
  filter_upwards [hg.coeFn_toLp] with z hz hzx
  exact hz.trans (hzero z hzx)

end SigmaModel.PointEarlyWeightTools
