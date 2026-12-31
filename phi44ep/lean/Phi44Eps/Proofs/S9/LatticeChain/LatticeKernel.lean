module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.Probability.Kernel.Defs
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Local
import Phi44Eps.Proofs.S9.LatticeChain.BoxTilt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The free state on `ℤ³` as a kernel in the source

Paper `paper/phi44eps.tex`, line 2999: "given `(h_u)_{u ≥ r}` the field has the law `E_{r,h_r}`". For a conditional law the free state has to be a measurable function of the source. The sources
are those of at most linear growth (`linearSources`), a measurable set. There the free state is the limit of the free laws in boxes, so it is measurable (`exists_latticeKernel`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs.LatticeChain

/-- The sources of at most linear growth. -/
@[expose] def linearSources : Set Field := {k | ∃ a, HasGrowth a 1 k}

theorem measurableSet_linearSources : MeasurableSet linearSources := by
  have h : linearSources = ⋃ n : ℕ, ⋂ x : Site, {k : Field | |k x| ≤ n * (1 + siteNorm x) ^ 1} := by
    ext k
    simp only [linearSources, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨n, hn⟩ := exists_nat_ge a
      have h0 (x : Site) : 0 ≤ siteNorm x := norm_nonneg _
      exact ⟨n, fun x => (ha x).trans (mul_le_mul_of_nonneg_right hn (by have := h0 x; positivity))⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn⟩
  rw [h]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun x =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply x)) measurable_const

/-- There is a Markov kernel that is the free state with the source `k` for every `k` of at most linear growth. -/
theorem exists_latticeKernel {g : ℝ≥0∞} (hg : 0 < g) {b : ℝ} {J : Site → ℝ} (hE : ∀ k ∈ linearSources, FreeStateExists g b J k) :
    ∃ κ : Kernel Field Field, IsMarkovKernel κ ∧ ∀ k ∈ linearSources, κ k = freeState g b J k := by
  classical
  let κ₀ : Field → Measure Field := fun k => if k ∈ linearSources then freeState g b J k else Measure.dirac 0
  have hp (k : Field) : IsProbabilityMeasure (κ₀ k) := by
    by_cases hk : k ∈ linearSources
    · simp only [κ₀, hk, ite_true]
      exact (hE k hk).1
    · simp only [κ₀, hk, ite_false]
      infer_instance
  -- the means of bounded continuous functions are measurable
  have hu (u : Field →ᵇ ℝ) : Measurable fun k => ∫ φ, u φ ∂κ₀ k := by
    have hm (n : ℕ) : Measurable fun k => if k ∈ linearSources then ∫ φ, u φ ∂boxLaw g b J (box n) k else u 0 := by
      have h1 : StronglyMeasurable fun p : Field × Field => u p.2 := (u.continuous.measurable.comp measurable_snd).stronglyMeasurable
      have hK := isMarkovKernel_boxKernel hg b J (box n)
      exact Measurable.ite measurableSet_linearSources (h1.integral_kernel_prod_right' (κ := boxKernel g b J (box n))).measurable measurable_const
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun k => ?_)
    by_cases hk : k ∈ linearSources
    · simp only [κ₀, hk, ite_true]
      exact Sources.tendsto_of_convergesLocally (fun n => Sources.hasExpMoments_boxLaw hg b J (box n) k) (hE k hk).1 (hE k hk).2 u
    · simp only [κ₀, hk, ite_false, integral_dirac]
      exact tendsto_const_nhds
  have hmeas : Measurable κ₀ := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {F : Set Field | IsClosed F}) ?_ isPiSystem_isClosed fun F hF => ?_
    · rw [BorelSpace.measurable_eq (α := Field), borel_eq_generateFrom_isClosed]
    · refine measurable_of_tendsto_metrizable (f := fun n k => ∫⁻ φ, hF.apprSeq n φ ∂κ₀ k) (fun n => ?_)
        (tendsto_pi_nhds.2 fun k => HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (κ₀ k))
      let u : Field →ᵇ ℝ := ⟨⟨fun φ => (hF.apprSeq n φ : ℝ), NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩, (hF.apprSeq n).map_bounded'⟩
      have h1 (k : Field) : ∫⁻ φ, hF.apprSeq n φ ∂κ₀ k = ENNReal.ofReal (∫ φ, u φ ∂κ₀ k) := lintegral_coe_eq_integral _ (u.integrable (κ₀ k))
      simp only [h1]
      exact ENNReal.measurable_ofReal.comp (hu u)
  exact ⟨⟨κ₀, hmeas⟩, ⟨hp⟩, fun k hk => ite_eq_left hk⟩

end Phi44Eps.Proofs.LatticeChain
