module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Proofs.S9.LatticeChain.LatticeKernel
import Phi44Eps.Proofs.Foundations.FerroContinuity.Law
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Local
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S1112.Innovation.Kernel

/-!
# The mean `m_u(k)` as a function of the length and the source

Paper `paper/phi44eps.tex`, lines 3912–3929. The drift of (e.scal.innov) is integrated over the lengths `u` along the random sources `h_u`, so `m_u(k)(y)` has to be a measurable function of
the pair `(u,k)`. For sources of at most linear growth it is the limit of the means of the free laws in boxes, which are continuous in `(u,k)`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsInnovation

open Phi44Eps.Proofs.LatticeChain

variable {ε lam : ℝ} {g : ℝ≥0∞}

open Classical in
/-- `m_u(k)(y)` for `u > 0` and sources `k` of at most linear growth, and `0` otherwise. -/
@[expose] noncomputable def meanAt (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (y : Site) (p : ℝ × Field) : ℝ :=
  if p.2 ∈ linearSources then if p ∈ {q : ℝ × Field | 0 < q.1} then fieldMean (cutLaw ε g lam p.1 p.2) y else 0 else 0

theorem meanAt_eq {u : ℝ} (hu : 0 < u) {k : Field} (hk : k ∈ linearSources) (y : Site) : meanAt ε g lam y (u, k) = fieldMean (cutLaw ε g lam u k) y := by
  simp [meanAt, hu, hk]

private theorem expBounded_extendZero (Λ : Finset Site) (y : Site) : ExpBounded fun φ : Λ → ℝ => extendZero Λ φ y := by
  by_cases hy : y ∈ Λ
  · simpa [extendZero, hy] using Sources.expBounded_monomial (m := 1) fun _ => (⟨y, hy⟩ : Λ)
  · refine ⟨0, fun φ => ?_⟩
    simp [extendZero, hy]

/-- The mean in a box is continuous in the length and the source. -/
private theorem continuousOn_boxMean (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (Λ : Finset Site) (y : Site) :
    ContinuousOn (fun p : ℝ × Field => ∫ φ, φ y ∂boxLaw g (-lam) (interactionKernel ε lam (cutKernel ε p.1)) Λ p.2) {p | 0 < p.1} := by
  intro p₀ hp₀
  have h1 (p : ℝ × Field) : ∫ φ, φ y ∂boxLaw g (-lam) (interactionKernel ε lam (cutKernel ε p.1)) Λ p.2 =
      ∫ φ, extendZero Λ φ y ∂ferroLaw g (-lam) (kernelMatrix (interactionKernel ε lam (cutKernel ε p.1)) Λ) fun x : Λ => p.2 x := by
    rw [boxLaw, integral_map (measurable_extendZero Λ).aemeasurable (measurable_pi_apply y).aestronglyMeasurable, finiteLaw]
  simp only [h1]
  have hJ (x z : Λ) : Tendsto (fun p : ℝ × Field => kernelMatrix (interactionKernel ε lam (cutKernel ε p.1)) Λ x z) (𝓝 p₀)
      (𝓝 (kernelMatrix (interactionKernel ε lam (cutKernel ε p₀.1)) Λ x z)) := by
    have h2 := (hasDerivAt_cutKernel hε hp₀ (x.1 - z.1)).continuousAt
    exact (tendsto_const_nhds.add (h2.tendsto.comp (continuous_fst.tendsto p₀))).neg
  refine ContinuousAt.continuousWithinAt ?_
  exact (ferroLawContinuous Λ (ℝ × Field) (𝓝 p₀) (fun _ => g) (fun _ => -lam) _ (fun p x => p.2 x) g (-lam) _ (fun x => p₀.2 x) (.of_forall fun _ => hg) hg
    tendsto_const_nhds (fun x y _ => hJ x y) (fun x => ((continuous_apply x.1).comp continuous_snd).tendsto p₀) (fun _ x => hJ x x)
    (fun h x => by simp only [h, ite_true]; exact tendsto_const_nhds) _ ((continuous_apply y).comp (GrowingSource.continuous_extendZero Λ)) (expBounded_extendZero Λ y)).2.2

/-- **The mean is a measurable function of the length and the source.** -/
theorem measurable_meanAt (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (y : Site) : Measurable (meanAt ε g lam y) := by
  classical
  have hs : MeasurableSet {p : ℝ × Field | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
  have hG : MeasurableSet {p : ℝ × Field | p.2 ∈ linearSources} := measurable_snd measurableSet_linearSources
  let F (n : ℕ) (p : ℝ × Field) : ℝ := if p.2 ∈ linearSources then
    if p ∈ {q : ℝ × Field | 0 < q.1} then ∫ φ, φ y ∂boxLaw g (-lam) (interactionKernel ε lam (cutKernel ε p.1)) (box n) p.2 else 0 else 0
  have hF (n : ℕ) : Measurable (F n) :=
    Measurable.ite hG ((continuousOn_boxMean hε hg (box n) y).measurable_piecewise (g := fun _ => 0) continuousOn_const hs) measurable_const
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun p => ?_)
  by_cases h1 : p.2 ∈ linearSources
  · by_cases h2 : 0 < p.1
    · simp only [F, meanAt, h1, h2, mem_ofPred_eq, ite_true]
      exact (GrowingSource.isLocal_apply y).tendsto_integral (latticeLawExists_of_mem hε hg hlam h2 h1).2
    · simp only [F, meanAt, h1, h2, mem_ofPred_eq, ite_true, ite_false]
      exact tendsto_const_nhds
  · simp only [F, meanAt, h1, ite_false]
    exact tendsto_const_nhds

end Phi44Eps.Proofs.ObsInnovation
