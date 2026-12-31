module

public import SigmaModel.Proofs.Cost.TraceLow.Conditional

/-! Conditional averaging of the two discrepancy terms of MobMatrix, L5369–L5372. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.MobMatrix

open Bg

/-- Conditional averaging contracts the real moment of any measurable finite-Lp test.
This extends CostTraceLow.conditional_moment to unbounded tests. -/
theorem conditional_moment_memLp {n R : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site R R)) (p : ℝ) (hp : 1 ≤ p)
    (f : Config (Site R R) n → ℝ) (hf : Measurable f)
    (hmem : MemLp f (ENNReal.ofReal p) (torusLaw β R R n)) :
    let μ := torusLaw β R R n
    Measurable (fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η) ∧
    eLpNorm (fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ := by
  dsimp only
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  obtain ⟨κ, hκ, he⟩ := CondUpdateKernel.proof n R R hn β Q
  have hinv : μ.bind κ = μ := by
    have h := (TorusDisintegration.proof n hn β R R).2 Q
    change μ.bind (⇑κ) = μ
    rw [show (⇑κ) = fun η => condUpdate β Q η from funext he]
    exact h
  have hm : MemLp f (ENNReal.ofReal p) (μ.bind κ) := by rwa [hinv]
  have hj := LpTools.proof.2.2.2.2.1 _ _ ℝ μ κ p f hp hm
  rw [hinv] at hj
  have hnorm : eLpNorm (fun η => ∫ q, f q ∂κ η) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ := by
    apply (ENNReal.toReal_le_toReal hj.2.1.eLpNorm_ne_top hmem.eLpNorm_ne_top).1
    simpa only [toReal_eLpNorm] using hj.2.2
  have hEq (η : Config (Site R R) n) :
      (∫ q, f q ∂κ η) = ∫ q, f (glue Q q η) ∂condLaw β Q η := by
    rw [he η]
    exact integral_map (continuous_glue Q η).measurable.aemeasurable hf.aestronglyMeasurable
  simp_rw [hEq] at hnorm
  refine ⟨?_, hnorm⟩
  simpa only [← hEq] using hf.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable

/-- Gluing with exterior-equal configurations gives the same updated configuration. -/
theorem glue_congr_exterior {R n : ℕ} (Q : Finset (Site R R))
    {η η' : Config (Site R R) n} (h : Set.EqOn η η' (Q : Set (Site R R))ᶜ)
    (q : Config Q n) : glue Q q η = glue Q q η' := by
  funext x
  by_cases hx : x ∈ Q
  · simp [glue, hx]
  · simpa [glue, hx] using h (show x ∈ (Q : Set (Site R R))ᶜ from hx)

/-- The discrepancy average is exterior-measurable, simultaneously for all rotation matrices. -/
theorem discrepancy_average {R n : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site R R)) (p δ : ℝ) (hp : 1 ≤ p)
    (f : Config (Site R R) n → ℝ) (hf : Measurable f) (hf₀ : ∀ q, 0 ≤ f q)
    (hfLp : eLpNorm f (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal δ) :
    let X := fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η
    Measurable X ∧
    (∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → X η = X η') ∧
    eLpNorm X (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal δ ∧
    (∀ η, 0 ≤ X η) := by
  have hmem : MemLp f (ENNReal.ofReal p) (torusLaw β R R n) :=
    memLp_iff.mpr (hfLp.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hm, hb⟩ := conditional_moment_memLp hn β Q p hp f hf hmem
  refine ⟨hm, ?_, hb.trans hfLp, fun η => integral_nonneg fun q => hf₀ _⟩
  intro η η' he
  dsimp only
  have hglue (q : Config Q n) := glue_congr_exterior Q he q
  simp_rw [condLaw, hglue]

end SigmaModel.MobMatrix
