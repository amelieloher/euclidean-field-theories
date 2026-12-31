module

public import SigmaModel.Defs.Cal.Averages
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The arithmetic average of the microscopic field and its conditional means
For `CalTestsLocal` and `CalTestsPosteriorIdentity`, P2:L4819–4825, L5160. The average
`Run.X` is measurable and bounded by `β^ν`, and so are the conditional mean `Reference.meanX`
and the posterior `Reference.Y`.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLocal

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool} {E : Reference D ref}

/-- `Run.X` as a function of the microscopic field alone. -/
theorem measurable_scaledAverage (j : Fin (s.J+1)) (x : s.LevelSite ref j) :
    Measurable (fun q : Level s ref 0 => s.β ^ spinNu s.n 1 •
      Cal.average s hs ref 0 j (fun y => (q y : Amb s.n)) x) := by
  have h : ∀ y : s.LevelSite ref 0, Measurable fun q : Level s ref 0 => (q y : Amb s.n) :=
    fun y => measurable_subtype_coe.comp (measurable_pi_apply y)
  have hsum : Measurable fun q : Level s ref 0 =>
      ∑ y ∈ descendants s hs ref 0 j {x}, (q y : Amb s.n) :=
    Finset.measurable_sum _ fun y _ => h y
  exact (hsum.const_smul ((descendants s hs ref 0 j {x}).card : ℝ)⁻¹).const_smul
    (s.β ^ spinNu s.n 1)

theorem measurable_X (j : Fin (s.J+1)) (x : s.LevelSite ref j) :
    Measurable (fun z : Run s ref => z.X hs j x) :=
  (measurable_scaledAverage j x).comp measurable_fst.fst

theorem norm_scaledAverage_le (hs : s.Valid) (j : Fin (s.J+1)) (x : s.LevelSite ref j)
    (q : Level s ref 0) :
    ‖s.β ^ spinNu s.n 1 • Cal.average s hs ref 0 j (fun y => (q y : Amb s.n)) x‖ ≤
      s.β ^ spinNu s.n 1 := by
  have hβ : 0 ≤ s.β := zero_le_one.trans (hs.2.2.2.2.1.trans hs.2.2.2.2.2.1)
  have h1 : ‖Cal.average s hs ref 0 j (fun y => (q y : Amb s.n)) x‖ ≤ 1 := by
    unfold Cal.average
    dsimp only
    set S := descendants s hs ref 0 j {x}
    rw [norm_smul, norm_inv, Real.norm_natCast]
    have hsum : ‖∑ y ∈ S, (q y : Amb s.n)‖ ≤ (S.card : ℝ) := by
      refine (norm_sum_le _ _).trans_eq ?_
      simp [norm_eq_of_mem_sphere]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans inv_mul_le_one
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hβ _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hβ _) h1

theorem norm_X_le (hs : s.Valid) (j : Fin (s.J+1)) (x : s.LevelSite ref j) (z : Run s ref) :
    ‖z.X hs j x‖ ≤ s.β ^ spinNu s.n 1 :=
  norm_scaledAverage_le hs j x z.q

theorem integrable_X (hs : s.Valid) (j : Fin (s.J+1)) (x : s.LevelSite ref j)
    (μ : Measure (Run s ref)) [IsFiniteMeasure μ] :
    Integrable (fun z : Run s ref => z.X hs j x) μ :=
  Integrable.of_bound (measurable_X j x).aestronglyMeasurable _
    (ae_of_all _ (norm_X_le hs j x))

theorem stronglyMeasurable_meanX (hM : E.Markov) (i j : Fin (s.J+1)) (x : s.LevelSite ref j) :
    StronglyMeasurable (fun V => E.meanX i j V x) := by
  have := hM.2.2.2.2.2.2.1 i
  exact (measurable_X (hs := hs) j x).stronglyMeasurable.integral_kernel (κ := E.givenV i)

theorem norm_meanX_le (hM : E.Markov) (i j : Fin (s.J+1)) (x : s.LevelSite ref j)
    (V : Level s ref i) : ‖E.meanX i j V x‖ ≤ s.β ^ spinNu s.n 1 := by
  have := hM.2.2.2.2.2.2.1 i
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ (norm_X_le hs j x))).trans ?_
  simp

theorem stronglyMeasurable_Y (hM : E.Markov) (i j : Fin (s.J+1)) (x : s.LevelSite ref j) :
    StronglyMeasurable (fun V => E.Y i j V x) := by
  have := hM.2.2.2.2.1 i
  exact (stronglyMeasurable_meanX hM i j x).integral_kernel (κ := E.appendReverse i)

theorem norm_Y_le (hM : E.Markov) (i j : Fin (s.J+1)) (x : s.LevelSite ref j)
    (V : Level s ref i) : ‖E.Y i j V x‖ ≤ s.β ^ spinNu s.n 1 := by
  have := hM.2.2.2.2.1 i
  refine (norm_integral_le_of_norm_le_const
    (ae_of_all _ (norm_meanX_le hM i j x))).trans ?_
  simp

/-- The posterior is the mean of the average under the reverse run through the appended
cutoff. -/
theorem Y_eq_integral (hM : E.Markov) (i j : Fin (s.J+1)) (x : s.LevelSite ref j)
    (V : Level s ref i) :
    E.Y i j V x = ∫ z, z.X hs j x ∂(E.givenV i ∘ₘ E.appendReverse i V) := by
  have := hM.2.2.2.2.1 i
  have := hM.2.2.2.2.2.2.1 i
  have h : Integrable (fun z : Run s ref => z.X hs j x)
      ((E.givenV i ∘ₖ E.appendReverse i) V) := integrable_X hs j x _
  rw [← Kernel.comp_apply, Kernel.integral_comp h]
  rfl

end SigmaModel.CalTestsLocal
