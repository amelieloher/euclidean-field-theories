module

public import YMFlow.M2.Proofs.Polynomials.One
public import Mathlib.Topology.Algebra.MvPolynomial
public import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.OneStep.PJ2

/-!
# Polynomials, helper: the conditional average of a local polynomial

`|A_e| ≤ 2 s⁻¹` for the field `A(U,V)` of Definition 6.6 (`|log V| ≤ π|V|/2 < 2` for `|V| < c₁ ≤ 1`, and
`|X_*| = 1`), so `χ f(A, B)` is bounded for a fixed coarse field `B` and the average is a genuine conditional
expectation (`AvgIntegrable`); the integrand is jointly Borel in `(U, V)` (the fields of Definition 6.6 are
Borel), so `V ↦ ⟨f⟩(V)` is Borel.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ}

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- **The average of a local polynomial is a genuine conditional expectation.** -/
theorem avgIntegrable_localEval (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : M2.AvgIntegrable S (localEval f) V := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  set r : ℝ := 2 * |S.s⁻¹|
  have hcont : Continuous fun A : Field (Torus (F.side m)) (Lie N) => localEval f A (S.Bfld V) :=
    (YMFlow.Lib.SUChart.continuous_localEval f).comp (f := fun A : Field (Torus (F.side m)) (Lie N) => (A, S.Bfld V))
      (continuous_id.prodMk continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Field (Torus (F.side m)) (Lie N)) r).exists_bound_of_continuousOn
    hcont.continuousOn
  have hmeas : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      S.chi p.1 V • localEval f (S.Afld p.1 V) (S.Bfld V)) := by
    have hA : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.Afld p.1 V) :=
      (YMFlow.Lib.Misc.measurable_Afld_joint hL S).comp
        (f := fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => (p.1, V))
        (measurable_fst.prodMk measurable_const)
    have hc : Measurable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi p.1 V) :=
      (YMFlow.Lib.Misc.measurable_chi_joint hL hχ.1.continuous S).comp
        (f := fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => (p.1, V))
        (measurable_fst.prodMk measurable_const)
    exact hc.smul (hcont.measurable.comp hA)
  unfold M2.AvgIntegrable
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => ?_)
  have hball : S.Afld p.1 V ∈ Metric.closedBall (0 : Field (Torus (F.side m)) (Lie N)) r := by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => Lib.OneStep.norm_Afld_le hL S p.1 V e
  have h1 := hM _ hball
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (YMFlow.Lib.OneStep.chi_nonneg S hχ _ _)]
  calc S.chi p.1 V * ‖localEval f (S.Afld p.1 V) (S.Bfld V)‖ ≤ 1 * M :=
        mul_le_mul (YMFlow.Lib.OneStep.chi_le_one S hχ _ _) h1 (norm_nonneg _) zero_le_one
    _ = M := one_mul M

/-- **`V ↦ ⟨f⟩(V)` is Borel** for a local polynomial `f`. -/
theorem measurable_avg_localEval (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) :
    Measurable (fun V => S.avg (localEval f) V) := by
  have hA : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => S.Afld q.1.1 q.2) :=
    (YMFlow.Lib.Misc.measurable_Afld_joint hL S).comp (f := fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (q.1.1, q.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hc : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => S.chi q.1.1 q.2) :=
    (YMFlow.Lib.Misc.measurable_chi_joint hL hχ.1.continuous S).comp
      (f := fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (q.1.1, q.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hB : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => S.Bfld q.2) :=
    (YMFlow.Lib.Misc.measurable_Bfld hL S).comp measurable_snd
  have hj : Measurable (fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      S.chi q.1.1 q.2 • localEval f (S.Afld q.1.1 q.2) (S.Bfld q.2)) :=
    hc.smul ((YMFlow.Lib.SUChart.continuous_localEval f).measurable.comp
      (f := fun q : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m => (S.Afld q.1.1 q.2, S.Bfld q.2))
      (hA.prodMk hB))
  exact YMFlow.Lib.Misc.measurable_integral_condLaw F m hm1 _ hj

end YMFlow.M2.Proofs.Polynomials
