module

public import YMFlow.M1.Proofs.PolyZero.Norm
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Defs.Event
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.OneStep.OneStep04

/-!
# PolyZero, the second claim

`1 - ⟨1⟩ = 𝓔_V[1 - χ] ≥ 0` and `1 - χ ≤ 1_bad` on `𝒰`, so `‖⟨1⟩ - 1‖_{1,𝒰} ≤ ‖𝓔[1_bad]‖_{1,𝒰}`
(Statement 6.9(a)).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open MeasureTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem integrable_chi (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (V : Field (Torus (F.side (m + 1))) (SU N))
    (μ : Measure (Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)))) [IsFiniteMeasure μ] :
    Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) => S.chi p.1 V) μ := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
  · exact ((Lib.Misc.measurable_chi hL hχ.1.continuous S V).comp measurable_fst).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Lib.OneStep.chi_nonneg S hχ _ _)]
    exact Lib.OneStep.chi_le_one S hχ _ _

theorem enorm_avg_one_sub (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hlog : 0 < Real.log (F.βs m))
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hV : V ∈ S.𝒰)
    (hP : IsProbabilityMeasure (F.condLaw m hm1 V)) :
    ‖S.avg (fun _ _ => (1 : ℝ)) V - 1‖ₑ ≤
      F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V := by
  have hint := integrable_chi S hL hχ V (F.condLaw m hm1 V)
  have h1 : S.avg (fun _ _ => (1 : ℝ)) V = ∫ p, S.chi p.1 V ∂(F.condLaw m hm1 V) := by
    simp [EventSetting.avg]
  have h2 : 1 - S.avg (fun _ _ => (1 : ℝ)) V = ∫ p, (1 - S.chi p.1 V) ∂(F.condLaw m hm1 V) := by
    rw [h1, integral_sub (integrable_const _) hint]
    simp
  have h3 : 0 ≤ ∫ p, (1 - S.chi p.1 V) ∂(F.condLaw m hm1 V) :=
    integral_nonneg fun p => sub_nonneg.2 (Lib.OneStep.chi_le_one S hχ _ _)
  have h4 : ‖S.avg (fun _ _ => (1 : ℝ)) V - 1‖ₑ =
      ENNReal.ofReal (∫ p, (1 - S.chi p.1 V) ∂(F.condLaw m hm1 V)) := by
    rw [← h2, ← ofReal_norm, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [h2, h3])]
  have hi : Integrable (fun p : Field (Torus (F.side m)) (SU N) × Ω (F.side (m + 1)) =>
      1 - S.chi p.1 V) (F.condLaw m hm1 V) := (integrable_const (1 : ℝ)).sub hint
  rw [h4, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun p => sub_nonneg.2 (Lib.OneStep.chi_le_one S hχ _ _))]
  exact lintegral_mono fun p => Lib.OneStep.one_sub_chi_le_bad S hχ hlog p.1 V hV

theorem norm1U_avg_one_le (hL : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hlog : 0 < Real.log (F.βs m))
    (hC : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V)) :
    S.norm1U (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ≤
      S.mean1U (fun V => F.condAvgNN m hm1
          (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) := by
  unfold EventSetting.norm1U EventSetting.mean1U
  refine ENNReal.div_le_div_right ?_ _
  exact setLIntegral_mono' S.𝒰_meas fun V hV =>
    enorm_avg_one_sub S hL hχ hlog V hV (hC V)

/-- **Statement 6.14, the second claim.** -/
theorem partOne (hC : CondLaw.Stmt N ε K) (hJ : Jensen.Stmt N ε K) : PolyZero.PartOne N ε K := by
  intro c₁ hL χ₀ hχ D hD
  obtain ⟨A₀, hA₀, hJA⟩ := hJ.2.1 c₁ hL χ₀ D hD
  refine ⟨A₀, hA₀, fun F m hm1 S hα => ?_⟩
  have hlog : 0 < Real.log (F.βs m) := Real.log_pos (by linarith)
  exact (norm1U_avg_one_le S hL hχ hlog fun V => ((hC.1 F m hm1).2.1 V).1).trans (hJA F m hm1 S hα)

end YMFlow.M1.PolyZero
