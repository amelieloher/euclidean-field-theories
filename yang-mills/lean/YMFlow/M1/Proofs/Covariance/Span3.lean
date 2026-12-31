module

public import YMFlow.M1.Proofs.Covariance.Span2
public import YMFlow.M1.Proofs.Covariance.Law
import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the values of `Z_{m,j}` lie in the span
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {j : ℕ}
  {Z : Fin j → Ω → Field ℤ (Lie N)}

theorem inSpan_zfield [IsProbabilityMeasure P] {A Γ : Fin j → Kern} {R : ℝ}
    (hZ : IsIndepGaussianFamily P Z Γ) (hAr : ∀ i, Lib.Torus.RowB (A i) R) (hD : ∀ i e, Γ i e e ≤ R)
    (hae : ∀ᵐ ω ∂P, ∀ (i : Fin j) (e : Link ℤ), Summable fun f => |A i e f| * ‖Z i ω f‖)
    (e : Link ℤ) (a : LieIdx N) :
    InSpan P Z (fun ω => inner ℝ (lieBasis N a) (zfield A Z ω e)) := by
  have hZm : ∀ i, Measurable (Z i) := fun i => (hZ.2 i).1
  have hmeas : Measurable fun ω => inner ℝ (lieBasis N a) (zfield A Z ω e) :=
    (continuous_const.inner continuous_id).measurable.comp
      ((measurable_pi_apply e).comp (measurable_zfield hZm))
  have hS : InSpan P Z (fun ω => ∑ i ∈ Finset.univ, ∑' f, A i e f * Lib.Misc.yc (Z i) f a ω) :=
    InSpan.sum hZm Finset.univ fun i _ => inSpan_series hZ.2 i (D := R)
      (fun e' a' => by
        simp only [scalarCov, if_true]
        exact hD i e') a (hAr i e).1
  refine hS.congr_ae hmeas ?_
  filter_upwards [hae] with ω hω
  simp only [zfield, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Summable fun f => A i e f • Z i ω f := by
    refine Summable.of_norm ?_
    simpa [norm_smul] using hω i e
  have h1 := hs.hasSum.mapL (innerSL ℝ (lieBasis N a))
  simp only [innerSL_apply_apply, inner_smul_right] at h1
  rw [Kern.act]
  exact h1.tsum_eq

end YMFlow.M1.Covariance
