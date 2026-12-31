module

public import YMFlow.M1.Proofs.Covariance.Span3
public import YMFlow.M1.Proofs.Covariance.Tilde3
public import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: the limit field is in the span
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {j : ℕ}
  {Z : Fin j → Ω → Field ℤ (Lie N)} {W : Ω → Field ℤ (Lie N)}

theorem inSpan_gcomb (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ e a, InSpan P Z (fun ω => Lib.Misc.yc W e a ω)) (f : Link ℤ →₀ ℝ) (a : LieIdx N) :
    InSpan P Z (gcomb W f a) :=
  InSpan.sum hZ f.support fun e _ => (hW e a).smul (f e)

theorem isMeanSquareSpan_tfield
    {L : Link ℤ → LieIdx N → Ω → ℝ} (hm : ∀ e a, Measurable (L e a))
    (ht : ∀ e a, Tendsto (fun n => eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P)
      atTop (𝓝 0))
    (hZ : ∀ i, Measurable (Z i)) (hW : ∀ e a, InSpan P Z (fun ω => Lib.Misc.yc W e a ω)) :
    IsMeanSquareSpan P Z (tfield L) := by
  intro e a
  have h : InSpan P Z (L e a) :=
    InSpan.of_tendsto hZ (hm e a) (fun n => inSpan_gcomb hZ hW _ a) (ht e a)
  obtain ⟨-, c, hc⟩ := h
  refine ⟨c, hc.congr fun n => ?_⟩
  congr 1
  funext ω
  have := yc_tfield L e a ω
  simp only [Lib.Misc.yc] at this
  simp only [combZ, this]

end YMFlow.M1.Covariance
