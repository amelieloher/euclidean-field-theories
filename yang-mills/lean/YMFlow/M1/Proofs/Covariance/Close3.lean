module

public import YMFlow.M1.Proofs.Covariance.Close2
public import YMFlow.M1.Proofs.Covariance.Poincare
import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: the field minus its limit field is a gradient, almost surely
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Field ℤ (Lie N)} {Y : Kern}

theorem ae_gradient [IsProbabilityMeasure P] (S : Setup P W Y) {L : Link ℤ → LieIdx N → Ω → ℝ}
    (hm : ∀ e a, Measurable (L e a))
    (ht : ∀ e a, Tendsto (fun n => eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ ψ : Pt ℤ → Lie N, W ω = tfield L ω + grad ψ := by
  have h : ∀ᵐ ω ∂P, ∀ (q : Plaq ℤ) (a : LieIdx N),
      gcomb W (cq q) a ω = gcomb (tfield L) (cq q) a ω :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun a => ae_cq S hm ht q a
  filter_upwards [h] with ω hω
  obtain ⟨ψ, hψ⟩ := lie_potential (B := fun e => W ω e - tfield L ω e) (fun q a => by
    have h1 := hω q a
    rw [gcomb_cq, gcomb_cq] at h1
    have : (fun e => inner ℝ (lieBasis N a) (W ω e - tfield L ω e)) =
        fun e => (Lib.Misc.yc W e a ω) - Lib.Misc.yc (tfield L) e a ω := by
      funext e
      simp [Lib.Misc.yc, inner_sub_right]
    rw [this]
    simp only [curl] at h1 ⊢
    linarith)
  refine ⟨ψ, funext fun e => ?_⟩
  have := congrFun hψ e
  simp only [Pi.add_apply]
  rw [← this]
  abel

end YMFlow.M1.Covariance
