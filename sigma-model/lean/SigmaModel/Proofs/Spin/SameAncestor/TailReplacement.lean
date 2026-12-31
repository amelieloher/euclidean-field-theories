module

public import SigmaModel.Proofs.Spin.SameAncestor.GaussianTail

/-! L3683–L3687: moment comparison of polynomial tests with their
bounded representatives, using the exceptional-event tail. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory
open scoped ENNReal

/-- A pair agreeing on the good set inherits the common moment bound
and a small difference bound. The measure may be changed by any
uniform comparison of its Lp norms. -/
theorem pair_tail_norm {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ ν : Measure Ω) (p : ℝ≥0∞) (s : Set Ω) (B : Ω → ℝ)
    (C ε D L : ℝ) (hD : 0 ≤ D) (hCL : D*C ≤ L)
    (H : ∀ f : Ω → E, AEStronglyMeasurable f μ → (∀ z, ‖f z‖ ≤ 2*B z) →
      eLpNorm f p μ ≤ ENNReal.ofReal C ∧
        ((∀ z ∈ s, f z = 0) → eLpNorm f p μ ≤ ENNReal.ofReal ε))
    (hν : ∀ f : Ω → E, eLpNorm f p ν ≤ ENNReal.ofReal D*eLpNorm f p μ)
    (f f₀ : Ω → E) (hf : StronglyMeasurable f) (hf₀ : StronglyMeasurable f₀)
    (hF : ∀ z, ‖f z‖ ≤ B z) (hF₀ : ∀ z, ‖f₀ z‖ ≤ B z)
    (he : ∀ z ∈ s, f z = f₀ z) :
    MemLp f p ν ∧ MemLp f₀ p ν ∧
      eLpNorm f p ν ≤ ENNReal.ofReal L ∧ eLpNorm f₀ p ν ≤ ENNReal.ofReal L ∧
      eLpNorm (f-f₀) p ν ≤ ENNReal.ofReal (D*ε) := by
  have hB (z) : B z ≤ 2*B z := by linarith [(norm_nonneg (f z)).trans (hF z)]
  have h₁ := (hν f).trans (mul_le_mul_right (H f hf.aestronglyMeasurable
    (fun z => (hF z).trans (hB z))).1 _)
  have h₂ := (hν f₀).trans (mul_le_mul_right (H f₀ hf₀.aestronglyMeasurable
    (fun z => (hF₀ z).trans (hB z))).1 _)
  have h₃ := H (f-f₀) (hf.sub hf₀).aestronglyMeasurable (fun z =>
    (norm_sub_le _ _).trans (by linarith [hF z,hF₀ z]))
  have h₄ := (hν (f-f₀)).trans (mul_le_mul_right (h₃.2 (fun z hz => by
    change f z-f₀ z = 0
    rw [he z hz,sub_self])) _)
  rw [← ENNReal.ofReal_mul hD] at h₁ h₂ h₄
  have h₁' := h₁.trans (ENNReal.ofReal_le_ofReal hCL)
  have h₂' := h₂.trans (ENNReal.ofReal_le_ofReal hCL)
  refine ⟨?_,?_,h₁',h₂',h₄⟩
  · rw [memLp_iff]
    exact h₁'.trans_lt ENNReal.ofReal_lt_top
  · rw [memLp_iff]
    exact h₂'.trans_lt ENNReal.ofReal_lt_top

end SigmaModel.SpinSameAncestor
