module

public import SigmaModel.Statements.Bg.Gauss2.Basic

/-! # Compact smooth functions have polynomial jets, for P2:L2493. -/

public section

namespace SigmaModel.EuclidInverse

theorem compact_polynomial {I : Type*} [Fintype I] {f : (I → ℝ) → ℝ}
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) (hc : HasCompactSupport f) :
    Bg.HasPolynomialJets f := by
  refine ⟨hf, fun n => ?_⟩
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by simp))
  exact ⟨max C 0, 0, le_max_right _ _, fun z => by simpa using (hC z).trans (le_max_left C 0)⟩

end SigmaModel.EuclidInverse
