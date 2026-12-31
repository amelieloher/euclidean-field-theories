module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Proofs.Reduction.Fix

/-!
# l.reduction (Lemma B.12)

The families `𝒢`, `𝒮` determine `ad_X` (`[t¹]𝒢̇`), hence `X` (`adMat_eq_of_fund`); the constants are those of
`fixedX` for the one unit vector for which the families are fundamental solutions, if there is one.
-/

public section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

/-- **l.reduction.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Ward.Stmt N ε K) →
    (_root_.YMFlow.M3.PolyGen.Stmt N ε K) → (_root_.YMFlow.M3.Planes.Stmt N ε K) →
    _root_.YMFlow.M3.Reduction.Stmt N ε K := by
  intro N ε K hW hP hPl q hq Fd χ hχ G S
  by_cases hex : ∃ X : Lie N, ‖X‖ = 1 ∧ IsFundSol (Fd.Winf 0).toLocalTerms X G S
  · obtain ⟨X0, h0, h1⟩ := hex
    have hfix := fixedX hW hP hPl hq Fd hχ G S X0 h0 h1
    refine ⟨fun k => Classical.choose (hfix.2 k), fun X _ hF => ?_⟩
    obtain rfl := Lib.Ward.adMat_eq_of_fund h1 hF
    exact ⟨hfix.1, fun k H => Classical.choose_spec (hfix.2 k) H⟩
  · exact ⟨fun _ => 0, fun X hX hF => absurd ⟨X, hX, hF⟩ hex⟩

end YMFlow.M3.Proofs.Reduction
