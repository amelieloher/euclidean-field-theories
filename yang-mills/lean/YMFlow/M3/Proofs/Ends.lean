module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.Ends.EndZero
public import YMFlow.M3.Proofs.Ends.Chart

/-!
# l.ends (B:559-649): the two ends of the interpolation

`𝒱_R(0)` and `𝒱_R(1)` converge absolutely (`calVAbsConv_ends`), `2[t²]𝒱_R(0) = 𝔈(bR) + O(R⁻¹(1 + log R)^C)` (`end_zero`) and
`2[t²]𝒱_R(1) = a_{∞,2} + 𝔈(R) + O(R⁻¹(1 + log R)^C)` (`end_one`). The constant comes before `X` (valid joint data determine `X`, `const_before_X`) and before the
Haar chart (neither side depends on it).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3

/-- **l.ends.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.TwoVertices.Stmt N) → (_root_.YMFlow.M3.Kernels.Stmt N ε K) →
    (_root_.YMFlow.M3.Slow.Stmt N ε K) → (_root_.YMFlow.M3.Ward.Stmt N ε K) → (_root_.YMFlow.M3.FieldEnergyS.Stmt N ε K) →
    (_root_.YMFlow.M3.Graphs.Stmt N ε K) → (_root_.YMFlow.M3.Joint.Stmt N ε K) → (_root_.YMFlow.M3.Retained.Stmt N ε K) →
    (_root_.YMFlow.M3.Scaling.Stmt N ε K) → (_root_.YMFlow.M3.Extension.Stmt) → (_root_.YMFlow.M3.Reproduction.Stmt N ε K) →
    (_root_.YMFlow.M2.FieldMaxwell.Stmt N) → (_root_.YMFlow.M2.FieldDensity.Stmt N) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) →
    _root_.YMFlow.M3.Ends.Stmt N ε K := by
  intro N ε K hTV _ hSl hW hFE hGr hJ hRe hSc _ _ hFM hFD hFS q hq Fd χ hχ J
  by_cases hH : Nonempty (HaarChart N)
  · obtain ⟨H₀⟩ := hH
    obtain ⟨C, hC⟩ := const_before_X (K := K) (W0 := Fd.Winf 0) (J := J)
      (P := fun X C => ∀ R, 2 ≤ R →
        |2 * J.calV K (Fd.Winf 0) X (Fd.Winf 1) H₀ χ R 0 2 - energyFn (Fd.Winf 0) (Fd.Winf 1) H₀ X χ J.Gc J.Sc (K.b * R)| ≤ errR C R ∧
        |2 * J.calV K (Fd.Winf 0) X (Fd.Winf 1) H₀ χ R 1 2 - (Fd.ainf 2 + energyFn (Fd.Winf 0) (Fd.Winf 1) H₀ X χ J.Gc J.Sc R)| ≤ errR C R)
      fun X hX hV => by
        obtain ⟨A, hA⟩ := end_zero hTV hSl hW hJ hSc hq Fd hχ J hX hV H₀
        obtain ⟨B, hB⟩ := end_one hTV hSl hW hFE hGr hJ hRe hSc hFM hFD hFS hq Fd hχ J hX hV H₀
        have h0 : 0 ≤ max 0 (max A B) := le_max_left _ _
        exact ⟨max 0 (max A B), fun R hR => ⟨(hA R hR).trans (errR_mono hR h0 ((le_max_left A B).trans (le_max_right _ _))),
          (hB R hR).trans (errR_mono hR h0 ((le_max_right A B).trans (le_max_right _ _)))⟩⟩
    refine ⟨C, fun X hX hV H R hR => ?_⟩
    obtain ⟨c0, c1⟩ := calVAbsConv_ends hW hJ hq Fd hχ J hX hV H hR
    have h := hC X hX hV R hR
    rw [YMFlow.Lib.Haar.calV_chart K (Fd.Winf 0) X (Fd.Winf 1) J H₀ H χ R 0 2, YMFlow.Lib.Haar.calV_chart K (Fd.Winf 0) X (Fd.Winf 1) J H₀ H χ R 1 2,
      energy_chart (Fd.Winf 0) (Fd.Winf 1) H₀ H, energy_chart (Fd.Winf 0) (Fd.Winf 1) H₀ H] at h
    exact ⟨c0, c1, h⟩
  · exact ⟨0, fun X _ _ H => (hH ⟨H⟩).elim⟩

end YMFlow.M3.Proofs.Ends
