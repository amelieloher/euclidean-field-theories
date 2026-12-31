module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.Kernels.NFin
public import YMFlow.Lib.Resolvent.RJ1

/-!
# l.kernels (Lemma B.2): the fundamental solutions

`𝒢_R ⊕ 𝒮_R` has the coefficients in transport frames `Re Gs_R(m_s - m_{s'})`: the Fourier transform of the inverse symbols
of `𝒫 ⊕ 𝒟*𝒟` for the star product, with its polynomial part fixed by the decay of the difference from the kernel of the
continuum.
-/

public section

namespace YMFlow.M3.Proofs.Kernels

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Extension.Stmt) →
    (_root_.YMFlow.M3.Spin.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.M2.Image.Stmt N ε K) →
    (_root_.YMFlow.M2.Covariant.Stmt) → _root_.YMFlow.M3.Kernels.Stmt N ε K := by
  intro N ε K hE _ hK _ hI _ q _ Fd X hX
  obtain ⟨χ, hχ⟩ := Lib.Resolvent.exists_isCutoff
  obtain ⟨F, h, C⟩ := exists_corr hE hχ (nearP_pU hK hI Fd hX)
  have H := fun R => gData_gU hK hI Fd hX hχ C R
  refine ⟨fun R => GK X (gU χ X (pU (Fd.Winf 0).toLocalTerms X) h R),
    fun R => SK X (gU χ X (pU (Fd.Winf 0).toLocalTerms X) h R), fun R _ => (H R).part1 hX, fun j => ?_,
    fun R _ j => partII R j⟩
  obtain ⟨FG, hG, eG⟩ := partI_G C j
  obtain ⟨FS, hS, eS⟩ := partI_S C j
  obtain ⟨FN, hN, eN⟩ := partI_N C H j
  exact ⟨FG, FS, FN, hG, hS, hN, fun R hR => ⟨eG R hR, eS R hR, eN R hR⟩⟩

end YMFlow.M3.Proofs.Kernels
