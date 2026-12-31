module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Heat
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M2.Proofs.TreePolyN.GradB
public import YMFlow.M2.Proofs.TreePolyN.RemC
import YMFlow.Lib.Taylor.Taylor03

/-!
# l.treepoly (Lemma 12.1)

The coordinates of `𝒲^s(A)` are power series in `s` with coefficients given by word polynomials
(`Theta`, `Prod`), so `s ↦ P(𝒲^s(A))` is analytic with Taylor coefficients `a_K` (`Series`); the
Taylor kernels of `A ↦ a_K(A)` are symmetrised word coefficients (`Taylor`, `Kernel`), which gives the
degree, symmetry, parity and the norm bound (`Norm`). `(P∘𝒲)_0 = P∘𝒲_0` vanishes on gradients and
equals `P` if `P` does (`GradA`, `GradB`, with M1 `GradInv`). (ii) is `LogBox`, (iii) is `RemA`-`RemC`.
-/

public section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M2.NormEquiv.Stmt N) → (_root_.YMFlow.TreePoly.Stmt N) →
    (_root_.YMFlow.GradInv.Stmt N) → _root_.YMFlow.M2.TreePolyN.Stmt N := by
  intro N hNE _ hGI hN
  have hPS := hNE.2.1
  refine ⟨fun ν hν d k => ?_, cst N, cst_pos hN,
    fun R r₀ hR hr A _ hA s hs hsc e he => clause_ii hN R r₀ hR hr A hA s hs hsc e he,
    fun ν hν d n => clause_iii hPS hN hν d n⟩
  obtain ⟨C, hC0, hC⟩ := compWPoly_norm hPS hν d k
  refine ⟨C, hC0, fun P hd hS hP => ?_⟩
  have hG := growth_of_wnorm hPS hν hP
  obtain ⟨h1, h2, h3, h4⟩ := compWPoly_props hd hG k
  refine ⟨fun A hA => ⟨?_, h1 A hA⟩, h2, h3, hC P hd hP, h4, compWPoly_zero_vanish hd hG,
    compWPoly_zero_self hGI hν hd hS hP hG, fun hd0 hk => compWPoly_const hd0 hk⟩
  obtain ⟨t, ht, hσ⟩ := fin_weight A hA
  exact (analytic_compW hd hG.summable A (φ := fun x => |Lib.Taylor.coord A x|) (fun _ => abs_nonneg _)
    (fun _ => le_rfl) ht (fun _ _ _ _ => hσ _ _)).1

end YMFlow.M2.Proofs.TreePolyN
