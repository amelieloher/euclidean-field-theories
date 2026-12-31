module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.Fluctuation.Consts
import YMFlow.Lib.Misc.Misc21

/-!
# Statement 4.9 (s:fluctuation): the Gaussian step `K ↦ K'`

Proof of `YMFlow.Fluctuation.Stmt`. Combes–Thomas gives the
covariance `Γ` with uniform constants (`Fluctuation/Gamma.lean`), from which a `Setup` is built for every
kernel of the class; the six parts are `Setup.partI` (`PartI.lean`), `Setup.partII` (`Part2d.lean`),
`Setup.partIII` (`Assemble.lean`), `Setup.partIV` (`PartIVb.lean`), `partV_pair` (`PartVb.lean`) and
`Setup.partVI` (`TorL.lean`); `Consts.lean` fixes the constants.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
      _root_.YMFlow.Facts.LaplacianStmt) →
    (_root_.YMFlow.Legendre.Stmt) → (_root_.YMFlow.Symbols.Stmt N ε K) →
    (_root_.YMFlow.CombesThomas.Stmt) → (_root_.YMFlow.Cycles.Stmt N) →
    _root_.YMFlow.Fluctuation.Stmt N ε K := by
  intro N ε K hF hL hS hCT hcyc η ν hη hη1 hν
  have hb : 1 ≤ K.params.b := by have := K.three_le_b; show 1 ≤ K.b; omega
  have hg : TbGrad K.params := tb_grad K
  obtain ⟨cG, CG, hcG, hCG, hSj⟩ := hS
  obtain ⟨hpw, hA, -, hP, hG⟩ := hSj 1
  obtain ⟨c0, a0, hc0, ha0, hΓ⟩ := gamma_ct K.params hg hcyc.1 hb hCT hη hη1 hν
  refine ⟨cSel K.params η ν c0 a0 cG CG, CSel K.params η ν c0 a0 cG CG, ?_, fun Kf hK => ?_⟩
  · exact cSel_pos K.params hη hν hc0 ha0 hcG hCG
  obtain ⟨Γ, hΓK⟩ := hΓ Kf hK
  let D := mkSetup K.params hb hη hν hc0 ha0 Kf hK Γ hΓK
  have H : Setup.SymbHyp K.params Kf := ⟨K.b_odd, hg, hF.2.1, hK.2.1,
    fun q hq hq0 => ((hL η hη Kf (Lib.Misc.legHyp hη hν hK)).1 q hq hq0).2.2.1, hpw, hP⟩
  exact D.body' (Lib.Misc.KData.ofClass hη hν hK) H hA hη hν hK hL hcG hCG hG
    (fun K₂ hK₂ => by
      obtain ⟨Γ₂, h₂⟩ := hΓ K₂ hK₂
      exact ⟨mkSetup K.params hb hη hν hc0 ha0 K₂ hK₂ Γ₂ h₂, rfl, rfl⟩) rfl

end YMFlow.M1.Fluctuation
