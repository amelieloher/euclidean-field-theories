module

public import YMFlow.M2.Proofs.TorusMoment.Powers
public import YMFlow.M2.Proofs.TorusMoment.TorusBound
public import YMFlow.M2.Proofs.TorusMoment.SbarM
import YMFlow.Lib.Taylor.Taylor26
import YMFlow.Lib.Taylor.Taylor27
import YMFlow.Lib.Taylor.Taylor35

/-!
# Lemma l.torusmoment (05:38-46)

`ā_0 = β` (`abar_zero`), the bound (e.pererror) with `c = K.c/40` (`pererror`), the powers of `β_m`
(`powers`), and on each level the objects of the moment: transition regularity (p.composed), scalar
blocks of `cgm_m(1)` (Schur), and `S̄_m` on `ℤ⁴` with Maxwell coefficient `β_m` (`sbar_clause`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

/-- The blocks of `cgm_m(1)` are scalar. -/
theorem cgm_blocks {N : ℕ} {ε : ℝ} {K : _root_.YMFlow.Construction N ε}
    (hComp : _root_.YMFlow.M2.Composed.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    (e e' : Link (Torus (F.side m))) (X Y : Lie N) :
    bilinOf (F.cgm m hm 1) (atLink e X) (atLink e' Y) =
      blockScalar (F.cgm m hm 1) e e' * inner ℝ X Y := by
  have hcgm : F.cgm m hm 1 = fun B => iteratedFDeriv ℝ 2 (Lib.Taylor.psiS (F.adm m hm)) 0 ![B, B] := by
    funext B
    rw [hComp.2.1 F m hm 1 B]
    exact Lib.Taylor.vHess_eq_psiS K.two_le_N K.c_pos (F.adm m hm) B
  rw [hcgm]
  exact Lib.Taylor.block_scalar (Lib.Taylor.contDiffAt_psiS (F.adm m hm)) (Lib.Taylor.psiS_adF (F.adm m hm)) e e' X Y

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Composed.Stmt N ε K) → (_root_.YMFlow.M2.Omission.Stmt N ε K) →
    (_root_.YMFlow.M2.QuadForm.Stmt N) → (_root_.YMFlow.Side.Stmt N ε K) →
    _root_.YMFlow.M2.TorusMoment.Stmt N ε K := by
  intro N ε K hComp hOm _ hSide
  obtain ⟨Cp, hCp, hOrd⟩ := hOrd_of hOm
  have hc : 0 < K.c / 40 := by linarith [K.c_pos]
  have hPer := pererror hComp hCp hOrd
  refine ⟨K.c / 40, cPer K Cp, hc, cPer_pos K hCp, abar_zero hComp, hPer,
    powers hSide hc (cPer_pos K hCp) hPer, fun F m hm => ?_⟩
  exact ⟨fun h => (hComp.1 F 0 m hm h).1, cgm_blocks hComp F m hm, sbar_clause K.two_le_N F m hm⟩

end YMFlow.M2.Proofs.TorusMoment
