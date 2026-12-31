module

public import YMFlow.M1.Proofs.Fluctuation.TorL
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.SUChart.SUChart03

/-!
# Part (iii) and the six parts together for one kernel (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K) (G : Lib.Misc.KData K)

include D G in
/-- **Part (iii)**. -/
theorem partIII (H : SymbHyp p K) : Fluctuation.PartIII p K := by
  refine ⟨fun ψ' hψ => (YMFlow.M1.Fluctuation.KData.prime_psi G) p D.hb H.grad ψ' hψ,
    fun τ hτ B hB => (YMFlow.M1.Fluctuation.KData.tree_indep G) p D.hb H.grad hτ B hB,
    fun hK σ => prime_pull D G hK H.grad σ, fun B k hk hk0 => ?_⟩
  rw [D.act_J _ (Lib.Poly.memℓ2_finsupp B), D.act_prime _ (Lib.Poly.memℓ2_finsupp B)]
  exact D.pij G H.grad H.L1 H.TI H.leg _ (Lib.Poly.memℓ2_finsupp B) (L1.finsupp B) k hk hk0

include D G in
/-- The six parts for one kernel, under explicit conditions on `c` and `C`. -/
theorem body (H : SymbHyp p K) (hA : Symbols.Alias p.b p.r 1) {η ν : ℝ} (hη : 0 < η)
    (hν : 0 < ν) (hK : InClass η ν K) (hL : _root_.YMFlow.Legendre.Stmt) {cG CG : ℝ}
    (hcG : 0 < cG) (hCG : 0 < CG) (hG : Symbols.Green p.b p.r 1 cG CG)
    (hD2 : ∀ K₂ : Kern, InClass η ν K₂ → ∃ D₂ : Setup p K₂, D₂.c = D.c ∧ D₂.a = D.a)
    {c C : ℝ} (hc : 0 < c) (c1 : c ≤ D.c / D.SM ^ 2) (c2 : c ≤ D.a / 2) (c3 : c * D.CK' ≤ 1)
    (c4 : c * (16 + η⁻¹ * CG) ≤ 1) (c5 : c * (η⁻¹ + 1) ≤ cG) (c6 : c ≤ min D.a ν / 4)
    (C1 : D.c⁻¹ ≤ C) (C2 : 2 * D.c⁻¹ ≤ C) (C3 : D.CJ ≤ C) (C4 : D.CK' ≤ C)
    (C5 : Ccub η cG CG p.b p.r ≤ C) (C6 : (D.CK' + 20) / Real.pi ^ 3 ≤ C)
    (C7 : CΓd D.c (min D.a ν) ≤ C) (C8 : CJd p D.c (min D.a ν) ≤ C)
    (C9 : CPd p D.c (min D.a ν) * (4 * Lib.SUChart.expSum (min D.a ν / 2 / 2)) ≤ C)
    (C10 : 2 * D.c⁻¹ * Lib.SUChart.expSum (D.a / 2) ≤ C) (C11 : D.CJ * Lib.SUChart.expSum (D.a / 2) ≤ C) :
    Fluctuation.Body p η ν c C K := by
  have hI := D.partI hc c1 c2 C1 C2 C3 C4
  have hII := D.partII G H hA hη hν hK hL hcG hCG hG hc c2 c3 c4 c5 C5 C6
  refine ⟨hI, hII, D.partIII G H, D.partIV hη hν hK H.grad, fun K₂ hK₂ => ?_,
    D.partVI hK.2.1 hII.2.1.2.1 hc hI c2 C10 C11⟩
  obtain ⟨D₂, hcc, haa⟩ := hD2 K₂ hK₂
  have hW : (K - K₂).wnorm ν ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK.2.2.1,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK₂.2.2.1⟩) (wnorm_sub_le K K₂ ν)
  exact partV_pair D D₂ hcc haa hν hW c6 C7 C8 C9

end Setup

end YMFlow.M1.Fluctuation
