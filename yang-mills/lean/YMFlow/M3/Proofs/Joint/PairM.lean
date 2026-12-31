module

public import YMFlow.M3.Proofs.Joint.Gp

/-!
# x.joint, helper: the pair (e.minus)

`(𝒢₋, 𝒩₋)` is a pair on the joint space: the algebra is `minus_alg`, the symmetries and the growth come from the fine
families, which are the coarse families at the flux `b⁻²t` (x.scaling (i)).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N} {J : JointData N}

theorem two_le_bR {R : ℝ} (hR : 2 ≤ R) : 2 ≤ (K.b : ℝ) * R := by
  have h := YMFlow.Lib.Resolvent.one_le_cast (YMFlow.Lib.Resolvent.hb0 K)
  nlinarith

/-- The fine families are in the class. -/
theorem gp_fine (hF : IsFundSol W0.toLocalTerms X J.Gc J.Sc)
    (hf : IsFundSol W0.toLocalTerms (fineX K.b X) (J.Gf K.b) (J.Sf K.b)) {R : ℝ} (hR : 2 ≤ R) :
    Gp X K.b .fineL .fineL (J.Gf K.b R) ∧ Gp X K.b .fineP .fineP (J.Sf K.b R) := by
  obtain ⟨-, -, m1, m2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c1, c2, -, -⟩ := hF.1 R hR
  obtain ⟨-, -, -, -, p1, p2, -, -, -, -, -, -, -, -, -, -, -, -, -, i1, i2, -, -, -, -⟩ := hf.1 R hR
  have hb := oneLeb K
  have hl := YMFlow.Lib.Resolvent.isFine_link K.b
  have hp := YMFlow.Lib.Resolvent.isFine_pt K.b
  exact ⟨⟨YMFlow.Lib.Resolvent.commMagnetic_fine hb hl hl m1, YMFlow.Lib.Resolvent.commColourX_fluxScale
      (YMFlow.Lib.SUChart.commColourX_of_commCentraliser c1) K.b, i1, gg_fine hb hl.pos hl.pos (gg_of_poly p1)⟩,
    ⟨YMFlow.Lib.Resolvent.commMagnetic_fine hb hp hp m2, YMFlow.Lib.Resolvent.commColourX_fluxScale
      (YMFlow.Lib.SUChart.commColourX_of_commCentraliser c2) K.b, i2, gg_fine hb hp.pos hp.pos (gg_of_poly p2)⟩⟩

theorem gs_XiF (hX : ‖X‖ = 1) : Gs X K.b .joint .fineL (XiF K X) :=
  (Gs.one (oneLeb K) .fineL).jcol ⟨gd_Q K hX, Q_inv K hX⟩

theorem gs_Df : Gs X K.b .fineL .fineP (Dker0 (fineX K.b X)) := ⟨gd_Df (oneLeb K), Df_inv K.b X⟩

/-- **(e.minus) is a pair on the joint space.** -/
theorem pair_minus (hX : ‖X‖ = 1) (hF : IsFundSol W0.toLocalTerms X J.Gc J.Sc)
    (hf : IsFundSol W0.toLocalTerms (fineX K.b X) (J.Gf K.b) (J.Sf K.b)) {R : ℝ} (hR : 2 ≤ R) :
    IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) (jointKker K W0 X)
      (jointDker K.b X (l := 0) ![]) TKer.one (J.pairMinus K X R).1 (J.pairMinus K X R).2 := by
  have hb := oneLeb K
  have hR' := two_le_bR K hR
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := minus_alg K W0 X hX hf hR'
  obtain ⟨hG, hS⟩ := gp_fine K W0 hF hf hR'
  have hXi := gs_XiF K hX
  have g : Gp X K.b .joint .joint (Gminus K X (J.Gf K.b (K.b * R))) :=
    (hXi.mul_gp hb (hG.mul_gs hb (hXi.adj hb))).add hb ((gs_blockC hb).gp hb)
  have n : Gp X K.b .fineP .joint (Nminus ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj)) :=
    (hS.mul_gs hb ((gs_Df K).adj hb)).jrow hb (Gs.zero.gp hb)
  exact ⟨a1, g.mag, g.col, g.inv, poly_of_gg g.gr, n.mag, n.col, n.inv, poly_of_gg n.gr, a2, a3, a4, a5, a6, a7, a8⟩

end YMFlow.M3.Proofs.Joint
