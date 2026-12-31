module

public import YMFlow.M3.Proofs.Generator.Wir

/-!
# l.generator, helper: the covariance of `𝒟∘⁺`, `(𝒟∘*𝒟∘)⁻¹`, `𝒢∘`, and the problem on the coarse lattice
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N} {X : Lie N}

theorem inv_jrow {S : Type} {dS : SiteData S} {b : ℕ} {A B : TKer N S (Link ℤ)} (hA : A.CommInversion dS (fineLinkSites b))
    (hB : B.CommInversion dS linkSites) : (TKer.jrow A B).CommInversion dS (jointLinkSites b) := fun n s e => by
  rcases e with e | e
  · exact hA n s e
  · exact hB n s e

theorem inv_jcol {S : Type} {dS : SiteData S} {b : ℕ} {A B : TKer N (Link ℤ) S} (hA : A.CommInversion (fineLinkSites b) dS)
    (hB : B.CommInversion linkSites dS) : (TKer.jcol A B).CommInversion (jointLinkSites b) dS := fun n e s => by
  rcases e with e | e
  · exact hA n e s
  · exact hB n e s

theorem inv_one {S : Type} [DecidableEq S] {dS : SiteData S} (h : IOk dS) : (TKer.one : TKer N S S).CommInversion dS dS :=
  fun n s s' => by
    have h1 : dS.inv s = dS.inv s' ↔ s = s' := ⟨fun e => by rw [← h.inv s, e, h.inv], congrArg _⟩
    unfold TKer.one
    by_cases h2 : n = 0 ∧ s = s'
    · rw [if_pos h2, if_pos ⟨h2.1, congrArg _ h2.2⟩, h2.2, h.sq, one_smul]
    · rw [if_neg h2, if_neg fun h3 => h2 ⟨h3.1, h1.1 h3.2⟩, smul_zero]

theorem inv_restr : (M3.Joint.restrZ K.b : TKer N (Pt ℤ) (Pt ℤ)).CommInversion ptSites (finePtSites K.b) :=
  fun n y x => by
    have h1 : (-x = coarseZ K.b (-y)) ↔ x = coarseZ K.b y := by
      have e : coarseZ K.b (-y) = -coarseZ K.b y := by
        funext i; show (K.b : ℤ) * -(y i) = -(K.b * y i); ring
      rw [e, neg_inj]
    show ((1 : ℝ) * 1) • (if n = 0 ∧ -x = coarseZ K.b (-y) then (1 : LieEnd N) else 0) = _
    rw [mul_one, one_smul]
    simp only [h1]; rfl

theorem inv_Db : (Db K X).CommInversion (jointLinkSites K.b) (finePtSites K.b) := by
  refine inv_jcol ?_ (inv_mul iok_pt (YMFlow.Lib.Resolvent.D_inv X) inv_restr)
  exact YMFlow.Lib.Resolvent.D_inv (fineX K.b X)

section Facts

variable (hJo : Joint.Stmt N ε K) (hS : Scaling.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
include hJo hq hX hV

/-- The symmetries of `𝒟∘⁺`. -/
theorem sym_Dp : (DcircPlus K X J.So).CommMagnetic X (finePtSites K.b) (fineLinkSites K.b) ∧ (DcircPlus K X J.So).CommColourX X ∧
    (DcircPlus K X J.So).CommInversion (finePtSites K.b) (fineLinkSites K.b) := by
  obtain ⟨-, -, h1, h2, h3⟩ := pair_sym hJo hq hX hV (R := 2) le_rfl
  exact ⟨fun u hu n s s' => h1 u hu n s (Sum.inl s'), fun n s s' => h2 n s (Sum.inl s'), fun n s s' => h3 n s (Sum.inl s')⟩

include hS in
theorem jk_So : Jk X K.b .fineP .fineP J.So := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have P := mk_PF hJo hS hq hX hV
  have l := P.lf
  have g := P.grel
  obtain ⟨m, co, -⟩ := sym_Dp hJo hq hX hV
  set S := oL K.b .fineP .fineP J.So with hSo
  set p := oL K.b .fineP .fineP (TKer.one : TKer N (Pt ℤ) (Pt ℤ)) with hp
  set Df := oL K.b .fineL .fineP (Dker0 (fineX K.b X)) with hDf
  have hE : (p - rZ N K.b * (rZ N K.b).st).st = p - rZ N K.b * (rZ N K.b).st := by rw [hp, ← oL_int, st_int]
  have e1 : oL K.b .fineP .fineL (DcircPlus K X J.So) * (oL K.b .fineP .fineL (DcircPlus K X J.So)).st = S.st := by
    rw [oL_Dp l, ← hSo, ← hp, ← hDf]
    simp only [Om.st_mul, hE]
    have e5 : Df.st.st = Df := rfl
    rw [e5]
    calc S * ((p - rZ N K.b * (rZ N K.b).st) * Df.st) * (Df * (p - rZ N K.b * (rZ N K.b).st) * S.st)
        = S * ((p - rZ N K.b * (rZ N K.b).st) * Df.st * (Df * (p - rZ N K.b * (rZ N K.b).st))) * S.st := by noncomm_ring
      _ = (p - rZ N K.b * (rZ N K.b).st) * S.st := by rw [g.SL]
      _ = (S * (p - rZ N K.b * (rZ N K.b).st)).st := by rw [Om.st_mul, hE]
      _ = S.st := by rw [mul_sub, ← mul_assoc, g.SRs, zero_mul, sub_zero, g.Sp]
  have e2 : S = S.st := by
    have := congrArg Om.st e1
    rw [Om.st_mul] at this
    exact this.symm.trans e1
  have e3 : J.So = (DcircPlus K X J.So).mul (DcircPlus K X J.So).adj := by
    refine oL_inj (b := K.b) (κ := .fineP) (κ' := .fineP) l.So (l.Dp.mul l.Dp.adj) ?_
    rw [← oL_mul l.Dp l.Dp.adj, ← st_oL l.Dp, e1]; exact e2
  have hs : (DcircPlus K X J.So).MulSummable (DcircPlus K X J.So).adj :=
    (nn_lg (b := K.b) (κ := .fineP) (κ' := .fineL) (κ'' := .fineP) l.Dp l.Dp.adj.gt).mulSummable
  have h4 := comm_mul hb (κ := .fineP) (κ₀ := .fineL) (κ' := .fineP) m co
    (commMagnetic_adj (shiftPos hb .fineP) (shiftPos hb .fineL) m co) (commColourX_adj co) hs
  rw [← e3] at h4
  exact ⟨hV.2.1.2.1, h4.1, h4.2⟩

include hS in
theorem jk_Ph : Jk X K.b .joint .joint (Ph J) ∧ (Ph J).CommInversion (jointLinkSites K.b) (jointLinkSites K.b) := by
  have hb : 1 ≤ K.b := (fact_b K).1
  obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := pair_sym hJo hq hX hV (R := 2) le_rfl
  obtain ⟨jX, iX⟩ := jk_Xc hJo hq hX hV
  have rG := ((ld_Gc hS (by omega) hX.le hV hb).rep hb (gd_gG hb)).comm 2 le_rfl
  have iG := (hV.1.1 2 le_rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cg, -, h⟩ := hJo q hq Fd
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := h X hX
  obtain ⟨-, -, s1, s2, -⟩ := h8 J hV 2 le_rfl
  have jXs := jX.adj hb
  have c1 := comm_mul hb (κ := .coarseL) (κ₀ := .coarseL) (κ' := .joint) rG.1 rG.2 jXs.mag jXs.col s1
  have c2 := comm_mul hb (κ := .joint) (κ₀ := .coarseL) (κ' := .joint) jX.mag jX.col c1.1 c1.2 s2
  have e : Ph J = (J.pairPlus K X 2).1 - (XiC (J.Itil K X)).mul ((J.Gc 2).mul (XiC (J.Itil K X)).adj) :=
    (add_sub_cancel_right _ _).symm
  obtain ⟨C, c, hc, hG⟩ := hV.2.2.1.2.1
  refine ⟨⟨⟨|C|, c, hc, fun j s s' α β => ?_⟩, ?_, ?_⟩, ?_⟩
  · have h0 : ∀ s s', (∀ n, Ph J n s s' = 0) → |taylorCoeff j (fun t => (Ph J).frame X (JSpace.joint.sites K.b) (JSpace.joint.sites K.b) t s s' α β)| ≤
        |C| * Real.exp (-(c * enorm4 ((JSpace.joint.sites K.b).pos s - (JSpace.joint.sites K.b).pos s'))) := fun s s' h => by
      rw [fc_van h, abs_zero]; positivity
    rcases s with s | s <;> rcases s' with s' | s'
    · exact (hG j s s' α β).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    · exact h0 _ _ fun n => rfl
    · exact h0 _ _ fun n => rfl
    · exact h0 _ _ fun n => rfl
  · rw [e]; exact YMFlow.Lib.Torus.commMagnetic_sub h1 c2.1
  · rw [e]; exact YMFlow.Lib.Misc.commColourX_sub h2 c2.2
  · rw [e]; exact YMFlow.Lib.Resolvent.ci_sub h3 (inv_mul iok_link iX (inv_mul iok_link iG (YMFlow.Lib.Resolvent.ci_adj iX)))

omit hJo hq in
theorem mk_CK : CK X K.b (Kker (Fd.Winf 0).toLocalTerms X) := by
  obtain ⟨kd, ks⟩ := fund_KD hV.1
  exact ⟨⟨YMFlow.Lib.Resolvent.K_exp _ hX.le, YMFlow.Lib.Resolvent.K_mag _ hX.le, K_col _ hX.le⟩, ks, kd, kk_K Fd hX.le ks, K_scalar hV.1, YMFlow.Lib.Resolvent.K_inv _ hX.le, K_aff Fd hX.le K.b⟩

omit hJo in
include hS in
theorem mk_CP : CP X K.b (Kker (Fd.Winf 0).toLocalTerms X) J.Gc fun R => (J.Sc R).mul (Dker0 X).adj := by
  have hb : 1 ≤ K.b := (fact_b K).1
  refine ⟨(ld_Gc hS (by omega) hX.le hV hb).rep hb (gd_gG hb), (ld_Nc hS (by omega) hX.le hV hb).rep hb (gd_gN hb),
    fun R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩
  all_goals obtain ⟨g1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g18, g19, -⟩ := hV.1.1 R hR
  · funext n e e'; exact (g1 n e' e).symm
  · exact g19
  · exact g18

end Facts

end YMFlow.M3.Proofs.Generator
