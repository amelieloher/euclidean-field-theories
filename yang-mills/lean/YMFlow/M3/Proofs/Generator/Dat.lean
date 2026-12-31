module

public import YMFlow.M3.Proofs.Generator.Lcl
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.generator, helper: the data of the equations on the coarse lattice

`c = -βδ𝒢β*` is `O₀` and `h = ℛδ𝒩Ξ_c = 𝒩_c - ℛ𝒩_fĨ` is `O₋₁`: the leads of `𝒩_c` and `ℛ𝒩_fĨ` agree since `b⁻²Ĩ*`
reproduces the affine fields. The compatibility relations follow from the equations of the two pairs.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N} {X : Lie N}

/-- `δ𝒢`. -/
def dG (K : Construction N ε) (X : Lie N) (J : JointData N) (R : ℝ) : TKer N JLink JLink :=
  (J.pairPlus K X R).1 - (J.pairMinus K X R).1

/-- `δ𝒩`. -/
def dN (K : Construction N ε) (X : Lie N) (J : JointData N) (R : ℝ) : TKer N (Pt ℤ) JLink :=
  (J.pairPlus K X R).2 - (J.pairMinus K X R).2

/-- `c = -βδ𝒢β*`. -/
def cR (K : Construction N ε) (X : Lie N) (J : JointData N) (R : ℝ) : TKer N (Link ℤ) (Link ℤ) :=
  -(((iCk N).adj.mul (dG K X J R)).mul (iCk N))

/-- `h = ℛδ𝒩Ξ_c`. -/
def hR (K : Construction N ε) (X : Lie N) (J : JointData N) (R : ℝ) : TKer N (Pt ℤ) (Link ℤ) :=
  ((M3.Joint.restrZ K.b).mul (dN K X J R)).mul (XiC (J.Itil K X))

/-- The lead with a constant factor. -/
theorem cK_smul {b : ℕ} {κ κ' : JSpace} (g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ) (r R : ℝ) :
    cK X b κ κ' (fun j o o' R x => r * g j o o' R x) R = r • cK X b κ κ' g R := by
  refine (YMFlow.Lib.Resolvent.ofFrame_frPoly X (κ.sites b) (κ'.sites b) _).symm.trans
    (Eq.trans ?_ (YMFlow.Lib.Resolvent.ofFrame_frPoly X (κ.sites b) (κ'.sites b) _))
  show oF X _ _ (fun j s s' => fc X (κ.sites b) (κ'.sites b) _ j s s') = oF X _ _ fun j s s' => fc X (κ.sites b) (κ'.sites b) _ j s s'
  refine congrArg (oF X _ _) ?_
  funext j s s'
  rw [fc_rsmul, fc_cK, fc_cK, smul_smul]
  exact congrArg (· • Zp X j) (by ring)

theorem cK_restr {b : ℕ} (hb : 1 ≤ b) (g : Fin 3 → Option Dir → Option Dir → ℝ → (Dir → ℝ) → ℝ) (R : ℝ) :
    (M3.Joint.restrZ b).mul (cK X b .fineP .coarseL g R) = cK X b .coarseP .coarseL g R := by
  rw [restrZ_eq, em_adj_mul]
  have e : ∀ y : Pt ℤ, (JSpace.fineP.sites b).pos (coarseZ b y) = (JSpace.coarseP.sites b).pos y := cz_pos hb
  funext n y s
  show cK X b .fineP .coarseL g R n (coarseZ b y) s = _
  unfold cK leadK TKer.ofFrame
  simp only [e]
  rfl

theorem inv_iC : (iCk N).CommInversion (jointLinkSites K.b) linkSites := fun n e s => by
  rcases e with e | e
  · show _ • em Sum.inr n (Sum.inl _) _ = em Sum.inr n (Sum.inl e) s
    unfold em
    rw [if_neg fun h => Sum.inl_ne_inr h.2, if_neg fun h => Sum.inl_ne_inr h.2, smul_zero]
  · have h := inv_one (N := N) iok_link n e s
    have e1 : ∀ e' s', (iCk N) n (Sum.inr e') s' = (TKer.one : TKer N (Link ℤ) (Link ℤ)) n e' s' := fun e' s' => by
      unfold iCk em TKer.one
      simp only [Sum.inr.injEq]
    show _ • (iCk N) n (Sum.inr _) _ = _
    rw [e1, e1]; exact h

section Facts

variable (hJo : Joint.Stmt N ε K) (hC : Compositions.Stmt N) (hSl : Slow.Stmt N ε K) (hS : Scaling.Stmt N ε K) (hq : 2 ≤ q)
  (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
include hJo hC hSl hS hq hX hV

theorem rep_dG : Rep X K.b .joint .joint 0 (dG K X J) :=
  ((cls_Gp hJo hC hSl hS hq hX hV).sub (cls_Gm hJo hC hSl hS hq hX hV)).congr fun R _ => by
    show (J.pairPlus K X R).1 - (J.pairMinus K X R).1 = _
    abel

omit hSl in
theorem rep_dN : Rep X K.b .fineP .joint 1 (dN K X J) :=
  (cls_Np hJo hC hS hq hX hV).sub (cls_Nm hC hS hq hX hV)

theorem rep_c : Rep X K.b .coarseL .coarseL 0 (cR K X J) := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have jC : Jk X K.b .joint .coarseL (iCk N) := jk_iC hb
  have h1 := (jC.adj hb).mul_r hC hX hb ((jC.adj hb).mul_l hC hX hb (rep_dG hJo hC hSl hS hq hX hV))
  exact h1.neg

omit hC hSl hS in
theorem jk_It : Jk X K.b .fineL .coarseL (J.Itil K X) := by
  obtain ⟨⟨⟨C, c, hc, h1⟩, h2, h3⟩, -⟩ := jk_Xc hJo hq hX hV
  exact ⟨⟨C, c, hc, fun j s s' α β => h1 j (Sum.inl s) s' α β⟩, fun u hu n s s' => h2 u hu n (Sum.inl s) s',
    fun n s s' => h3 n (Sum.inl s) s'⟩

/-- `𝒩_fĨ` has the lead of `𝒩_c`. -/
theorem rep_NI : Rep X K.b .fineP .coarseL (-1) fun R =>
    ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj).mul (J.Itil K X) - cK X K.b .fineP .coarseL (gN K.b) R := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have hb0 : ((K.b : ℝ) ^ 2) ≠ 0 := by have : (1 : ℝ) ≤ K.b := by exact_mod_cast hb
                                       positivity
  obtain ⟨-, -, -, -, -, -, -, -, hA, -⟩ := hSl q hq Fd X hX J hV.2
  have j1 := jk_smul ((K.b : ℝ) ^ 2)⁻¹ ((jk_It hJo hq hX hV).adj hb)
  have h1 := Ld.mul_r hC hX hb ((gd_gN hb).smul _) j1 (fun c d => hA (fun i => c (some i)) fun k i => d k (some i))
    (ld_Nf hS (by omega) hX.le hV hb)
  refine (Rep.smul ((K.b : ℝ) ^ 2) h1).congr fun R _ => ?_
  have e1 : (((K.b : ℝ) ^ 2)⁻¹ • (J.Itil K X).adj).adj = ((K.b : ℝ) ^ 2)⁻¹ • J.Itil K X := by
    funext n s s'
    show (((K.b : ℝ) ^ 2)⁻¹ • ((J.Itil K X) n s s').transpose).transpose = _
    rw [Matrix.transpose_smul, Matrix.transpose_transpose]; rfl
  beta_reduce
  rw [cK_smul, e1, YMFlow.Lib.Resolvent.mul_smul_right, ← smul_sub, smul_smul, mul_inv_cancel₀ hb0, one_smul]

omit hC hSl in
/-- `ℛδ𝒩Ξ_c = 𝒩_c - ℛ𝒩_fĨ`. -/
theorem hR_eq {R : ℝ} (hR2 : 2 ≤ R) : hR K X J R = (J.Sc R).mul (Dker0 X).adj -
    (M3.Joint.restrZ K.b).mul (((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj).mul (J.Itil K X)) := by
  have P := mk_PF hJo hS hq hX hV
  have l := P.lf
  have g := P.grel
  obtain ⟨p, p'⟩ := mk_pairs hJo hq hX hV hR2
  have gc := (cls_Nc hS hq hX hV).gt hR2
  have gf := (cls_Nf hS hq hX hV).gt hR2
  have hdN : GT K.b .fineP .joint (dN K X J R) := p'.gN.sub p.gN
  have e1 : oG K.b .fineP .joint (J.pairMinus K X R).2 =
      oG K.b .fineP .fineL ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj) * (rF N K.b).st := by
    rw [Nm_eq, rF_st, oGL_mul gf lt_iF.adj]
  have e2 : (rZ N K.b).st * oL K.b .fineP .joint (aK K X J) = 0 := by
    rw [oL_aK P, oL_Dp' hJo hS hq hX hV]
    simp only [mul_sub, ← mul_assoc]
    rw [g.RS]; simp only [zero_mul, sub_zero]
  have e3 : (rC N K.b).st * oL K.b .joint .coarseL (XiC (J.Itil K X)) = oL K.b .coarseL .coarseL TKer.one := by
    rw [oL_Xc P, mul_add, ← mul_assoc, rCF, zero_mul, zero_add, rCC]
  have e4 : (rF N K.b).st * oL K.b .joint .coarseL (XiC (J.Itil K X)) = oL K.b .fineL .coarseL (J.Itil K X) := by
    rw [oL_Xc P, mul_add, ← mul_assoc, rFF, rFC, add_zero, oL_one_l l.It]
  have e5 : (rZ N K.b).st * oL K.b .fineP .joint (aK K X J) = (0 : Om (wL N K.b)) := e2
  have e6 : oG K.b .fineP .joint (aK K X J) = oL K.b .fineP .joint (aK K X J) * oG K.b .joint .joint TKer.one := by
    rw [oLG_mul l.aK LT.one.gt, mul_one_gt l.aK.gt]
  refine oG_inj (b := K.b) (κ := .coarseP) (κ' := .coarseL) ((lt_restr.mul_gt hdN).mul_lt l.Xc)
    (gc.sub (lt_restr.mul_gt (gf.mul_lt l.It))) ?_
  rw [oG_sub gc (lt_restr.mul_gt (gf.mul_lt l.It)), ← oLG_mul lt_restr (gf.mul_lt l.It), ← oGL_mul gf l.It, ← rZ_st]
  unfold hR
  rw [← oGL_mul (lt_restr.mul_gt hdN) l.Xc, ← oLG_mul lt_restr hdN, ← rZ_st]
  unfold dN
  rw [oG_sub p'.gN p.gN, Np_eq hJo hS hq hX hV hR2, e1, e6]
  calc _ = (rZ N K.b).st * oL K.b .fineP .joint (aK K X J) * oG K.b .joint .joint TKer.one *
        oL K.b .joint .coarseL (XiC (J.Itil K X)) +
      (rZ N K.b).st * oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I) *
        oG K.b .coarseP .coarseL ((J.Sc R).mul (Dker0 X).adj) * ((rC N K.b).st * oL K.b .joint .coarseL (XiC (J.Itil K X))) -
      (rZ N K.b).st * (oG K.b .fineP .fineL ((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj) *
        ((rF N K.b).st * oL K.b .joint .coarseL (XiC (J.Itil K X)))) := by noncomm_ring
    _ = _ := by rw [e2, e3, e4, g.ri, oG_one_l gc, oG_one_r gc]; noncomm_ring

/-- **`h` is `O₋₁`.** -/
theorem rep_h : Rep X K.b .coarseP .coarseL (-1) (hR K X J) := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have h1 := ld_Nc hS (by omega) hX.le hV hb
  have h2 := (jk_restr hb).mul_l hC hX hb (rep_NI hJo hC hSl hS hq hX hV)
  refine (Rep.sub h1 h2).congr fun R hR2 => ?_
  have l := (mk_PF hJo hS hq hX hV).lf
  have gf := (cls_Nf hS hq hX hV).gt hR2
  have gk : GT K.b .fineP .coarseL (cK X K.b .fineP .coarseL (gN K.b) R) := (cK_rep hb (gd_gN hb)).gt hR2
  have e : (M3.Joint.restrZ K.b).mul (((J.Sf K.b (K.b * R)).mul (Dker0 (fineX K.b X)).adj).mul (J.Itil K X) -
      cK X K.b .fineP .coarseL (gN K.b) R) = (M3.Joint.restrZ K.b).mul (((J.Sf K.b (K.b * R)).mul
        (Dker0 (fineX K.b X)).adj).mul (J.Itil K X)) - cK X K.b .coarseP .coarseL (gN K.b) R := by
    rw [← cK_restr hb, restrZ_eq, em_adj_mul, em_adj_mul, em_adj_mul]; rfl
  rw [hR_eq hJo hS hq hX hV hR2, e]
  abel

/-- **The data of the equations on the coarse lattice.** -/
theorem mk_St : St X K.b (Kker (Fd.Winf 0).toLocalTerms X) 0 (cR K X J) (hR K X J) := by
  have P := mk_PF hJo hS hq hX hV
  have l := P.lf
  have key : ∀ R : ℝ, 2 ≤ R → GT K.b .joint .joint (dG K X J R) ∧ GT K.b .fineP .joint (dN K X J R) := fun R hR2 =>
    ⟨(mk_pairs hJo hq hX hV hR2).2.gG.sub (mk_pairs hJo hq hX hV hR2).1.gG,
      (mk_pairs hJo hq hX hV hR2).2.gN.sub (mk_pairs hJo hq hX hV hR2).1.gN⟩
  have gc0 : ∀ R : ℝ, 2 ≤ R → GT K.b .coarseL .coarseL (((iCk N).adj.mul (dG K X J R)).mul (iCk N)) := fun R hR2 =>
    (lt_iC.adj.mul_gt (key R hR2).1).mul_lt lt_iC
  have ec : ∀ R : ℝ, 2 ≤ R → oG K.b .coarseL .coarseL (cR K X J R) =
      -((rC N K.b).st * oG K.b .joint .joint (dG K X J R) * rC N K.b) := fun R hR2 => by
    unfold cR
    rw [oG_neg (gc0 R hR2), ← oGL_mul (lt_iC.adj.mul_gt (key R hR2).1) lt_iC, ← oLG_mul lt_iC.adj (key R hR2).1, ← rC_st]; rfl
  have eh : ∀ R : ℝ, 2 ≤ R → oG K.b .coarseP .coarseL (hR K X J R) =
      (rZ N K.b).st * oG K.b .fineP .joint (dN K X J R) * oL K.b .joint .coarseL (XiC (J.Itil K X)) := fun R hR2 => by
    unfold hR
    rw [← oGL_mul (lt_restr.mul_gt (key R hR2).2) l.Xc, ← oLG_mul lt_restr (key R hR2).2, ← rZ_st]
  have rc := rep_c hJo hC hSl hS hq hX hV
  have rh := rep_h hJo hC hSl hS hq hX hV
  refine ⟨rc, rh, fun R _ => van_zero _, fun R _ => van_zero _, fun R hR2 => ?_, fun R hR2 => ?_, fun R hR2 => ?_,
    fun R hR2 => ?_, fun R hR2 => ?_⟩
  · refine oG_inj (b := K.b) (κ := .coarseL) (κ' := .coarseL) (rc.gt hR2).adj (rc.gt hR2) ?_
    have sdG : (dG K X J R).adj = dG K X J R := by
      unfold dG; rw [Lib.SUChart.adj_sub, (mk_pairs hJo hq hX hV hR2).1.sym, (mk_pairs hJo hq hX hV hR2).2.sym]
    have e5 : (rC N K.b).st.st = rC N K.b := rfl
    rw [← st_oG (rc.gt hR2), ec R hR2, Om.st_neg, Om.st_mul, Om.st_mul, st_oG (key R hR2).1, sdG, e5, mul_assoc]
  · have r := P.jrel (mk_pairs hJo hq hX hV hR2).1 (mk_pairs hJo hq hX hV hR2).2
    refine oG_inj (b := K.b) (κ := .coarseL) (κ' := .coarseL) ((rc.gt hR2).mul_lt l.Kc) (l.Dc.mul_gt (rh.gt hR2)) ?_
    rw [← oGL_mul (rc.gt hR2) l.Kc, ← oLG_mul l.Dc (rh.gt hR2), ec R hR2, eh R hR2]
    exact r.compat1
  · have r := P.jrel (mk_pairs hJo hq hX hV hR2).1 (mk_pairs hJo hq hX hV hR2).2
    refine oG_inj (b := K.b) (κ := .coarseP) (κ' := .coarseP) ((rh.gt hR2).mul_lt l.Dc) gt_zero ?_
    rw [← oGL_mul (rh.gt hR2) l.Dc, eh R hR2, oG_zero]
    exact r.compat2
  · obtain ⟨⟨i1, -⟩, ⟨-, -, i2⟩, -⟩ := pair_sym hJo hq hX hV hR2
    have iD : (dG K X J R).CommInversion (jointLinkSites K.b) (jointLinkSites K.b) := YMFlow.Lib.Resolvent.ci_sub i2 i1
    exact inv_neg (inv_mul (iok_sites K.b .joint) (inv_mul (iok_sites K.b .joint) (YMFlow.Lib.Resolvent.ci_adj inv_iC) iD) inv_iC)
  · obtain ⟨⟨-, i1⟩, -, -, -, i2⟩ := pair_sym hJo hq hX hV hR2
    have iD : (dN K X J R).CommInversion (finePtSites K.b) (jointLinkSites K.b) := YMFlow.Lib.Resolvent.ci_sub i2 i1
    exact inv_mul (iok_sites K.b .joint) (inv_mul (iok_sites K.b .fineP) inv_restr iD) (jk_Xc hJo hq hX hV).2

end Facts

end YMFlow.M3.Proofs.Generator
