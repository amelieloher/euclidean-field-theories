module

public import YMFlow.M3.Proofs.Generator.Red

/-!
# l.generator, helper: the reduction to the coarse lattice for the kernels

From a solution `M` of `𝒟_cM + M*𝒟_c* = -βδ𝒢β*`, `M𝒦_c = ℛδ𝒩Ξ` the kernel `ℳ₁` with `δ𝒢 = -𝒟ℳ₁ - ℳ₁*𝒟*`, `δ𝒩 = ℳ₁𝒦`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (J : JointData N)

/-- `a = 𝒟∘⁺(1, -𝓘)`. -/
def aK : TKer N (Pt ℤ) JLink := TKer.jrow (DcircPlus K X J.So) (-((DcircPlus K X J.So).mul J.I))

/-- `P̂ = 𝒢∘` on the joint links. -/
def Ph : TKer N JLink JLink := TKer.jblock J.Go 0 0 0

/-- `ℳ_c = ℛδ𝒩P̂ + MΞ*`. -/
def McK (dN : TKer N (Pt ℤ) JLink) (M : TKer N (Pt ℤ) (Link ℤ)) : TKer N (Pt ℤ) JLink :=
  ((M3.Joint.restrZ K.b).mul dN).mul (Ph J) + M.mul (XiC (J.Itil K X)).adj

/-- `½aδ𝒢a*`. -/
def HK (dG : TKer N JLink JLink) : TKer N (Pt ℤ) (Pt ℤ) := (1 / 2 : ℝ) • (((aK K X J).mul dG).mul (aK K X J).adj)

/-- `ℳ₁ = -aδ𝒢 + ½aδ𝒢a*𝒟* + Ĩ₀ℳ_c`. -/
def M1K (dG : TKer N JLink JLink) (dN : TKer N (Pt ℤ) JLink) (M : TKer N (Pt ℤ) (Link ℤ)) : TKer N (Pt ℤ) JLink :=
  -((aK K X J).mul dG) + (HK K X J dG).mul (Db K X).adj + (Itilde0 K X J.So J.Go J.I).mul (McK K X J dN M)

variable {K W0 X J}

theorem LF.aK (h : LF K W0 X J) : LT K.b .fineP .joint (aK K X J) := lt_jrow h.Dp (h.Dp.mul h.I).neg

theorem LF.Ph (h : LF K W0 X J) : LT K.b .joint .joint (Ph J) := lt_jblock h.Go lt_zero lt_zero lt_zero

/-- The facts of x.joint and of the pairs which the reduction uses. -/
structure PF (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (J : JointData N) : Prop where
  lf : LF K W0 X J
  gap : J.ValidGap K W0 X
  kd : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0
  ks : (Kker W0.toLocalTerms (fineX K.b X)).adj = Kker W0.toLocalTerms (fineX K.b X)
  qd : (QprimeKer K X).mul (Dker0 (fineX K.b X)) = (Dker0 X).mul (M3.Joint.restrZ K.b)
  ri : ∀ (n : Fin 3) (y y' : Pt ℤ), Itilde0 K X J.So J.Go J.I n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0
  di : (Dker0 (fineX K.b X)).mul (Itilde0 K X J.So J.Go J.I) = (J.Itil K X).mul (Dker0 X)
  xkx : (XiC (J.Itil K X)).adj.mul ((Kb K W0 X).mul (XiC (J.Itil K X))) = Kker W0.toLocalTerms X
  xkp : (XiC (J.Itil K X)).adj.mul ((Kb K W0 X).mul (TKer.jcol (PiCirc K X J.So) 0)) = 0

/-- The facts of a pair on the joint space. -/
structure PairF (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (G : TKer N JLink JLink)
    (Nk : TKer N (Pt ℤ) JLink) : Prop where
  gG : GT K.b .joint .joint G
  gN : GT K.b .fineP .joint Nk
  sym : G.adj = G
  gk : G.mul (Kb K W0 X) + (Db K X).mul Nk = TKer.one
  nd : Nk.mul (Db K X) = TKer.one

section Letters

variable (h : PF K W0 X J)
include h

theorem oL_Kb : oL K.b .joint .joint (Kb K W0 X) = rF N K.b * oL K.b .fineL .fineL (KfQ K W0 X) * (rF N K.b).st -
    rF N K.b * oL K.b .fineL .coarseL (QprimeKer K X).adj * (rC N K.b).st -
    rC N K.b * oL K.b .coarseL .fineL (QprimeKer K X) * (rF N K.b).st + rC N K.b * (rC N K.b).st := by
  have l := h.lf
  have e : rC N K.b * oL K.b .coarseL .coarseL TKer.one = rC N K.b := oL_one_r lt_iC
  rw [Kb, oL_jblock l.KQ l.Q.adj.neg l.Q.neg LT.one, oL_neg l.Q.adj, oL_neg l.Q, e]
  noncomm_ring

theorem oL_Db : oL K.b .joint .fineP (Db K X) = rF N K.b * oL K.b .fineL .fineP (Dker0 (fineX K.b X)) +
    rC N K.b * (oL K.b .coarseL .coarseP (Dker0 X) * (rZ N K.b).st) := by
  rw [Db, oL_jcol h.lf.Df (h.lf.Dc.mul lt_restr), ← oL_mul h.lf.Dc lt_restr, rZ_st]

theorem oL_aK : oL K.b .fineP .joint (aK K X J) = oL K.b .fineP .fineL (DcircPlus K X J.So) * (rF N K.b).st -
    oL K.b .fineP .fineL (DcircPlus K X J.So) * oL K.b .fineL .coarseL J.I * (rC N K.b).st := by
  have l := h.lf
  rw [aK, oL_jrow l.Dp (l.Dp.mul l.I).neg, oL_neg (l.Dp.mul l.I), ← oL_mul l.Dp l.I]
  noncomm_ring

theorem oL_Ph : oL K.b .joint .joint (Ph J) = rF N K.b * oL K.b .fineL .fineL J.Go * (rF N K.b).st := by
  rw [Ph, oL_jblock h.lf.Go lt_zero lt_zero lt_zero, oL_zero, oL_zero, oL_zero]
  noncomm_ring

theorem oL_Xc : oL K.b .joint .coarseL (XiC (J.Itil K X)) =
    rF N K.b * oL K.b .fineL .coarseL (J.Itil K X) + rC N K.b := by
  have e : rC N K.b * oL K.b .coarseL .coarseL TKer.one = rC N K.b := oL_one_r lt_iC
  rw [XiC, oL_jcol h.lf.It LT.one, e]

theorem PF.grel : GRel (oL K.b .fineL .fineL (TKer.one : TKer N _ _)) (oL K.b .coarseL .coarseL TKer.one)
      (oL K.b .fineP .fineP TKer.one) (oL K.b .coarseP .coarseP TKer.one) (rF N K.b) (rC N K.b) (rF N K.b).st
      (rC N K.b).st (oL K.b .fineL .fineL (KfQ K W0 X)) (oL K.b .fineL .fineL (Kker W0.toLocalTerms (fineX K.b X)))
      (oL K.b .coarseL .fineL (QprimeKer K X)) (oL K.b .fineL .coarseL (QprimeKer K X).adj)
      (oL K.b .fineL .fineP (Dker0 (fineX K.b X))) (oL K.b .fineL .fineP (Dker0 (fineX K.b X))).st
      (oL K.b .coarseL .coarseP (Dker0 X)) (rZ N K.b).st (rZ N K.b) (oL K.b .fineP .fineP J.So)
      (oL K.b .fineL .fineL J.Go) (oL K.b .fineL .coarseL J.I) (oL K.b .fineL .coarseL (J.Itil K X))
      (oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I)) :=
  Generator.grel h.lf h.gap h.kd h.qd h.ri h.di

/-- `1 = P̂𝒦 + 𝒟a + Ξβ`. -/
theorem PF.one : oL K.b .joint .joint (Ph J) * oL K.b .joint .joint (Kb K W0 X) +
    oL K.b .joint .fineP (Db K X) * oL K.b .fineP .joint (aK K X J) +
      oL K.b .joint .coarseL (XiC (J.Itil K X)) * (rC N K.b).st = oL K.b .joint .joint TKer.one := by
  rw [oL_Ph h, oL_Kb h, oL_Db h, oL_aK h, oL_Xc h, ← r_one]
  exact h.grel.one (oL_Dp h.lf)

theorem PF.kdj : oL K.b .joint .joint (Kb K W0 X) * oL K.b .joint .fineP (Db K X) = 0 := by
  rw [oL_Kb h, oL_Db h]; exact h.grel.kd

theorem PF.xk : (oL K.b .joint .coarseL (XiC (J.Itil K X))).st * oL K.b .joint .joint (Kb K W0 X) =
    oL K.b .coarseL .coarseL (Kker W0.toLocalTerms X) * (rC N K.b).st := by
  have l := h.lf
  refine h.grel.xk (D := oL K.b .joint .fineP (Db K X)) (a := oL K.b .fineP .joint (aK K X J)) (oL_Dp l) ?_ ?_ h.kdj
    ?_ ?_
  · rw [← oL_Xc h, st_oL l.Xc, oL_mul l.Kj l.Xc, oL_mul l.Xc.adj (l.Kj.mul l.Xc)]
    exact congrArg _ h.xkx
  · have e : rF N K.b * oL K.b .fineL .fineL (PiCirc K X J.So) = oL K.b .joint .fineL (TKer.jcol (PiCirc K X J.So) 0) := by
      rw [oL_jcol l.Pi lt_zero, oL_zero, mul_zero, add_zero]
    have lp : LT K.b .joint .fineL (TKer.jcol (PiCirc K X J.So) 0) := lt_jcol l.Pi lt_zero
    rw [oL_Dp l, ← oL_Pi l, e, st_oL l.Xc, oL_mul l.Kj lp, oL_mul l.Xc.adj (l.Kj.mul lp)]
    exact (congrArg _ h.xkp).trans oL_zero
  · rw [r_one]; exact oL_one_r l.Kj
  · rw [← oL_Ph h, ← oL_Xc h, r_one]; exact h.one

theorem PF.Kst : (oL K.b .joint .joint (Kb K W0 X)).st = oL K.b .joint .joint (Kb K W0 X) := by
  have l := h.lf
  have e1 : (KfQ K W0 X).adj = KfQ K W0 X := by
    rw [KfQ, Lib.Resolvent.adj_add', h.ks]
    exact congrArg _ (mul_adj_lg (κ := .fineL) (κ' := .coarseL) (κ'' := .fineL) l.Q.adj l.Q.gt)
  have e2 : (oL K.b .fineL .coarseL (QprimeKer K X).adj).st = oL K.b .coarseL .fineL (QprimeKer K X) := st_oL l.Q.adj
  have e3 : (oL K.b .coarseL .fineL (QprimeKer K X)).st = oL K.b .fineL .coarseL (QprimeKer K X).adj := st_oL l.Q
  have e4 : (oL K.b .fineL .fineL (KfQ K W0 X)).st = oL K.b .fineL .fineL (KfQ K W0 X) := by rw [st_oL l.KQ, e1]
  have e5 : (rF N K.b).st.st = rF N K.b := rfl
  have e6 : (rC N K.b).st.st = rC N K.b := rfl
  rw [oL_Kb h]
  simp only [Om.st_sub, Om.st_add, Om.st_mul, e2, e3, e4, e5, e6]
  noncomm_ring

theorem PF.Pst : (oL K.b .joint .joint (Ph J)).st = oL K.b .joint .joint (Ph J) := by
  have e1 : J.Go.adj = J.Go := by funext n e e'; exact (h.gap.2.1.1 n e' e).symm
  have e5 : (rF N K.b).st.st = rF N K.b := rfl
  rw [oL_Ph h, Om.st_mul, Om.st_mul, st_oL h.lf.Go, e1, e5, mul_assoc]

end Letters

theorem PF.jrel (h : PF K W0 X J) {G G' : TKer N JLink JLink} {Nk Nk' : TKer N (Pt ℤ) JLink}
    (p : PairF K W0 X G Nk) (p' : PairF K W0 X G' Nk') :
    JRel (oL K.b .joint .joint (Kb K W0 X)) (oL K.b .joint .fineP (Db K X)) (oL K.b .joint .fineP (Db K X)).st
      (oL K.b .fineP .joint (aK K X J)) (oL K.b .fineP .joint (aK K X J)).st (oL K.b .joint .joint (Ph J))
      (oL K.b .joint .coarseL (XiC (J.Itil K X))) (oL K.b .joint .coarseL (XiC (J.Itil K X))).st (rC N K.b).st
      (rC N K.b) (oL K.b .coarseL .coarseL (Kker W0.toLocalTerms X)) (oL K.b .coarseL .coarseP (Dker0 X))
      (oL K.b .coarseL .coarseP (Dker0 X)).st (rZ N K.b).st (rZ N K.b)
      (oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I)) (oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I)).st
      (oG K.b .joint .joint (G' - G)) (oG K.b .fineP .joint (Nk' - Nk)) (oG K.b .fineP .joint (Nk' - Nk)).st := by
  have l := h.lf
  have hdG := p'.gG.sub p.gG
  have hdN := p'.gN.sub p.gN
  have sG : (oG K.b .joint .joint (G' - G)).st = oG K.b .joint .joint (G' - G) := by
    rw [st_oG hdG, Lib.SUChart.adj_sub, p.sym, p'.sym]
  have l1 := (congrArg (· * oG K.b .joint .joint (G' - G)) h.one).trans (oG_one_l hdG)
  have gk : oG K.b .joint .joint (G' - G) * oL K.b .joint .joint (Kb K W0 X) =
      -(oL K.b .joint .fineP (Db K X) * oG K.b .fineP .joint (Nk' - Nk)) := by
    have e1 : oG K.b .joint .joint G * oL K.b .joint .joint (Kb K W0 X) + oL K.b .joint .fineP (Db K X) *
        oG K.b .fineP .joint Nk = oG K.b .joint .joint TKer.one := by
      rw [oGL_mul p.gG l.Kj, oLG_mul l.Dj p.gN, ← oG_add (p.gG.mul_lt l.Kj) (l.Dj.mul_gt p.gN)]
      exact congrArg _ p.gk
    have e2 : oG K.b .joint .joint G' * oL K.b .joint .joint (Kb K W0 X) + oL K.b .joint .fineP (Db K X) *
        oG K.b .fineP .joint Nk' = oG K.b .joint .joint TKer.one := by
      rw [oGL_mul p'.gG l.Kj, oLG_mul l.Dj p'.gN, ← oG_add (p'.gG.mul_lt l.Kj) (l.Dj.mul_gt p'.gN)]
      exact congrArg _ p'.gk
    rw [oG_sub p'.gG p.gG, oG_sub p'.gN p.gN, sub_mul, mul_sub, eq_sub_of_add_eq e1, eq_sub_of_add_eq e2]
    abel
  have xk := h.xk
  have kcs : (oL K.b .coarseL .coarseL (Kker W0.toLocalTerms X)).st = oL K.b .coarseL .coarseL (Kker W0.toLocalTerms X) := by
    have e : oL K.b .coarseL .coarseL (Kker W0.toLocalTerms X) = (oL K.b .joint .coarseL (XiC (J.Itil K X))).st *
        oL K.b .joint .joint (Kb K W0 X) * oL K.b .joint .coarseL (XiC (J.Itil K X)) := by
      rw [st_oL l.Xc, mul_assoc, oL_mul l.Kj l.Xc, oL_mul l.Xc.adj (l.Kj.mul l.Xc)]
      exact congrArg _ h.xkx.symm
    rw [e, Om.st_mul, Om.st_mul, h.Kst]
    exact (mul_assoc _ _ _).symm
  have dI : oL K.b .joint .fineP (Db K X) * oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I) =
      oL K.b .joint .coarseL (XiC (J.Itil K X)) * oL K.b .coarseL .coarseP (Dker0 X) := by
    rw [oL_Db h, oL_Xc h]; exact h.grel.dI
  have bd : (rC N K.b).st * oL K.b .joint .fineP (Db K X) = oL K.b .coarseL .coarseP (Dker0 X) * (rZ N K.b).st := by
    rw [oL_Db h]; exact h.grel.bd
  exact
  { l1 := l1
    r1 := by
      have := congrArg Om.st l1
      rw [Om.st_mul, sG, Om.st_add, Om.st_add, Om.st_mul, Om.st_mul, Om.st_mul, h.Kst, h.Pst] at this
      exact this
    n1 := (congrArg (oG K.b .fineP .joint (Nk' - Nk) * ·) h.one).trans (oG_one_r hdN)
    gk := gk
    kg := by
      have := congrArg Om.st gk
      rw [Om.st_mul, sG, h.Kst, Om.st_neg, Om.st_mul] at this
      exact this
    nd := by
      rw [oG_sub p'.gN p.gN, sub_mul, oGL_mul p'.gN l.Dj, oGL_mul p.gN l.Dj, sub_eq_zero]
      exact congrArg _ (p'.nd.trans p.nd.symm)
    kd := h.kdj
    dk := by
      have := congrArg Om.st h.kdj
      rwa [Om.st_mul, h.Kst, Om.st_zero] at this
    xk := xk
    kx := by
      have := congrArg Om.st xk
      rw [Om.st_mul, Om.st_mul, h.Kst, kcs] at this
      exact this
    di := dI
    id := by
      have := congrArg Om.st dI
      rwa [Om.st_mul, Om.st_mul] at this
    bd := bd
    db := by
      have := congrArg Om.st bd
      rw [Om.st_mul, Om.st_mul] at this
      exact this
    ad := by
      rw [oL_aK h, oL_Db h, h.grel.aD (oL_Dp l), sub_mul, oG_one_l hdN, mul_assoc] }

/-- **The reduction to the coarse lattice.** -/
theorem reduce (h : PF K W0 X J) {G G' : TKer N JLink JLink} {Nk Nk' : TKer N (Pt ℤ) JLink}
    (p : PairF K W0 X G Nk) (p' : PairF K W0 X G' Nk') {M : TKer N (Pt ℤ) (Link ℤ)} (hM : GT K.b .coarseP .coarseL M)
    (h1 : (Dker0 X).mul M + M.adj.mul (Dker0 X).adj = -(((iCk N).adj.mul (G' - G)).mul (iCk N)))
    (h2 : M.mul (Kker W0.toLocalTerms X) = ((M3.Joint.restrZ K.b).mul (Nk' - Nk)).mul (XiC (J.Itil K X))) :
    GT K.b .coarseP .joint (McK K X J (Nk' - Nk) M) ∧ GT K.b .fineP .joint (M1K K X J (G' - G) (Nk' - Nk) M) ∧
      G' - G = -((Db K X).mul (M1K K X J (G' - G) (Nk' - Nk) M)) -
        (M1K K X J (G' - G) (Nk' - Nk) M).adj.mul (Db K X).adj ∧
      Nk' - Nk = (M1K K X J (G' - G) (Nk' - Nk) M).mul (Kb K W0 X) := by
  have l := h.lf
  have r := h.jrel p p'
  have hdG := p'.gG.sub p.gG
  have hdN := p'.gN.sub p.gN
  set dG := G' - G
  set dN := Nk' - Nk
  have sdG : dG.adj = dG := by rw [Lib.SUChart.adj_sub, p.sym, p'.sym]
  have gMc : GT K.b .coarseP .joint (McK K X J dN M) :=
    ((lt_restr.mul_gt hdN).mul_lt l.Ph).add (hM.mul_lt l.Xc.adj)
  have gaG : GT K.b .fineP .joint ((aK K X J).mul dG) := l.aK.mul_gt hdG
  have gaGa : GT K.b .fineP .fineP (((aK K X J).mul dG).mul (aK K X J).adj) := gaG.mul_lt l.aK.adj
  have gH : GT K.b .fineP .fineP (HK K X J dG) := gaGa.smul _
  have gM1 : GT K.b .fineP .joint (M1K K X J dG dN M) := (gaG.neg.add (gH.mul_lt l.Dj.adj)).add (l.I0.mul_gt gMc)
  -- the letters
  have eMc : oG K.b .coarseP .joint (McK K X J dN M) = (rZ N K.b).st * oG K.b .fineP .joint dN *
      oL K.b .joint .joint (Ph J) + oG K.b .coarseP .coarseL M * (oL K.b .joint .coarseL (XiC (J.Itil K X))).st := by
    rw [rZ_st, oLG_mul lt_restr hdN, oGL_mul (lt_restr.mul_gt hdN) l.Ph, st_oL l.Xc, oGL_mul hM l.Xc.adj,
      ← oG_add ((lt_restr.mul_gt hdN).mul_lt l.Ph) (hM.mul_lt l.Xc.adj)]
    rfl
  have eH : oG K.b .fineP .fineP (HK K X J dG) + oG K.b .fineP .fineP (HK K X J dG) =
      oL K.b .fineP .joint (aK K X J) * oG K.b .joint .joint dG * (oL K.b .fineP .joint (aK K X J)).st := by
    rw [st_oL l.aK, oLG_mul l.aK hdG, oGL_mul gaG l.aK.adj, ← oG_add gH gH, HK, ← add_smul]
    norm_num
  have eM1 : oG K.b .fineP .joint (M1K K X J dG dN M) = -(oL K.b .fineP .joint (aK K X J) * oG K.b .joint .joint dG) +
      oG K.b .fineP .fineP (HK K X J dG) * (oL K.b .joint .fineP (Db K X)).st +
      oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I) * ((rZ N K.b).st * oG K.b .fineP .joint dN *
      oL K.b .joint .joint (Ph J) + oG K.b .coarseP .coarseL M * (oL K.b .joint .coarseL (XiC (J.Itil K X))).st) := by
    rw [← eMc, oLG_mul l.I0 gMc, oLG_mul l.aK hdG, st_oL l.Dj, oGL_mul gH l.Dj.adj, ← oG_neg gaG,
      ← oG_add gaG.neg (gH.mul_lt l.Dj.adj), ← oG_add (gaG.neg.add (gH.mul_lt l.Dj.adj)) (l.I0.mul_gt gMc)]
    rfl
  have sH : (HK K X J dG).adj = HK K X J dG := by
    have e1 : (((aK K X J).mul dG).mul (aK K X J).adj).adj = ((aK K X J).mul dG).mul (aK K X J).adj := by
      refine oG_inj (b := K.b) (κ := .fineP) (κ' := .fineP) gaGa.adj gaGa ?_
      rw [← st_oG gaGa, ← oGL_mul gaG l.aK.adj, ← oLG_mul l.aK hdG, Om.st_mul, Om.st_mul, st_oL l.aK.adj, st_oL l.aK,
        st_oG hdG, sdG, Lib.SUChart.adj_adj_Compositions, mul_assoc]
    funext n s s'
    show ((1 / 2 : ℝ) • (((aK K X J).mul dG).mul (aK K X J).adj) n s' s).transpose = _
    rw [Matrix.transpose_smul]
    exact congrArg _ (congrFun (congrFun (congrFun e1 n) s) s')
  have eM2 : (oG K.b .fineP .joint (M1K K X J dG dN M)).st =
      -(oG K.b .joint .joint dG * (oL K.b .fineP .joint (aK K X J)).st) +
      oL K.b .joint .fineP (Db K X) * oG K.b .fineP .fineP (HK K X J dG) +
      (oL K.b .joint .joint (Ph J) * (oG K.b .fineP .joint dN).st * rZ N K.b +
        oL K.b .joint .coarseL (XiC (J.Itil K X)) * (oG K.b .coarseP .coarseL M).st) *
        (oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I)).st := by
    rw [eM1]
    simp only [Om.st_add, Om.st_neg, Om.st_mul, h.Pst]
    rw [st_oG hdG, st_oG gH, sdG, sH, ← mul_assoc]
    rfl
  -- the equations
  have k1 : oL K.b .coarseL .coarseP (Dker0 X) * oG K.b .coarseP .coarseL M + (oG K.b .coarseP .coarseL M).st *
      (oL K.b .coarseL .coarseP (Dker0 X)).st = -((rC N K.b).st * oG K.b .joint .joint dG * rC N K.b) := by
    rw [st_oG hM, st_oL l.Dc, oLG_mul l.Dc hM, oGL_mul hM.adj l.Dc.adj,
      ← oG_add (l.Dc.mul_gt hM) (hM.adj.mul_lt l.Dc.adj), rC_st, oLG_mul lt_iC.adj hdG, rC,
      oGL_mul (lt_iC.adj.mul_gt hdG) lt_iC, ← oG_neg ((lt_iC.adj.mul_gt hdG).mul_lt lt_iC)]
    exact congrArg _ h1
  have k2 : oG K.b .coarseP .coarseL M * oL K.b .coarseL .coarseL (Kker W0.toLocalTerms X) =
      (rZ N K.b).st * oG K.b .fineP .joint dN * oL K.b .joint .coarseL (XiC (J.Itil K X)) := by
    rw [oGL_mul hM l.Kc, rZ_st, oLG_mul lt_restr hdN, oGL_mul (lt_restr.mul_gt hdN) l.Xc]
    exact congrArg _ h2
  refine ⟨gMc, gM1, ?_, ?_⟩
  · refine oG_inj (b := K.b) (κ := .joint) (κ' := .joint) hdG ((l.Dj.mul_gt gM1).neg.sub (gM1.adj.mul_lt l.Dj.adj)) ?_
    rw [oG_sub (l.Dj.mul_gt gM1).neg (gM1.adj.mul_lt l.Dj.adj), oG_neg (l.Dj.mul_gt gM1), ← oLG_mul l.Dj gM1,
      ← oGL_mul gM1.adj l.Dj.adj, ← st_oG gM1, ← st_oL l.Dj, eM2]
    have := r.solve1 k1 eH
    rw [← eM1] at this
    rw [sub_eq_add_neg, ← neg_add]
    exact (neg_eq_iff_eq_neg.2 this).symm
  · refine oG_inj (b := K.b) (κ := .fineP) (κ' := .joint) hdN (gM1.mul_lt l.Kj) ?_
    rw [← oGL_mul gM1 l.Kj, eM1]
    exact (r.solve2 k2).symm

end YMFlow.M3.Proofs.Generator
