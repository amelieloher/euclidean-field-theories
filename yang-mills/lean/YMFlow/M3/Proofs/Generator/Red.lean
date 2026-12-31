module

public import YMFlow.M3.Proofs.Generator.Blk
public import YMFlow.M3.Proofs.Generator.Geo
public import YMFlow.M3.Proofs.Generator.Alg
public import YMFlow.M3.Statements.Frames

/-!
# l.generator, helper: the joint construction satisfies the relations of `GRel`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

instance fact_b (K : Construction N ε) : Fact (1 ≤ K.b) := ⟨by have := K.three_le_b; omega⟩

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N) (J : JointData N)

/-- The kernels of the joint construction are local. -/
structure LF : Prop where
  Q : LT K.b .coarseL .fineL (QprimeKer K X)
  Kf : LT K.b .fineL .fineL (Kker W0.toLocalTerms (fineX K.b X))
  Df : LT K.b .fineL .fineP (Dker0 (fineX K.b X))
  Dc : LT K.b .coarseL .coarseP (Dker0 X)
  Kc : LT K.b .coarseL .coarseL (Kker W0.toLocalTerms X)
  So : LT K.b .fineP .fineP J.So
  Go : LT K.b .fineL .fineL J.Go
  I : LT K.b .fineL .coarseL J.I
  I0 : LT K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I)

/-- `𝒦` on the joint space, by blocks. -/
def Kb : TKer N JLink JLink :=
  TKer.jblock (KfQ K W0 X) (-(QprimeKer K X).adj) (-(QprimeKer K X)) TKer.one

/-- `𝒟` on the joint space, by blocks. -/
def Db : TKer N JLink (Pt ℤ) := TKer.jcol (Dker0 (fineX K.b X)) ((Dker0 X).mul (M3.Joint.restrZ K.b))

variable {K W0 X J}

namespace LF

theorem fD (h : LF K W0 X J) : LT K.b .fineL .fineP (fineD K.b X) := by rw [YMFlow.Lib.Resolvent.fineD_eq]; exact h.Df.mul lt_int

theorem Dp (h : LF K W0 X J) : LT K.b .fineP .fineL (DcircPlus K X J.So) := h.So.mul h.fD.adj

theorem Pi (h : LF K W0 X J) : LT K.b .fineL .fineL (PiCirc K X J.So) := LT.one.sub (h.fD.mul h.Dp)

theorem KQ (h : LF K W0 X J) : LT K.b .fineL .fineL (KfQ K W0 X) := h.Kf.add (h.Q.adj.mul h.Q)

theorem It (h : LF K W0 X J) : LT K.b .fineL .coarseL (J.Itil K X) :=
  (h.Go.mul h.Q.adj).add ((LT.one.sub h.Pi).mul h.I)

theorem Xc (h : LF K W0 X J) : LT K.b .joint .coarseL (XiC (J.Itil K X)) := lt_jcol h.It LT.one

theorem Kj (h : LF K W0 X J) : LT K.b .joint .joint (Kb K W0 X) :=
  lt_jblock h.KQ h.Q.adj.neg h.Q.neg LT.one

theorem Dj (h : LF K W0 X J) : LT K.b .joint .fineP (Db K X) := lt_jcol h.Df (h.Dc.mul lt_restr)

end LF

/-- The projection `1 - ℛ*ℛ` onto the internal functions. -/
theorem st_int (b : ℕ) [Fact (1 ≤ b)] : (oL b .fineP .fineP (intOne b : TKer N (Pt ℤ) (Pt ℤ))).st =
    oL b .fineP .fineP (intOne b) := by
  rw [oL_int, Om.st_sub, Om.st_mul, st_oL LT.one]
  have : (rZ N b).st.st = rZ N b := rfl
  rw [this]
  exact congrArg (fun x => oL b .fineP .fineP x - rZ N b * (rZ N b).st) YMFlow.Lib.Resolvent.adj_one

theorem oL_fD (h : LF K W0 X J) : oL K.b .fineL .fineP (fineD K.b X) =
    oL K.b .fineL .fineP (Dker0 (fineX K.b X)) * (oL K.b .fineP .fineP TKer.one - rZ N K.b * (rZ N K.b).st) := by
  rw [← oL_int, oL_mul h.Df lt_int, ← YMFlow.Lib.Resolvent.fineD_eq]

theorem oL_fDs (h : LF K W0 X J) : oL K.b .fineP .fineL (fineD K.b X).adj =
    (oL K.b .fineP .fineP TKer.one - rZ N K.b * (rZ N K.b).st) * (oL K.b .fineL .fineP (Dker0 (fineX K.b X))).st := by
  rw [← st_oL h.fD, ← oL_int, oL_fD h, ← oL_int, Om.st_mul, st_int]

theorem oL_Dp (h : LF K W0 X J) : oL K.b .fineP .fineL (DcircPlus K X J.So) =
    oL K.b .fineP .fineP J.So * ((oL K.b .fineP .fineP TKer.one - rZ N K.b * (rZ N K.b).st) *
      (oL K.b .fineL .fineP (Dker0 (fineX K.b X))).st) := by
  rw [← oL_fDs h, oL_mul h.So h.fD.adj]; rfl

theorem oL_Pi (h : LF K W0 X J) : oL K.b .fineL .fineL (PiCirc K X J.So) =
    oL K.b .fineL .fineL TKer.one - oL K.b .fineL .fineP (Dker0 (fineX K.b X)) *
      (oL K.b .fineP .fineP TKer.one - rZ N K.b * (rZ N K.b).st) *
      (oL K.b .fineP .fineP J.So * ((oL K.b .fineP .fineP TKer.one - rZ N K.b * (rZ N K.b).st) *
        (oL K.b .fineL .fineP (Dker0 (fineX K.b X))).st)) := by
  rw [← oL_Dp h, ← oL_fD h, oL_mul h.fD h.Dp, ← oL_sub LT.one (h.fD.mul h.Dp)]; rfl

/-- **The relations of the joint construction** in the ring. -/
theorem grel (h : LF K W0 X J) (hg : J.ValidGap K W0 X)
    (hkd : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)
    (hqd : (QprimeKer K X).mul (Dker0 (fineX K.b X)) = (Dker0 X).mul (M3.Joint.restrZ K.b))
    (hr : ∀ (n : Fin 3) (y y' : Pt ℤ), Itilde0 K X J.So J.Go J.I n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0)
    (hdi : (Dker0 (fineX K.b X)).mul (Itilde0 K X J.So J.Go J.I) = (J.Itil K X).mul (Dker0 X)) :
    GRel (oL K.b .fineL .fineL (TKer.one : TKer N _ _)) (oL K.b .coarseL .coarseL TKer.one)
      (oL K.b .fineP .fineP TKer.one) (oL K.b .coarseP .coarseP TKer.one) (rF N K.b) (rC N K.b) (rF N K.b).st
      (rC N K.b).st (oL K.b .fineL .fineL (KfQ K W0 X)) (oL K.b .fineL .fineL (Kker W0.toLocalTerms (fineX K.b X)))
      (oL K.b .coarseL .fineL (QprimeKer K X)) (oL K.b .fineL .coarseL (QprimeKer K X).adj)
      (oL K.b .fineL .fineP (Dker0 (fineX K.b X))) (oL K.b .fineL .fineP (Dker0 (fineX K.b X))).st
      (oL K.b .coarseL .coarseP (Dker0 X)) (rZ N K.b).st (rZ N K.b) (oL K.b .fineP .fineP J.So)
      (oL K.b .fineL .fineL J.Go) (oL K.b .fineL .coarseL J.I) (oL K.b .fineL .coarseL (J.Itil K X))
      (oL K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I)) := by
  obtain ⟨⟨s1, -, -, -, s5, -⟩, ⟨-, -, -, -, -, o6, o7, o8⟩, -⟩ := hg
  exact
  { ff := rFF
    cc := rCC
    fc := rFC
    cf := rCF
    iFf := oL_one_r lt_iF
    fKQ := oL_one_l h.KQ
    KQf := oL_one_r h.KQ
    fQs := oL_one_l h.Q.adj
    fDf := oL_one_l h.Df
    Dff := by rw [st_oL h.Df]; exact oL_one_r h.Df.adj
    fIt := oL_one_l h.It
    fI := oL_one_l h.I
    gDc := oL_one_l h.Dc
    Qf := oL_one_r h.Q
    Dcq := oL_one_r h.Dc
    Dfp := oL_one_r h.Df
    pp := oL_one_l LT.one
    pI0 := oL_one_l h.I0
    Rp := by rw [rZ_st]; exact oL_one_r lt_restr
    RRs := rZZ
    qR := by rw [rZ_st]; exact oL_one_l lt_restr
    RS := by
      rw [rZ_st, oL_mul lt_restr h.So, restrZ_eq, em_adj_mul]
      refine (congrArg _ ?_).trans oL_zero
      funext n y x
      exact s1 n _ _ (Or.inl (coarse_iff.2 ⟨y, rfl⟩))
    SRs := by
      rw [rZ, oL_mul h.So lt_cz, mul_em]
      refine (congrArg _ ?_).trans oL_zero
      funext n x y
      exact s1 n _ _ (Or.inr (coarse_iff.2 ⟨y, rfl⟩))
    pS := oL_one_l h.So
    Sp := oL_one_r h.So
    SL := by
      rw [← oL_fDs h, ← oL_fD h, oL_mul h.fD.adj h.fD, oL_mul h.So (h.fD.adj.mul h.fD), ← oL_int]
      exact congrArg _ s5
    kq := by rw [oL_mul h.Q.adj h.Q, ← oL_add h.Kf (h.Q.adj.mul h.Q)]; rfl
    kfd := by rw [oL_mul h.Kf h.Df, hkd, oL_zero]
    qd := by rw [oL_mul h.Q h.Df, hqd, rZ_st, oL_mul h.Dc lt_restr]
    PiGo := by rw [← oL_Pi h, oL_mul h.Pi h.Go]; exact congrArg _ o6
    GoPi := by rw [← oL_Pi h, oL_mul h.Go h.Pi]; exact congrArg _ o7
    GoK := by
      rw [← oL_Pi h, oL_mul h.KQ h.Pi, oL_mul h.Pi (h.KQ.mul h.Pi), oL_mul h.Go (h.Pi.mul (h.KQ.mul h.Pi))]
      exact congrArg _ o8
    it := by
      rw [← oL_Pi h, ← oL_sub LT.one h.Pi, oL_mul (LT.one.sub h.Pi) h.I, oL_mul h.Go h.Q.adj,
        ← oL_add (h.Go.mul h.Q.adj) ((LT.one.sub h.Pi).mul h.I)]
      rfl
    ri := by
      rw [rZ_st, oL_mul lt_restr h.I0, restrZ_eq, em_adj_mul]
      refine congrArg _ ?_
      funext n y y'
      exact hr n y y'
    di := by rw [oL_mul h.Df h.I0, oL_mul h.It h.Dc, hdi] }

end YMFlow.M3.Proofs.Generator
