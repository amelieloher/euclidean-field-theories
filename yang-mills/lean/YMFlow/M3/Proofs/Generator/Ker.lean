module

public import YMFlow.M3.Proofs.Generator.Lab
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Resolvent.RX1

/-!
# l.generator, helper: the kernels as elements of the ring

`oL κ κ' F`, `oG κ κ' F`: a kernel from the labels of `κ'` to those of `κ` as a local element and as an element of
polynomial growth of the ring `Om`; products, sums, the identity.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N b : ℕ}

/-- The kernel is local. -/
def LT (b : ℕ) (κ κ' : JSpace) (F : TKer N κ.Ty κ'.Ty) : Prop := LL (wS (κ.sites b)) (wS (κ'.sites b)) (tl F.lab)

/-- The kernel has polynomial growth. -/
def GT (b : ℕ) (κ κ' : JSpace) (F : TKer N κ.Ty κ'.Ty) : Prop := GG (wS (κ.sites b)) (wS (κ'.sites b)) (tl F.lab)

theorem tl_smul {S S' : Type} (r : ℝ) (F : TKer N S S') : tl (r • F).lab = fun a b => r • tl F.lab a b := rfl

theorem lt_exp {X : Lie N} {κ κ' : JSpace} {F : TKer N κ.Ty κ'.Ty} (h : F.ExpDecay X (κ.sites b) (κ'.sites b)) :
    LT b κ κ' F := ll_of_rapid (YMFlow.Lib.Resolvent.rapid_of_exp h)

theorem gt_poly {κ κ' : JSpace} {F : TKer N κ.Ty κ'.Ty} (h : F.PolyGrowth (κ.sites b) (κ'.sites b)) : GT b κ κ' F :=
  gg_of_poly h

section Classes

variable [hb : Fact (1 ≤ b)] {κ κ' κ'' : JSpace}

theorem LT.gt {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) : GT b κ κ' F := LL.gg (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) h

omit hb in
theorem LT.adj {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) : LT b κ' κ F.adj := ⟨h.2, h.1⟩

omit hb in
theorem GT.adj {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) : GT b κ' κ F.adj := by
  obtain ⟨m, C, hC, h1⟩ := h
  exact ⟨m, C, hC, fun p q => by rw [mul_comm (_ ^ m)]; exact h1 q p⟩

theorem LT.add {F G : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) (h' : LT b κ κ' G) : LT b κ κ' (F + G) :=
  LL.add (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) h h'

theorem GT.add {F G : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) (h' : GT b κ κ' G) : GT b κ κ' (F + G) :=
  GG.add (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) h h'

omit hb in
theorem LT.smul {F : TKer N κ.Ty κ'.Ty} (r : ℝ) (h : LT b κ κ' F) : LT b κ κ' (r • F) := LL.smul r h

omit hb in
theorem GT.smul {F : TKer N κ.Ty κ'.Ty} (r : ℝ) (h : GT b κ κ' F) : GT b κ κ' (r • F) := GG.smul r h

omit hb in
theorem LT.neg {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) : LT b κ κ' (-F) := by
  rw [← neg_one_smul ℝ F]; exact h.smul _

omit hb in
theorem GT.neg {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) : GT b κ κ' (-F) := by
  rw [← neg_one_smul ℝ F]; exact h.smul _

theorem LT.sub {F G : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) (h' : LT b κ κ' G) : LT b κ κ' (F - G) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem GT.sub {F G : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) (h' : GT b κ κ' G) : GT b κ κ' (F - G) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem LT.one [DecidableEq κ.Ty] : LT b κ κ (TKer.one : TKer N κ.Ty κ.Ty) := by
  classical
  unfold LT
  rw [one_lab]; exact ll_one (YMFlow.Lib.Ward.isWt_sites hb.1 _)

theorem nn_lg {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : LT b κ κ' F) (hG : GT b κ' κ'' G) : NN F G :=
  fun p q => nn_vd_vg (YMFlow.Lib.Ward.isWt_sites hb.1 _) (hF.row (YMFlow.Lib.Ward.isWt_sites hb.1 _) p) (GG.col (YMFlow.Lib.Ward.isWt_sites hb.1 _) hG q)

theorem nn_gl {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : GT b κ κ' F) (hG : LT b κ' κ'' G) : NN F G :=
  fun p q => nn_vg_vd (YMFlow.Lib.Ward.isWt_sites hb.1 _) (GG.row (YMFlow.Lib.Ward.isWt_sites hb.1 _) hF p) (hG.col (YMFlow.Lib.Ward.isWt_sites hb.1 _) q)

theorem LT.mul {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : LT b κ κ' F) (hG : LT b κ' κ'' G) :
    LT b κ κ'' (F.mul G) := by
  unfold LT
  rw [(nn_lg hF hG.gt).mul_lab]; exact LL.mm_ll (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) hF hG

theorem LT.mul_gt {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : LT b κ κ' F) (hG : GT b κ' κ'' G) :
    GT b κ κ'' (F.mul G) := by
  unfold GT
  rw [(nn_lg hF hG).mul_lab]; exact LL.mm_gg (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) hF hG

theorem GT.mul_lt {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : GT b κ κ' F) (hG : LT b κ' κ'' G) :
    GT b κ κ'' (F.mul G) := by
  unfold GT
  rw [(nn_gl hF hG).mul_lab]; exact GG.mm_ll (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) (YMFlow.Lib.Ward.isWt_sites hb.1 _) hF hG

end Classes

/-! ## The elements of the ring -/

section Elements

open Classical in
/-- A local kernel in the ring. -/
def oL (b : ℕ) [Fact (1 ≤ b)] (κ κ' : JSpace) (F : TKer N κ.Ty κ'.Ty) : Om (wL N b) :=
  if h : LT b κ κ' F then ⟨bl κ κ' (tl F.lab), fun _ _ => 0, bl_ll h, gg_zero⟩ else 0

open Classical in
/-- A kernel of polynomial growth in the ring. -/
def oG (b : ℕ) [Fact (1 ≤ b)] (κ κ' : JSpace) (F : TKer N κ.Ty κ'.Ty) : Om (wL N b) :=
  if h : GT b κ κ' F then ⟨fun _ _ => 0, bl κ κ' (tl F.lab), ll_zero wt_lab.1, bl_gg h⟩ else 0

variable [hb : Fact (1 ≤ b)] {κ κ' κ'' : JSpace}

theorem oL_l {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) : (oL b κ κ' F).l = bl κ κ' (tl F.lab) := by
  rw [oL, dif_pos h]

theorem oL_g {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) : (oL b κ κ' F).g = fun _ _ => 0 := by rw [oL, dif_pos h]

theorem oG_g {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) : (oG b κ κ' F).g = bl κ κ' (tl F.lab) := by
  rw [oG, dif_pos h]

theorem oG_l {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) : (oG b κ κ' F).l = fun _ _ => 0 := by rw [oG, dif_pos h]

theorem bl_add (A B : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3) :
    bl κ κ' (fun p q => A p q + B p q) = fun p q => bl κ κ' A p q + bl κ κ' B p q := by
  refine (bl_eq (fun p q => ?_) (fun p q h => ?_) fun p q h => ?_).symm
  · rw [bl_same, bl_same]
  · rw [bl_l h, bl_l h, add_zero]
  · rw [bl_r h, bl_r h, add_zero]

theorem bl_smul (r : ℝ) (A : κ.Ty × LieIdx N → κ'.Ty × LieIdx N → T3) :
    bl κ κ' (fun p q => r • A p q) = fun p q => r • bl κ κ' A p q := by
  refine (bl_eq (fun p q => ?_) (fun p q h => ?_) fun p q h => ?_).symm
  · rw [bl_same]
  · rw [bl_l h, smul_zero]
  · rw [bl_r h, smul_zero]

theorem oG_inj {F G : TKer N κ.Ty κ'.Ty} (hF : GT b κ κ' F) (hG : GT b κ κ' G) (h : oG b κ κ' F = oG b κ κ' G) :
    F = G := YMFlow.Lib.Resolvent.ext_lab (bl_inj (by rw [← oG_g hF, h, oG_g hG]))

theorem oL_mul {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : LT b κ κ' F) (hG : LT b κ' κ'' G) :
    oL b κ κ' F * oL b κ' κ'' G = oL b κ κ'' (F.mul G) := by
  refine Om.ext' ?_ ?_
  · rw [Om.mul_l, oL_l hF, oL_l hG, mm_bl, oL_l (hF.mul hG), (nn_lg hF hG.gt).mul_lab]
  · rw [Om.mul_g, oL_l hF, oL_l hG, oL_g hF, oL_g hG, mm_zr, mm_zl, oL_g (hF.mul hG)]; simp

theorem oLG_mul {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : LT b κ κ' F) (hG : GT b κ' κ'' G) :
    oL b κ κ' F * oG b κ' κ'' G = oG b κ κ'' (F.mul G) := by
  refine Om.ext' ?_ ?_
  · rw [Om.mul_l, oG_l hG, mm_zr, oG_l (hF.mul_gt hG)]
  · rw [Om.mul_g, oL_l hF, oG_l hG, oL_g hF, oG_g hG, mm_bl, mm_zl, oG_g (hF.mul_gt hG), (nn_lg hF hG).mul_lab]; simp

theorem oGL_mul {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : GT b κ κ' F) (hG : LT b κ' κ'' G) :
    oG b κ κ' F * oL b κ' κ'' G = oG b κ κ'' (F.mul G) := by
  refine Om.ext' ?_ ?_
  · rw [Om.mul_l, oG_l hF, mm_zl, oG_l (hF.mul_lt hG)]
  · rw [Om.mul_g, oL_l hG, oG_l hF, oL_g hG, oG_g hF, mm_bl, mm_zl, oG_g (hF.mul_lt hG), (nn_gl hF hG).mul_lab]; simp

theorem oL_add {F G : TKer N κ.Ty κ'.Ty} (hF : LT b κ κ' F) (hG : LT b κ κ' G) :
    oL b κ κ' (F + G) = oL b κ κ' F + oL b κ κ' G := by
  refine Om.ext' ?_ ?_
  · rw [oL_l (hF.add hG), Lib.Resolvent.tl_add, bl_add]; funext p q; rw [Om.add_l, oL_l hF, oL_l hG]
  · funext p q; rw [Om.add_g, oL_g hF, oL_g hG, oL_g (hF.add hG)]; exact (add_zero 0).symm

theorem oG_add {F G : TKer N κ.Ty κ'.Ty} (hF : GT b κ κ' F) (hG : GT b κ κ' G) :
    oG b κ κ' (F + G) = oG b κ κ' F + oG b κ κ' G := by
  refine Om.ext' ?_ ?_
  · funext p q; rw [Om.add_l, oG_l hF, oG_l hG, oG_l (hF.add hG)]; exact (add_zero 0).symm
  · rw [oG_g (hF.add hG), Lib.Resolvent.tl_add, bl_add]; funext p q; rw [Om.add_g, oG_g hF, oG_g hG]

theorem oL_neg {F : TKer N κ.Ty κ'.Ty} (hF : LT b κ κ' F) : oL b κ κ' (-F) = -oL b κ κ' F := by
  refine Om.ext' ?_ ?_
  · rw [oL_l hF.neg, ← neg_one_smul ℝ F, tl_smul, bl_smul]; funext p q; rw [Om.neg_l, oL_l hF]
  · funext p q; rw [Om.neg_g, oL_g hF, oL_g hF.neg]; exact (smul_zero _).symm

theorem oG_neg {F : TKer N κ.Ty κ'.Ty} (hF : GT b κ κ' F) : oG b κ κ' (-F) = -oG b κ κ' F := by
  refine Om.ext' ?_ ?_
  · funext p q; rw [Om.neg_l, oG_l hF, oG_l hF.neg]; exact (smul_zero _).symm
  · rw [oG_g hF.neg, ← neg_one_smul ℝ F, tl_smul, bl_smul]; funext p q; rw [Om.neg_g, oG_g hF]

theorem oL_sub {F G : TKer N κ.Ty κ'.Ty} (hF : LT b κ κ' F) (hG : LT b κ κ' G) :
    oL b κ κ' (F - G) = oL b κ κ' F - oL b κ κ' G := by
  rw [sub_eq_add_neg, oL_add hF hG.neg, oL_neg hG, ← sub_eq_add_neg]

theorem oG_sub {F G : TKer N κ.Ty κ'.Ty} (hF : GT b κ κ' F) (hG : GT b κ κ' G) :
    oG b κ κ' (F - G) = oG b κ κ' F - oG b κ κ' G := by
  rw [sub_eq_add_neg, oG_add hF hG.neg, oG_neg hG, ← sub_eq_add_neg]

end Elements

end YMFlow.M3.Proofs.Generator
