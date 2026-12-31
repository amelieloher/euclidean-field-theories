module

public import YMFlow.M3.Proofs.Generator.Emb

/-!
# l.generator, helper: the columns, the rows and the blocks of the joint links in the ring
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {N b : ℕ} {S S' S'' : Type}

theorem em_mul_at (f : S' → S) (hf : Function.Injective f) (F : TKer N S' S'') (n : Fin 3) (r : S') (s : S'') :
    (em f).mul F n (f r) s = F n r s := by
  rw [mul_zero_left _ _ (em_ne f), tsum_eq_single r fun r' hr => by
    rw [em, if_neg fun h => hr (hf h.2).symm, zero_mul], em, if_pos ⟨rfl, rfl⟩, one_mul]

theorem em_mul_off (f : S' → S) (F : TKer N S' S'') (n : Fin 3) {s : S} (h : ∀ r, s ≠ f r) (s' : S'') :
    (em f).mul F n s s' = 0 := by
  rw [mul_zero_left _ _ (em_ne f)]
  exact (tsum_congr fun r => by rw [em, if_neg fun h' => h r h'.2, zero_mul]).trans tsum_zero

theorem mul_em_adj_at (f : S' → S) (hf : Function.Injective f) (F : TKer N S'' S') (n : Fin 3) (r : S') (s : S'') :
    F.mul (em f).adj n s (f r) = F n s r := by
  rw [YMFlow.Lib.Resolvent.mul_zero_right _ _ fun n hn s s' => by rw [em_adj_apply, if_neg fun h => hn h.1],
    tsum_eq_single r fun r' hr => by rw [em_adj_apply, if_neg fun h => hr (hf h.2).symm, mul_zero],
    em_adj_apply, if_pos ⟨rfl, rfl⟩, mul_one]

theorem mul_em_adj_off (f : S' → S) (F : TKer N S'' S') (n : Fin 3) {s : S} (h : ∀ r, s ≠ f r) (s' : S'') :
    F.mul (em f).adj n s' s = 0 := by
  rw [YMFlow.Lib.Resolvent.mul_zero_right _ _ fun n hn s s' => by rw [em_adj_apply, if_neg fun h => hn h.1]]
  exact (tsum_congr fun r => by rw [em_adj_apply, if_neg fun h' => h r h'.2, mul_zero]).trans tsum_zero

/-- The embedding of the fine links. -/
def iFk (N : ℕ) : TKer N JLink (Link ℤ) := em Sum.inl

/-- The embedding of the coarse links. -/
def iCk (N : ℕ) : TKer N JLink (Link ℤ) := em Sum.inr

theorem jcol_eq (A B : TKer N (Link ℤ) S) : TKer.jcol A B = (iFk N).mul A + (iCk N).mul B := by
  funext n s s'
  show _ = (iFk N).mul A n s s' + (iCk N).mul B n s s'
  rcases s with e | e
  · rw [iFk, iCk, em_mul_at _ Sum.inl_injective, em_mul_off _ _ _ (fun r => Sum.inl_ne_inr), add_zero]; rfl
  · rw [iFk, iCk, em_mul_at _ Sum.inr_injective, em_mul_off _ _ _ (fun r => Sum.inr_ne_inl), zero_add]; rfl

theorem jrow_eq (A B : TKer N S (Link ℤ)) : TKer.jrow A B = A.mul (iFk N).adj + B.mul (iCk N).adj := by
  funext n s s'
  show _ = A.mul (iFk N).adj n s s' + B.mul (iCk N).adj n s s'
  rcases s' with e | e
  · rw [iFk, iCk, mul_em_adj_at _ Sum.inl_injective, mul_em_adj_off _ _ _ (fun r => Sum.inl_ne_inr), add_zero]; rfl
  · rw [iFk, iCk, mul_em_adj_at _ Sum.inr_injective, mul_em_adj_off _ _ _ (fun r => Sum.inr_ne_inl), zero_add]; rfl

theorem jblock_eq (A B C D : TKer N (Link ℤ) (Link ℤ)) : TKer.jblock A B C D =
    TKer.jrow (TKer.jcol A C) (TKer.jcol B D) := by
  funext n s s'
  rcases s with e | e <;> rcases s' with e' | e' <;> rfl

section Ring

variable [hb : Fact (1 ≤ b)]

omit hb in
theorem lt_iF : LT b .joint .fineL (iFk N) := ll_em _ fun _ => rfl

omit hb in
theorem lt_iC : LT b .joint .coarseL (iCk N) := ll_em _ fun _ => rfl

/-- The embedding of the fine links in the ring. -/
def rF (N b : ℕ) [Fact (1 ≤ b)] : Om (wL N b) := oL b .joint .fineL (iFk N)

/-- The embedding of the coarse links in the ring. -/
def rC (N b : ℕ) [Fact (1 ≤ b)] : Om (wL N b) := oL b .joint .coarseL (iCk N)

theorem rF_st : (rF N b).st = oL b .fineL .joint (iFk N).adj := st_oL lt_iF

theorem rC_st : (rC N b).st = oL b .coarseL .joint (iCk N).adj := st_oL lt_iC

variable {κ : JSpace}

theorem lt_jcol {A : TKer N JSpace.fineL.Ty κ.Ty} {B : TKer N JSpace.coarseL.Ty κ.Ty} (hA : LT b .fineL κ A)
    (hB : LT b .coarseL κ B) : LT b .joint κ (TKer.jcol A B) := by
  rw [jcol_eq]; exact (lt_iF.mul hA).add (lt_iC.mul hB)

theorem lt_jrow {A : TKer N κ.Ty JSpace.fineL.Ty} {B : TKer N κ.Ty JSpace.coarseL.Ty} (hA : LT b κ .fineL A)
    (hB : LT b κ .coarseL B) : LT b κ .joint (TKer.jrow A B) := by
  rw [jrow_eq]; exact (hA.mul lt_iF.adj).add (hB.mul lt_iC.adj)

theorem gt_jrow {A : TKer N κ.Ty JSpace.fineL.Ty} {B : TKer N κ.Ty JSpace.coarseL.Ty} (hA : GT b κ .fineL A)
    (hB : GT b κ .coarseL B) : GT b κ .joint (TKer.jrow A B) := by
  rw [jrow_eq]; exact (hA.mul_lt lt_iF.adj).add (hB.mul_lt lt_iC.adj)

theorem oL_jcol {A : TKer N JSpace.fineL.Ty κ.Ty} {B : TKer N JSpace.coarseL.Ty κ.Ty} (hA : LT b .fineL κ A)
    (hB : LT b .coarseL κ B) : oL b .joint κ (TKer.jcol A B) = rF N b * oL b .fineL κ A + rC N b * oL b .coarseL κ B := by
  rw [jcol_eq, oL_add (lt_iF.mul hA) (lt_iC.mul hB), ← oL_mul lt_iF hA, ← oL_mul lt_iC hB]; rfl

theorem oL_jrow {A : TKer N κ.Ty JSpace.fineL.Ty} {B : TKer N κ.Ty JSpace.coarseL.Ty} (hA : LT b κ .fineL A)
    (hB : LT b κ .coarseL B) :
    oL b κ .joint (TKer.jrow A B) = oL b κ .fineL A * (rF N b).st + oL b κ .coarseL B * (rC N b).st := by
  rw [jrow_eq, oL_add (hA.mul lt_iF.adj) (hB.mul lt_iC.adj), ← oL_mul hA lt_iF.adj, ← oL_mul hB lt_iC.adj,
    rF_st, rC_st]

theorem oG_jrow {A : TKer N κ.Ty JSpace.fineL.Ty} {B : TKer N κ.Ty JSpace.coarseL.Ty} (hA : GT b κ .fineL A)
    (hB : GT b κ .coarseL B) :
    oG b κ .joint (TKer.jrow A B) = oG b κ .fineL A * (rF N b).st + oG b κ .coarseL B * (rC N b).st := by
  rw [jrow_eq, oG_add (hA.mul_lt lt_iF.adj) (hB.mul_lt lt_iC.adj), ← oGL_mul hA lt_iF.adj, ← oGL_mul hB lt_iC.adj,
    rF_st, rC_st]

theorem lt_jblock {A B C D : TKer N (Link ℤ) (Link ℤ)} (hA : LT b .fineL .fineL A) (hB : LT b .fineL .coarseL B)
    (hC : LT b .coarseL .fineL C) (hD : LT b .coarseL .coarseL D) : LT b .joint .joint (TKer.jblock A B C D) := by
  rw [jblock_eq]; exact lt_jrow (lt_jcol hA hC) (lt_jcol hB hD)

theorem oL_jblock {A B C D : TKer N (Link ℤ) (Link ℤ)} (hA : LT b .fineL .fineL A) (hB : LT b .fineL .coarseL B)
    (hC : LT b .coarseL .fineL C) (hD : LT b .coarseL .coarseL D) : oL b .joint .joint (TKer.jblock A B C D) =
      (rF N b * oL b .fineL .fineL A + rC N b * oL b .coarseL .fineL C) * (rF N b).st +
        (rF N b * oL b .fineL .coarseL B + rC N b * oL b .coarseL .coarseL D) * (rC N b).st := by
  rw [jblock_eq, oL_jrow (lt_jcol hA hC) (lt_jcol hB hD), oL_jcol hA hC, oL_jcol hB hD]

theorem em_adj_em_self {f : S' → S} [DecidableEq S'] (hf : Function.Injective f) :
    (em f : TKer N S S').adj.mul (em f) = TKer.one := by
  rw [em_adj_mul]
  funext n s s'
  unfold em TKer.one
  by_cases h : n = 0 ∧ s = s'
  · rw [if_pos h, if_pos ⟨h.1, congrArg f h.2⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, hf h'.2⟩]

theorem em_adj_em_ne {f : S' → S} {g : S'' → S} (h : ∀ r s, f r ≠ g s) : (em f : TKer N S S').adj.mul (em g) = 0 := by
  rw [em_adj_mul]
  funext n s s'
  exact if_neg fun h' => h _ _ h'.2

theorem rFF : (rF N b).st * rF N b = oL b .fineL .fineL TKer.one := by
  rw [rF_st, rF, oL_mul lt_iF.adj lt_iF]; exact congrArg _ (em_adj_em_self Sum.inl_injective)

theorem rCC : (rC N b).st * rC N b = oL b .coarseL .coarseL TKer.one := by
  rw [rC_st, rC, oL_mul lt_iC.adj lt_iC]; exact congrArg _ (em_adj_em_self Sum.inr_injective)

theorem rFC : (rF N b).st * rC N b = 0 := by
  rw [rF_st, rC, oL_mul lt_iF.adj lt_iC]
  exact (congrArg _ (em_adj_em_ne fun _ _ => Sum.inl_ne_inr)).trans oL_zero

theorem rCF : (rC N b).st * rF N b = 0 := by
  rw [rC_st, rF, oL_mul lt_iC.adj lt_iF]
  exact (congrArg _ (em_adj_em_ne fun _ _ => Sum.inr_ne_inl)).trans oL_zero

theorem r_one : rF N b * (rF N b).st + rC N b * (rC N b).st = oL b .joint .joint TKer.one := by
  rw [rF_st, rC_st, rF, rC, oL_mul lt_iF lt_iF.adj, oL_mul lt_iC lt_iC.adj,
    ← oL_add (lt_iF.mul lt_iF.adj) (lt_iC.mul lt_iC.adj)]
  exact congrArg _ one_joint.symm

/-! ## The restriction and the internal functions -/

theorem lt_cz : LT b .fineP .coarseP (em (coarseZ b) : TKer N (Pt ℤ) (Pt ℤ)) := ll_em _ fun y => by
  have h0 : (b : ℝ) ≠ 0 := by have := hb.1; positivity
  funext i
  simp only [JSpace.sites, finePtSites, ptSites, ptR, coarseZ, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The extension by zero of the functions on the coarse points, in the ring. -/
def rZ (N b : ℕ) [Fact (1 ≤ b)] : Om (wL N b) := oL b .fineP .coarseP (em (coarseZ b) : TKer N (Pt ℤ) (Pt ℤ))

theorem rZ_st : (rZ N b).st = oL b .coarseP .fineP (M3.Joint.restrZ b) := by
  rw [restrZ_eq]; exact st_oL lt_cz

theorem lt_restr : LT b .coarseP .fineP (M3.Joint.restrZ b : TKer N (Pt ℤ) (Pt ℤ)) := by
  rw [restrZ_eq]; exact lt_cz.adj

theorem lt_int : LT b .fineP .fineP (intOne b : TKer N (Pt ℤ) (Pt ℤ)) := by
  rw [intOne_eq hb.1]; exact LT.one.sub (lt_cz.mul lt_cz.adj)

theorem oL_int : oL b .fineP .fineP (intOne b : TKer N (Pt ℤ) (Pt ℤ)) =
    oL b .fineP .fineP TKer.one - rZ N b * (rZ N b).st := by
  rw [intOne_eq hb.1, oL_sub LT.one (lt_cz.mul lt_cz.adj), ← oL_mul lt_cz lt_cz.adj, rZ_st, restrZ_eq]; rfl

theorem rZZ : (rZ N b).st * rZ N b = oL b .coarseP .coarseP TKer.one := by
  rw [rZ_st, restrZ_eq, rZ, oL_mul lt_cz.adj lt_cz]; exact congrArg _ (em_adj_em_self (Lib.Misc.coarseZ_injective_Fluctuation _ hb.1))

end Ring

end YMFlow.M3.Proofs.Generator
