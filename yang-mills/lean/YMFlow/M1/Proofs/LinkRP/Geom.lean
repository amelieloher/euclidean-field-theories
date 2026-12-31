module

public import YMFlow.M1.Statements.Volume
import YMFlow.Lib.Misc.Misc04

/-!
# LinkRP: the reflection `R : t ↦ -1 - t` on points and links of the torus, and the three kinds of links
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open YMFlow

variable {L : ℕ+}

/-- The reflection of the points, `(Rx)_3 = -x_3 - 1`. -/
def Rpt (x : Pt (Torus L)) : Pt (Torus L) := fun k => if k = 3 then -x 3 - 1 else x k

/-- The image link under `R`, as a positively oriented link (the first component of `applyLink`). -/
def sig (e : Link (Torus L)) : Link (Torus L) :=
  if e.2 = 3 then (Rpt e.1 - unit 3, 3) else (Rpt e.1, e.2)

theorem reflT_perm (i : Dir) : (YMFlow.LinkRP.reflT L).perm i = i := rfl

theorem reflT_perm_symm (i : Dir) : (YMFlow.LinkRP.reflT L).perm.symm i = i := rfl

theorem reflT_flip (i : Dir) : (YMFlow.LinkRP.reflT L).flip i = decide (i = 3) := rfl

theorem reflT_shift : (YMFlow.LinkRP.reflT L).shift = Pi.single 3 (-1) := rfl

theorem apply_refl (x : Pt (Torus L)) : (YMFlow.LinkRP.reflT L).apply x = Rpt x := by
  funext k
  by_cases hk : k = 3
  · subst hk
    simp only [Sym.apply, Sym.sgn, reflT_flip, reflT_perm_symm, reflT_shift, Rpt]
    simp
    ring
  · simp [Sym.apply, Sym.sgn, reflT_flip, reflT_perm_symm, reflT_shift, Rpt, hk]

theorem applyLink_refl (e : Link (Torus L)) :
    (YMFlow.LinkRP.reflT L).applyLink e = (sig e, decide (e.2 ≠ 3)) := by
  by_cases hk : e.2 = 3
  · simp only [Sym.applyLink, reflT_perm, reflT_flip, hk, apply_refl, sig]
    simp
  · simp only [Sym.applyLink, reflT_perm, reflT_flip, hk, apply_refl, sig]
    simpa using hk

theorem pull_refl {G : Type} [Group G] (U : Link (Torus L) → G) (e : Link (Torus L)) :
    (YMFlow.LinkRP.reflT L).pull U e = if e.2 = 3 then (U (sig e))⁻¹ else U (sig e) := by
  by_cases hk : e.2 = 3 <;> simp [Sym.pull, applyLink_refl, hk]

theorem tgt_apply (e : Link (Torus L)) (k : Dir) :
    e.tgt k = e.1 k + if k = e.2 then 1 else 0 := by
  simp [Link.tgt, Lib.Misc.unit_apply_LinkRP]

theorem Rpt_apply_three (x : Pt (Torus L)) : Rpt x 3 = -x 3 - 1 := by simp [Rpt]

theorem Rpt_apply_ne (x : Pt (Torus L)) {k : Dir} (hk : k ≠ 3) : Rpt x k = x k := by simp [Rpt, hk]

theorem Rpt_Rpt (x : Pt (Torus L)) : Rpt (Rpt x) = x := by
  funext k
  by_cases hk : k = 3
  · subst hk; simp only [Rpt_apply_three]; ring
  · simp [Rpt_apply_ne _ hk]

theorem Rpt_add_unit_of_ne (x : Pt (Torus L)) {i : Dir} (hi : i ≠ 3) :
    Rpt (x + unit i) = Rpt x + unit i := by
  funext k
  by_cases hk : k = 3
  · subst hk
    simp [Rpt_apply_three, Lib.Misc.unit_apply_LinkRP, Ne.symm hi]
  · simp [Rpt_apply_ne _ hk]

theorem Rpt_add_unit_three (x : Pt (Torus L)) : Rpt (x + unit 3) = Rpt x - unit 3 := by
  funext k
  by_cases hk : k = 3
  · subst hk
    simp [Rpt_apply_three, Lib.Misc.unit_apply_LinkRP]
    ring
  · simp [Rpt_apply_ne _ hk, Lib.Misc.unit_apply_LinkRP, hk]

theorem sig_sig (e : Link (Torus L)) : sig (sig e) = e := by
  obtain ⟨x, i⟩ := e
  by_cases hi : i = 3
  · subst hi
    simp only [sig, if_true]
    refine Prod.ext ?_ rfl
    show Rpt (Rpt x - unit 3) - unit 3 = x
    funext k
    by_cases hk : k = 3
    · subst hk; simp [Rpt_apply_three, Lib.Misc.unit_apply_LinkRP]
    · simp [Rpt_apply_ne _ hk, Lib.Misc.unit_apply_LinkRP, hk]
  · simp [sig, hi, Rpt_Rpt]

/-- The links with both endpoints in `Λ_-`, the points with time in `{h, …, 2h-1}`. -/
def MinusLinks (L : ℕ+) (h : ℕ) : Set (Link (Torus L)) :=
  {e | h ≤ (e.1 3).val ∧ h ≤ (e.tgt 3).val}

theorem tgt3_of_three (e : Link (Torus L)) (he : e.2 = 3) : e.tgt 3 = e.1 3 + 1 := by
  simp [tgt_apply, he]

theorem tgt3_of_ne (e : Link (Torus L)) (he : e.2 ≠ 3) : e.tgt 3 = e.1 3 := by
  simp [tgt_apply, Ne.symm he]

theorem val_succ (z : ZMod (L : ℕ)) (hL : 1 < (L : ℕ)) :
    (z + 1).val = if z.val + 1 = (L : ℕ) then 0 else z.val + 1 := by
  have h1 : (1 : ZMod (L : ℕ)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hL]
  have h2 := ZMod.val_lt z
  rw [ZMod.val_add, h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem val_neg_sub_one (z : ZMod (L : ℕ)) : (-z - 1).val = (L : ℕ) - 1 - z.val := by
  have h2 := ZMod.val_lt z
  have hL : 0 < (L : ℕ) := L.pos
  have e : -z - 1 = (((L : ℕ) - 1 - z.val : ℕ) : ZMod (L : ℕ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp only [zero_sub]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

variable {h : ℕ}

theorem sig_P (hL : (L : ℕ) = 2 * h) (e : Link (Torus L)) (he : e ∈ YMFlow.LinkRP.PlusLinks L h) :
    sig e ∈ MinusLinks L h := by
  have hL1 : 1 < (L : ℕ) := by
    have := e.1 3 |>.val_lt
    omega
  obtain ⟨x, i⟩ := e
  have h3 := ZMod.val_lt (x 3)
  by_cases hi : i = 3
  · subst hi
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq] at he
    rw [tgt3_of_three _ rfl, val_succ _ hL1] at he
    have e1 : (sig ((x, (3 : Dir)) : Link (Torus L))).1 3 = -(x 3 + 1) - 1 := by
      simp [sig, Rpt_apply_three, Lib.Misc.unit_apply_LinkRP]; ring
    have e2 : (sig ((x, (3 : Dir)) : Link (Torus L))).tgt 3 = -x 3 - 1 := by
      rw [tgt3_of_three _ (by simp [sig])]; rw [e1]; ring
    simp only [MinusLinks, Set.mem_setOf_eq, e1, e2, val_neg_sub_one]
    rw [val_succ _ hL1]
    dsimp only at he ⊢
    split_ifs at he ⊢ <;> omega
  · simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq] at he
    rw [tgt3_of_ne _ hi] at he
    have e1 : (sig ((x, i) : Link (Torus L))).1 3 = -x 3 - 1 := by
      simp [sig, hi, Rpt_apply_three]
    have e2 : (sig ((x, i) : Link (Torus L))).tgt 3 = -x 3 - 1 := by
      rw [tgt3_of_ne _ (by simp [sig, hi]), e1]
    simp only [MinusLinks, Set.mem_setOf_eq, e1, e2, val_neg_sub_one]
    omega

theorem sig_M (hL : (L : ℕ) = 2 * h) (e : Link (Torus L)) (he : e ∈ MinusLinks L h) :
    sig e ∈ YMFlow.LinkRP.PlusLinks L h := by
  have hL1 : 1 < (L : ℕ) := by
    have := e.1 3 |>.val_lt
    omega
  obtain ⟨x, i⟩ := e
  have h3 := ZMod.val_lt (x 3)
  by_cases hi : i = 3
  · subst hi
    simp only [MinusLinks, Set.mem_setOf_eq] at he
    rw [tgt3_of_three _ rfl, val_succ _ hL1] at he
    have e1 : (sig ((x, (3 : Dir)) : Link (Torus L))).1 3 = -(x 3 + 1) - 1 := by
      simp [sig, Rpt_apply_three, Lib.Misc.unit_apply_LinkRP]; ring
    have e2 : (sig ((x, (3 : Dir)) : Link (Torus L))).tgt 3 = -x 3 - 1 := by
      rw [tgt3_of_three _ (by simp [sig])]; rw [e1]; ring
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq, e1, e2, val_neg_sub_one]
    rw [val_succ _ hL1]
    dsimp only at he ⊢
    split_ifs at he ⊢ <;> omega
  · simp only [MinusLinks, Set.mem_setOf_eq] at he
    rw [tgt3_of_ne _ hi] at he
    have e1 : (sig ((x, i) : Link (Torus L))).1 3 = -x 3 - 1 := by
      simp [sig, hi, Rpt_apply_three]
    have e2 : (sig ((x, i) : Link (Torus L))).tgt 3 = -x 3 - 1 := by
      rw [tgt3_of_ne _ (by simp [sig, hi]), e1]
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq, e1, e2, val_neg_sub_one]
    omega

end YMFlow.M1.LinkRP
