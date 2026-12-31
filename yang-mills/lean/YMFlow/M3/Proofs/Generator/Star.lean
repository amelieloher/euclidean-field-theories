module

public import YMFlow.M3.Proofs.Generator.Ker
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.generator, helper: the adjoint in the ring; the kernels of embeddings

`Om.st` is the transpose; `em f` is the kernel of the embedding of the labels `f` (the blocks of the joint links, the
coarse points in the fine points), its adjoint is the restriction.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

section St

variable {α : Type} {w : α → ℝ}

/-- The transpose. -/
def Om.st (x : Om w) : Om w := ⟨tp x.l, tp x.g, ⟨x.hl.2, x.hl.1⟩, by
  obtain ⟨m, C, hC, h1⟩ := x.hg
  exact ⟨m, C, hC, fun p q => by rw [mul_comm (_ ^ m)]; exact h1 q p⟩⟩

theorem mm_tp {α β γ : Type} (A : α → β → T3) (B : β → γ → T3) : tp (mm A B) = mm (tp B) (tp A) := by
  funext a c; exact tsum_congr fun b => mul_comm _ _

variable [hw : Fact (IsWt w)]

theorem Om.st_mul (x y : Om w) : (x * y).st = y.st * x.st := by
  refine Om.ext' (mm_tp _ _) ?_
  funext a c
  show mm x.l y.g c a + mm x.g y.l c a = mm (tp y.l) (tp x.g) a c + mm (tp y.g) (tp x.l) a c
  rw [← mm_tp, ← mm_tp, add_comm]; rfl

theorem Om.st_add (x y : Om w) : (x + y).st = x.st + y.st := rfl

omit hw in
theorem Om.st_neg (x : Om w) : (-x).st = -x.st := rfl

theorem Om.st_zero : (0 : Om w).st = 0 := rfl

theorem Om.st_sub [DecidableEq α] (x y : Om w) : (x - y).st = x.st - y.st := by
  rw [sub_eq_add_neg, Om.st_add, Om.st_neg, sub_eq_add_neg]

end St

variable {N b : ℕ}

section Adj

variable [hb : Fact (1 ≤ b)] {κ κ' : JSpace}

theorem st_oL {F : TKer N κ.Ty κ'.Ty} (h : LT b κ κ' F) : (oL b κ κ' F).st = oL b κ' κ F.adj := by
  refine Om.ext' ?_ ?_
  · rw [oL_l h.adj, adj_lab]
    show tp (oL b κ κ' F).l = _
    rw [oL_l h]; exact bl_tp _
  · rw [oL_g h.adj]
    show tp (oL b κ κ' F).g = _
    rw [oL_g h]; rfl

theorem st_oG {F : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' F) : (oG b κ κ' F).st = oG b κ' κ F.adj := by
  refine Om.ext' ?_ ?_
  · rw [oG_l h.adj]
    show tp (oG b κ κ' F).l = _
    rw [oG_l h]; rfl
  · rw [oG_g h.adj, adj_lab]
    show tp (oG b κ κ' F).g = _
    rw [oG_g h]; exact bl_tp _

theorem mul_adj_lg {κ'' : JSpace} {F : TKer N κ.Ty κ'.Ty} {G : TKer N κ'.Ty κ''.Ty} (hF : LT b κ κ' F)
    (hG : GT b κ' κ'' G) : (F.mul G).adj = G.adj.mul F.adj := by
  refine YMFlow.Lib.Resolvent.ext_lab ?_
  rw [adj_lab, (nn_lg hF hG).mul_lab, (nn_gl hG.adj hF.adj).mul_lab, mm_tp]; rfl

end Adj

/-! ## Embeddings of labels -/

section Em

variable {S S' S'' : Type}

open Classical in
/-- The kernel of an embedding of labels. -/
def em (f : S' → S) : TKer N S S' := fun n s s' => if n = 0 ∧ s = f s' then 1 else 0

theorem mul_zero_left (F : TKer N S S') (G : TKer N S' S'') (hF : ∀ n, n ≠ 0 → ∀ s s', F n s s' = 0) (n : Fin 3)
    (s : S) (s'' : S'') : F.mul G n s s'' = ∑' s', F 0 s s' * G n s' s'' := by
  have h1 : ∀ s', F 1 s s' = 0 := fun s' => hF 1 (by decide) _ _
  have h2 : ∀ s', F 2 s s' = 0 := fun s' => hF 2 (by decide) _ _
  unfold TKer.mul
  simp only [Fin.sum_univ_three, h1, h2, zero_mul, tsum_zero, ite_self, add_zero]
  fin_cases n <;> simp

theorem em_ne (f : S' → S) (n : Fin 3) (hn : n ≠ 0) (s : S) (s' : S') : (em f : TKer N S S') n s s' = 0 :=
  if_neg fun h => hn h.1

theorem mul_em (F : TKer N S S') (f : S'' → S') : F.mul (em f) = fun n s s' => F n s (f s') := by
  funext n s s'
  rw [YMFlow.Lib.Resolvent.mul_zero_right _ _ (em_ne f), tsum_eq_single (f s') fun r hr => by rw [em, if_neg fun h => hr h.2, mul_zero]]
  rw [em, if_pos ⟨rfl, rfl⟩, mul_one]

theorem em_adj_mul (f : S → S') (F : TKer N S' S'') : (em f).adj.mul F = fun n s s' => F n (f s) s' := by
  funext n s s'
  rw [mul_zero_left _ _ fun n hn s s' => by rw [TKer.adj, em_ne f n hn, Matrix.transpose_zero],
    tsum_eq_single (f s) fun r hr => by
      rw [TKer.adj, em, if_neg fun h => hr h.2, Matrix.transpose_zero, zero_mul]]
  rw [TKer.adj, em, if_pos ⟨rfl, rfl⟩, Matrix.transpose_one, one_mul]

theorem ll_em {dS : SiteData S} {dS' : SiteData S'} (f : S' → S) (hf : ∀ s, dS.pos (f s) = dS'.pos s) :
    LL (wS dS) (wS dS') (tl (em f : TKer N S S').lab) := by
  refine ll_of_dist (m := 0) fun k => ⟨3, by norm_num, fun p q => ?_⟩
  rw [pow_zero, mul_one]
  by_cases h : p.1 = f q.1
  · rw [h, hf, dd_self, one_pow, mul_one]
    refine (n3_le_of _ 1 fun n => ?_).trans (by norm_num)
    show |(em f : TKer N S S') n p.1 q.1 p.2 q.2| ≤ 1
    unfold em
    split_ifs
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · simp
  · have : tl (em f : TKer N S S').lab p q = 0 := T3.ext fun n => by
      show (em f : TKer N S S') n p.1 q.1 p.2 q.2 = 0
      rw [em, if_neg fun h' => h h'.2]; rfl
    rw [this, n3_zero, zero_mul]; norm_num

end Em

end YMFlow.M3.Proofs.Generator
