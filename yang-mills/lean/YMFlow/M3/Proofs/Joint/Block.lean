module

public import YMFlow.Lib.Resolvent.RX1

/-!
# x.joint, helper: kernels on the joint links in blocks

The joint links are `Link ℤ ⊕ Link ℤ` (fine, coarse). A product over the joint links is the sum of the products
over the fine and over the coarse links when both converge (`YMFlow.Lib.Resolvent.mul_jlink_apply`); the products of `jblock`, `jcol` and
`jrow` in terms of their blocks, the adjoints, and the identity in blocks.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

variable {N : ℕ} {S S'' : Type}

/-- Summability of a product over the joint links from the two parts. -/
theorem summable_jlink {F : TKer N S JLink} {G : TKer N JLink S''} {a b : Fin 3} {s : S} {s'' : S''}
    {α β : LieIdx N} (h1 : Summable fun e : Link ℤ => (F a s (.inl e) * G b (.inl e) s'') α β)
    (h2 : Summable fun e : Link ℤ => (F a s (.inr e) * G b (.inr e) s'') α β) :
    Summable fun e : JLink => (F a s e * G b e s'') α β :=
  Summable.sum (fun e : JLink => (F a s e * G b e s'') α β) h1 h2

theorem mulSummable_jrow_jcol {C D : TKer N S (Link ℤ)} {A B : TKer N (Link ℤ) S''} (h1 : C.MulSummable A)
    (h2 : D.MulSummable B) : (TKer.jrow C D).MulSummable (TKer.jcol A B) :=
  fun a b s s'' α β => summable_jlink (h1 a b s s'' α β) (h2 a b s s'' α β)

/-- **`(C, D)(A; B) = CA + DB`.** -/
theorem jrow_mul_jcol (C D : TKer N S (Link ℤ)) (A B : TKer N (Link ℤ) S'') (h1 : C.MulSummable A)
    (h2 : D.MulSummable B) : (TKer.jrow C D).mul (TKer.jcol A B) = C.mul A + D.mul B := by
  funext n s s''
  exact YMFlow.Lib.Resolvent.mul_jlink_apply (TKer.jrow C D) (TKer.jcol A B) n s s'' (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h1 · · s s'')
    (YMFlow.Lib.Resolvent.summable_mat_of_mulSummable h2 · · s s'')

/-- **`(A; B)(C, D)` is the block kernel `(AC, AD; BC, BD)`.** -/
theorem jcol_mul_jrow {S' : Type} (A B : TKer N (Link ℤ) S') (C D : TKer N S' (Link ℤ)) :
    (TKer.jcol A B).mul (TKer.jrow C D) = TKer.jblock (A.mul C) (A.mul D) (B.mul C) (B.mul D) := by
  funext n e e'
  rcases e with e | e <;> rcases e' with e' | e' <;> rfl

/-- `C(A, B) = (CA, CB)`. -/
theorem mul_jrow {S' : Type} (C : TKer N S S') (A B : TKer N S' (Link ℤ)) :
    C.mul (TKer.jrow A B) = TKer.jrow (C.mul A) (C.mul B) := by
  funext n s e
  rcases e with e | e <;> rfl

theorem mulSummable_jblock_jcol {a b c d : TKer N (Link ℤ) (Link ℤ)} {A B : TKer N (Link ℤ) S''}
    (ha : a.MulSummable A) (hb : b.MulSummable B) (hc : c.MulSummable A) (hd : d.MulSummable B) :
    (TKer.jblock a b c d).MulSummable (TKer.jcol A B) := by
  intro m m' e s'' α β
  rcases e with e | e
  · exact Summable.sum (fun e' : JLink => (TKer.jblock a b c d m (.inl e) e' * TKer.jcol A B m' e' s'') α β)
      (ha m m' e s'' α β) (hb m m' e s'' α β)
  · exact Summable.sum (fun e' : JLink => (TKer.jblock a b c d m (.inr e) e' * TKer.jcol A B m' e' s'') α β)
      (hc m m' e s'' α β) (hd m m' e s'' α β)

theorem jblock_add (a b c d a' b' c' d' : TKer N (Link ℤ) (Link ℤ)) :
    TKer.jblock a b c d + TKer.jblock a' b' c' d' = TKer.jblock (a + a') (b + b') (c + c') (d + d') := by
  funext n e e'
  rcases e with e | e <;> rcases e' with e' | e' <;> rfl

theorem jrow_add (C D C' D' : TKer N S (Link ℤ)) :
    TKer.jrow C D + TKer.jrow C' D' = TKer.jrow (C + C') (D + D') := by
  funext n s e
  rcases e with e | e <;> rfl

theorem jcol_adj (A B : TKer N (Link ℤ) S'') : (TKer.jcol A B).adj = TKer.jrow A.adj B.adj := by
  funext n s e
  rcases e with e | e <;> rfl

theorem jblock_adj (a b c d : TKer N (Link ℤ) (Link ℤ)) :
    (TKer.jblock a b c d).adj = TKer.jblock a.adj c.adj b.adj d.adj := by
  funext n e e'
  rcases e with e | e <;> rcases e' with e' | e' <;> rfl

/-- **The identity in blocks.** -/
theorem one_eq_jblock : (TKer.one : TKer N JLink JLink) = TKer.jblock TKer.one 0 0 TKer.one := by
  funext n e e'
  rcases e with e | e <;> rcases e' with e' | e' <;> simp [TKer.one, TKer.jblock]

end YMFlow.M3.Proofs.Joint
