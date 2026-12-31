module

public import YMFlow.M3.Proofs.Compare.Vec
public import YMFlow.M3.Proofs.Compare.Dcov
public import YMFlow.Lib.Resolvent.RX3

/-!
# l.compare: `𝒢∘Q'* = ΠĨ` and the fine rows of `𝒢∘𝒦`

From `Ĩ = 𝒢∘Q'* + (I - Π)𝓘` and x.joint (7) `(I - Π)Ĩ = (I - Π)𝓘`: `𝒢∘Q'* = ΠĨ`. With `𝒦 = jblock(𝒦_f + Q'*Q', -Q'*, -Q', I)`
(x.joint (1)) the product of `𝒢∘` (on the fine links) and `𝒦` over the slots is `Π - ΠĨ` (`mm_go_kj`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

theorem sm_mm (hb : 0 < b) {A B : Mx N} (hA : ED b A) (hB : ED b B) (x z : JSlot N) : Sm fun y => A x y * B y z :=
  Sm.of_le (nn_ed hb hA hB x z) fun _ => n3_mul_le _ _

/-- **`𝒢∘Q'* = ΠĨ`**. -/
theorem goQ {ε : ℝ} (K : Construction N ε) (X : Lie N) {So : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)}
    (hI : (TKer.one - PiCirc K X So).mul (Itilde K X So Go I) = (TKer.one - PiCirc K X So).mul I)
    (eIt : ED K.b (emb jf jc (Itilde K X So Go I))) (eP : ED K.b (emb jf jf (PiCirc K X So))) :
    Go.mul (QprimeKer K X).adj = (PiCirc K X So).mul (Itilde K X So Go I) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set It := Itilde K X So Go I
  set P := PiCirc K X So
  have e1 : (TKer.one - P).mul It = It - P.mul It := by
    rw [YMFlow.Lib.Resolvent.sub_mul_of _ _ _ (mulSummable_ed hb jf_inj jf_inj jc_inj (ed_one K.b) eIt) (mulSummable_ed hb jf_inj jf_inj jc_inj eP eIt),
      YMFlow.Lib.Resolvent.one_mul']
  have e2 : It = Go.mul (QprimeKer K X).adj + (TKer.one - P).mul I := rfl
  rw [← hI, e1] at e2
  have e3 := sub_eq_zero.mpr e2
  rw [← sub_eq_zero, show Go.mul (QprimeKer K X).adj - P.mul It =
    -(It - (Go.mul (QprimeKer K X).adj + (It - P.mul It))) by abel, e3, neg_zero]

theorem tl_neg {S S' : Type} (F : TKer N S S') (p : S × LieIdx N) (q : S' × LieIdx N) :
    tl (-F).lab p q = -tl F.lab p q := by
  funext n
  rfl

theorem emb_neg {S S' : Type} {j : S → JSite} {j' : S' → JSite} (F : TKer N S S') (x y : JSlot N) :
    emb j j' (-F) x y = -emb j j' F x y := by
  unfold emb kSlots
  split_ifs
  · exact tl_neg F _ _
  · exact neg_zero.symm

/-- The fine rows of a block kernel over the slots. -/
theorem emb_jblock_f (A B C D : TKer N (Link ℤ) (Link ℤ)) (e : Link ℤ) (α : LieIdx N) (z : JSlot N) :
    emb (Sum.inl : JLink → JSite) Sum.inl (TKer.jblock A B C D) (jf e, α) z =
      emb jf jf A (jf e, α) z + emb jf jc B (jf e, α) z := by
  obtain ⟨z1, β⟩ := z
  rcases z1 with (e' | e') | p
  · rw [emb_at Sum.inl_injective Sum.inl_injective (TKer.jblock A B C D) (Sum.inl e) α (Sum.inl e') β,
      emb_at jf_inj jf_inj A e α e' β, emb_off_r B _ (fun ⟨s, hs⟩ => by cases hs), add_zero]
    rfl
  · rw [emb_at Sum.inl_injective Sum.inl_injective (TKer.jblock A B C D) (Sum.inl e) α (Sum.inr e') β,
      emb_at jf_inj jc_inj B e α e' β, emb_off_r A _ (fun ⟨s, hs⟩ => by cases hs), zero_add]
    rfl
  · rw [emb_off_r _ _ (fun ⟨s, hs⟩ => by cases hs), emb_off_r A _ (fun ⟨s, hs⟩ => by cases hs),
      emb_off_r B _ (fun ⟨s, hs⟩ => by cases hs), add_zero]

/-- **The product of `𝒢∘` with the fine rows of `𝒦`.** -/
theorem mm_go_kj (hb : 0 < b) {Go Kf Q : TKer N (Link ℤ) (Link ℤ)} {Kj : TKer N JLink JLink}
    (hKj : Kj = TKer.jblock Kf (-Q.adj) (-Q) TKer.one) (eG : ED b (emb jf jf Go)) (eKf : ED b (emb jf jf Kf))
    (eQ : ED b (emb jf jc Q.adj)) :
    mm (emb jf jf Go) (emb (Sum.inl : JLink → JSite) Sum.inl Kj) =
      fun x z => mm (emb jf jf Go) (emb jf jf Kf) x z - mm (emb jf jf Go) (emb jf jc Q.adj) x z := by
  funext x z
  unfold mm
  rw [← Summable.tsum_sub (sm_mm hb eG eKf x z).summable (sm_mm hb eG eQ x z).summable]
  refine tsum_congr fun y => ?_
  by_cases hy : ∃ e, jf e = y.1
  · obtain ⟨e, he⟩ := hy
    obtain ⟨y1, α⟩ := y
    simp only at he
    subst he
    rw [hKj, emb_jblock_f, emb_neg]
    ring
  · rw [emb_off_r _ _ hy, zero_mul, zero_mul, zero_mul, sub_zero]

end YMFlow.M3.Proofs.Compare
