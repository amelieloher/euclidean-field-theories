module

public import YMFlow.M3.Proofs.Compare.Assoc
public import YMFlow.Lib.Resolvent.RX3

/-!
# l.compare: `𝒢∘(𝒦_f + Q'*Q') = Π`

From `IsGcirc` (`𝒢∘Π = 𝒢∘`, `𝒢∘𝒦∘ = Π`, `𝒦∘ = Π(𝒦_f + Q'*Q')Π`) and `(𝒦_f + Q'*Q')𝒟∘ = 0` (`kfq_fineD`):
`𝒢∘(𝒦_f + Q'*Q') = 𝒢∘(𝒦_f + Q'*Q')Π = 𝒢∘Π(𝒦_f + Q'*Q')Π = Π`. All kernels decay exponentially (B:408-424).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The fine links among the joint sites. -/
abbrev jf : Link ℤ → JSite := fun e => Sum.inl (Sum.inl e)

/-- The coarse links among the joint sites. -/
abbrev jc : Link ℤ → JSite := fun e => Sum.inl (Sum.inr e)

/-- The fine points among the joint sites. -/
abbrev jp : Pt ℤ → JSite := Sum.inr

theorem jf_inj : Function.Injective jf := Sum.inl_injective.comp Sum.inl_injective

theorem jc_inj : Function.Injective jc := Sum.inl_injective.comp Sum.inr_injective

theorem jp_inj : Function.Injective jp := Sum.inr_injective

theorem ed_one (b : ℕ) : ED b (emb (N := N) jf jf TKer.one) := by
  classical
  refine ed_emb jf_inj jf_inj (fun _ => rfl) (fun _ => rfl) (dS := fineLinkSites b) (dS' := fineLinkSites b)
    ⟨1, one_pos, 1, zero_le_one, 0, fun p q => ?_⟩
  simp only [pow_zero, mul_one, one_mul]
  by_cases h : p.1 = q.1
  · rw [h, sub_self, YMFlow.Lib.Misc.enorm4_zero, neg_zero, Real.exp_zero]
    simp only [n3, tl, TKer.lab, TKer.one, T3.mk_apply, h]
    simp only [Fin.isValue, true_and, one_ne_zero, Fin.reduceEq, false_and, if_false, Matrix.zero_apply, abs_zero,
      add_zero, if_true, Matrix.one_apply]
    split_ifs <;> norm_num
  · have e : tl (TKer.one : TKer N (Link ℤ) (Link ℤ)).lab p q = 0 := by
      funext n
      simp [tl, TKer.lab, TKer.one, h]
    rw [e, n3_zero]; exact (Real.exp_pos _).le

theorem ed_fineD {ε : ℝ} (K : Construction N ε) (X : Lie N) : ED K.b (emb jf jp (fineD K.b X)) := by
  classical
  refine ed_emb jf_inj jp_inj (fun _ => rfl) (fun _ => rfl) ((bnd_Df K X).of_le fun p q => ?_)
  by_cases h : InCoarseZ K.b q.1
  · have e : tl (fineD (N := N) K.b X).lab p q = 0 := by
      funext n; simp [tl, TKer.lab, fineD, h]
    rw [e, n3_zero]; exact n3_nonneg _
  · have e : tl (fineD (N := N) K.b X).lab p q = tl (Dker0 (fineX K.b X)).lab p q := by
      funext n; simp [tl, TKer.lab, fineD, h]
    rw [e]

theorem ed_kfq {ε : ℝ} (K : Construction N ε) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (X : Lie N)
    (hKj : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-(QprimeKer K X).adj) (-(QprimeKer K X)) TKer.one) :
    ED K.b (emb jf jf (KfQ K W0 X)) := by
  obtain ⟨c, hc, C, hC, k, h⟩ := bnd_Kj K W0 X
  rw [hKj] at h
  exact ed_emb jf_inj jf_inj (fun _ => rfl) (fun _ => rfl) (dS := fineLinkSites K.b) (dS' := fineLinkSites K.b)
    ⟨c, hc, C, hC, k, fun p q => h (.inl p.1, p.2) (.inl q.1, q.2)⟩

/-- **`𝒢∘(𝒦_f + Q'*Q') = Π`**, and the decay of the kernels. -/
theorem go_kfq {ε : ℝ} {K : Construction N ε} {c₀ : ℝ} {Cj₀ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {X : Lie N}
    {So : TKer N (Pt ℤ) (Pt ℤ)} {Go : TKer N (Link ℤ) (Link ℤ)} (hS : IsGappedLapInv K X So)
    (hG : IsGcirc K W0 X So Go) (hK : ED K.b (emb jf jf (KfQ K W0 X)))
    (hKD : (KfQ K W0 X).mul (fineD K.b X) = 0) :
    Go.mul (KfQ K W0 X) = PiCirc K X So ∧ ED K.b (emb jf jf Go) ∧ ED K.b (emb jf jf (PiCirc K X So)) ∧
      ED K.b (emb jp jf (DcircPlus K X So)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨-, hGd, -, -, -, -, eGP, eGKc⟩ := hG
  have eG : ED K.b (emb jf jf Go) := ed_emb jf_inj jf_inj (fun _ => rfl) (fun _ => rfl) (bnd_expDecay hGd)
  have eS : ED K.b (emb jp jp So) := ed_emb jp_inj jp_inj (fun _ => rfl) (fun _ => rfl) (bnd_expDecay hS.2.1)
  have eD := ed_fineD K X
  have eDp : ED K.b (emb jp jf (DcircPlus K X So)) := (emb_mul_ed hb jp_inj jp_inj jf_inj eS
    (ed_emb_adj jf_inj jp_inj eD)).2
  have eDDp := (emb_mul_ed hb jf_inj jp_inj jf_inj eD eDp).2
  have eP : ED K.b (emb jf jf (PiCirc K X So)) := ed_emb_sub jf_inj jf_inj (ed_one K.b) eDDp
  have eGK := (emb_mul_ed hb jf_inj jf_inj jf_inj eG hK).2
  have eKP := (emb_mul_ed hb jf_inj jf_inj jf_inj hK eP).2
  have z : (Go.mul (KfQ K W0 X)).mul ((fineD K.b X).mul (DcircPlus K X So)) = 0 := by
    rw [← assoc_ed hb jf_inj jf_inj jp_inj jf_inj eGK eD eDp, assoc_ed hb jf_inj jf_inj jf_inj jp_inj eG hK eD, hKD,
      Lib.Resolvent.mul_zero']
    funext n s s'
    simp [TKer.mul]
  have h1 : (Go.mul (KfQ K W0 X)).mul (PiCirc K X So) = Go.mul (KfQ K W0 X) := by
    unfold PiCirc
    rw [YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (mulSummable_ed hb jf_inj jf_inj jf_inj eGK (ed_one K.b))
      (mulSummable_ed hb jf_inj jf_inj jf_inj eGK eDDp), z, sub_zero, YMFlow.Lib.Resolvent.mul_one']
  refine ⟨?_, eG, eP, eDp⟩
  rw [← h1, assoc_ed hb jf_inj jf_inj jf_inj jf_inj eG hK eP, ← eGP,
    assoc_ed hb jf_inj jf_inj jf_inj jf_inj eG eP eKP]
  exact eGKc

end YMFlow.M3.Proofs.Compare
