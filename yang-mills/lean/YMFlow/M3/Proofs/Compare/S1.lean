module

public import YMFlow.M3.Proofs.Compare.Tv
public import YMFlow.M3.Proofs.Compare.Bcov

/-!
# l.compare, Step 1 (B:722): `𝒢∘𝒦β = Π(β - Ĩβ)` over the slots, and the kernels of the identity

With `𝒦 = jblock(𝒦_f + Q'*Q', -Q'*, -Q', I)` (x.joint (1)), `𝒢∘(𝒦_f + Q'*Q') = Π` (`go_kfq`) and `𝒢∘Q'* = ΠĨ` (`goQ`):
`𝒢∘(𝒦β)_f = Πβ_f - ΠĨβ_c` (`go_kj_av`). The covariance and the decay of `𝒟∘⁺` (the fine block of `𝒩₊`, x.joint (8)) and
of `Ĩ` (the fine block of `Ξ_c`, x.joint (7)).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀}

/-- The joint `𝒦` as a matrix over the slots decays exponentially. -/
theorem ed_Kj : ED K.b (emb (Sum.inl : JLink → JSite) Sum.inl (jointKker K W0 X)) :=
  ed_emb Sum.inl_injective Sum.inl_injective (fun _ => rfl) (fun _ => rfl) (bnd_Kj K W0 X)

/-- `Q'*` (the fine-coarse block of `𝒦`) decays exponentially. -/
theorem ed_Qa (hKj : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-(QprimeKer K X).adj) (-(QprimeKer K X)) TKer.one) :
    ED K.b (emb jf jc (QprimeKer K X).adj) := by
  obtain ⟨c, hc, C, hC, k, h⟩ := bnd_Kj K W0 X
  rw [hKj] at h
  refine ed_emb jf_inj jc_inj (fun _ => rfl) (fun _ => rfl) (dS := fineLinkSites K.b) (dS' := linkSites)
    ⟨c, hc, C, hC, k, fun p q => ?_⟩
  have h1 := h (.inl p.1, p.2) (.inr q.1, q.2)
  have e : tl (TKer.jblock (KfQ K W0 X) (-(QprimeKer K X).adj) (-(QprimeKer K X)) TKer.one).lab (.inl p.1, p.2)
      (.inr q.1, q.2) = -tl (QprimeKer K X).adj.lab p q := by
    funext n
    rfl
  rw [e, n3_neg] at h1
  exact h1

/-- `Ĩ` is the fine block of `Ξ_c`: its symmetries and decay. -/
theorem it_props {It : TKer N (Link ℤ) (Link ℤ)} (hP : (XiC It).PairSymm X (jointLinkSites K.b) linkSites)
    (hD : (XiC It).ExpDecay X (jointLinkSites K.b) linkSites) :
    It.CommMagnetic X (fineLinkSites K.b) linkSites ∧ It.CommColourX X ∧
      It.CommInversion (fineLinkSites K.b) linkSites ∧ It.ExpDecay X (fineLinkSites K.b) linkSites := by
  refine ⟨fun u hu n e f α β => hP.1 u hu n (.inl e) f α β, fun n e f => hP.2.1 n (.inl e) f,
    fun n e f => hP.2.2.1 n (.inl e) f, ?_⟩
  obtain ⟨C, c, hc, h⟩ := hD
  exact ⟨C, c, hc, fun j e f α β => h j (.inl e) f α β⟩

/-- `𝒟∘⁺` is the fine block of `𝒩₊`: it commutes with the magnetic translations and `ad_X`. -/
theorem cm_Dp {L : Pt ℤ → Prop} {Kj : TKer N JLink JLink} {D : TKer N JLink (Pt ℤ)} {Ig : TKer N (Pt ℤ) (Pt ℤ)}
    {G : TKer N JLink JLink} {So : TKer N (Pt ℤ) (Pt ℤ)} {Nc : TKer N (Pt ℤ) (Link ℤ)}
    (hP : IsPairS X L (jointLinkSites K.b) (finePtSites K.b) Kj D Ig G (TKer.jrow (DcircPlus K X So) Nc))
    (hL : ∀ u, L u) :
    (DcircPlus K X So).CommMagnetic X (finePtSites K.b) (fineLinkSites K.b) ∧ (DcircPlus K X So).CommColourX X :=
  ⟨fun u _ n x e α β => hP.2.2.2.2.2.1 u (hL u) n x (.inl e) α β, fun n x e => hP.2.2.2.2.2.2.1 n x (.inl e)⟩

variable {b : ℕ}

/-- **`𝒢∘(𝒦β)_f = Π(β - Ĩβ)`** on the fine links, for `β` of polynomial growth. -/
theorem go_kj_av {Go Kf Q P It : TKer N (Link ℤ) (Link ℤ)} {Kj : TKer N JLink JLink} (hb : 0 < b)
    (hKj : Kj = TKer.jblock Kf (-Q.adj) (-Q) TKer.one) (eG : ED b (emb jf jf Go)) (eKf : ED b (emb jf jf Kf))
    (eQ : ED b (emb jf jc Q.adj)) (eKj : ED b (emb (Sum.inl : JLink → JSite) Sum.inl Kj)) (eP : ED b (emb jf jf P))
    (eI : ED b (emb jf jc It)) (hGK : Go.mul Kf = P) (hGQ : Go.mul Q.adj = P.mul It) {β : Vx N} (gβ : Vg (wJ b) β) :
    av (emb jf jf Go) (av (emb Sum.inl Sum.inl Kj) β) =
      av (emb jf jf P) (fun x => β x - av (emb jf jc It) β x) := by
  have e1 := emb_mul_ed hb jf_inj jf_inj jf_inj eG eKf
  have e2 := emb_mul_ed hb jf_inj jf_inj jc_inj eG eQ
  have e3 := emb_mul_ed hb jf_inj jf_inj jc_inj eP eI
  rw [← av_mm hb eG eKj gβ, mm_go_kj hb hKj eG eKf eQ, av_msub hb (ED.mm hb eG eKf) (ED.mm hb eG eQ) gβ, e1.1, e2.1,
    hGK, hGQ, av_sub hb eP gβ (vg_av hb eI gβ), ← e3.1, av_mm hb eP eI gβ]

/-- `Π = I - 𝒟∘𝒟∘⁺` over the slots. -/
theorem pi_mm {So : TKer N (Pt ℤ) (Pt ℤ)} (hb : 0 < K.b) (eD : ED K.b (emb jf jp (fineD K.b X)))
    (eDp : ED K.b (emb jp jf (DcircPlus K X So))) :
    emb jf jf (PiCirc K X So) = fun x z => emb jf jf TKer.one x z - mm (emb jf jp (fineD K.b X)) (emb jp jf (DcircPlus K X So)) x z := by
  rw [(emb_mul_ed hb jf_inj jp_inj jf_inj eD eDp).1, emb_sub jf_inj jf_inj]
  rfl

/-- The identity on the fine links. -/
theorem av_one_f (w : Vx N) (x : JSlot N) (hx : ∃ e, jf e = x.1) : av (emb jf jf (TKer.one : TKer N (Link ℤ) (Link ℤ))) w x = w x := by
  classical
  obtain ⟨e, he⟩ := hx
  obtain ⟨x1, α⟩ := x
  simp only at he
  subst he
  unfold av
  rw [tsum_eq_single (jf e, α)]
  · rw [emb_at jf_inj jf_inj]
    have : tl (TKer.one : TKer N (Link ℤ) (Link ℤ)).lab (e, α) (e, α) = 1 := by
      funext n
      fin_cases n <;> simp [tl, TKer.lab, TKer.one] <;> rfl
    rw [this, one_mul]
  · intro y hy
    by_cases h : ∃ s, jf s = y.1
    · obtain ⟨s, hs⟩ := h
      obtain ⟨y1, γ⟩ := y
      simp only at hs
      subst hs
      rw [emb_at jf_inj jf_inj]
      have : tl (TKer.one : TKer N (Link ℤ) (Link ℤ)).lab (e, α) (s, γ) = 0 := by
        funext n
        by_cases hes : e = s
        · subst hes
          have hαγ : α ≠ γ := fun h' => hy (by rw [h'])
          fin_cases n <;> simp [tl, TKer.lab, TKer.one, hαγ]
        · fin_cases n <;> simp [tl, TKer.lab, TKer.one, hes]
      rw [this, zero_mul]
    · rw [emb_off_r _ _ h, zero_mul]


/-! ## The tadpole against `Ĩ` and the vector `𝔟(ℳ)` -/

section Tad

variable (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {G : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink}
variable (hG : G.CommMagnetic X (jointLinkSites K.b) (jointLinkSites K.b)) (hGc : G.CommColourX X)
  (hGp : G.PolyGrowth (jointLinkSites K.b) (jointLinkSites K.b)) (hN : Nk.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))
  (hNc : Nk.CommColourX X) (hNp : Nk.PolyGrowth (finePtSites K.b) (jointLinkSites K.b))
  (hGi : G.CommInversion (jointLinkSites K.b) (jointLinkSites K.b))
  (hNi : Nk.CommInversion (finePtSites K.b) (jointLinkSites K.b))

include hG hGc hGp hN hNc hNp hGi hNi in
/-- **`Ĩ*𝔭 = 0`** over the slots (`YMFlow.Lib.Ward.tadpole_joint_ker`). -/
theorem tadV_It {It : TKer N (Link ℤ) (Link ℤ)} (hF : It.CommMagnetic X (fineLinkSites K.b) linkSites)
    (hFc : It.CommColourX X) (hFi : It.CommInversion (fineLinkSites K.b) linkSites)
    (hFd : It.ExpDecay X (fineLinkSites K.b) linkSites) :
    av (tp (emb jf jc It)) (tadV K X W0 W1 H G Nk) = fun _ => 0 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have eI : ED K.b (emb jf jc It) := ed_emb jf_inj jc_inj (fun _ => rfl) (fun _ => rfl) (bnd_expDecay hFd)
  funext x
  obtain ⟨xs, β⟩ := x
  by_cases hx : ∃ f, jc f = xs
  swap
  · exact av_tp_off _ _ _ fun ⟨s, hs⟩ => hx ⟨s, hs⟩
  obtain ⟨f, rfl⟩ := hx
  have sm := sm_row hb eI.tp (vg_tadV (W0 := W0) (W1 := W1) (H := H) hG hGc hGp hN hNc hNp) (jc f, β)
  have e1 : av (tp (emb jf jc It)) (tadV K X W0 W1 H G Nk) (jc f, β) =
      ∑' q : Link ℤ × LieIdx N, T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (.inl q.1, q.2) n) *
        tl It.lab q (f, β) := by
    unfold av tp
    rw [tsum_img jf_inj fun y hy => by rw [emb_off_l _ hy, zero_mul]]
    refine tsum_congr fun q => ?_
    rw [emb_at jf_inj jc_inj, tadV_inl, mul_comm]
  have sm' : Sm fun q : Link ℤ × LieIdx N => T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab (.inl q.1, q.2) n) *
      tl It.lab q (f, β) := by
    have := sm.comp_injective (i := fun q : Link ℤ × LieIdx N => ((jf q.1, q.2) : JSlot N))
      (fun q q' h => Prod.ext (jf_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    refine this.congr fun q => congrArg n3 ?_
    simp only [tp]
    rw [emb_at jf_inj jc_inj, tadV_inl, mul_comm]
  rw [e1, ← (Sm.colours sm').2]
  exact tadpole_joint_ker K X W0 W1 H hG hGc hGp hN hNc hNp hGi hNi hF hFc hFi hFd f β

end Tad

/-- `𝔟(ℳ)` as a vector over the slots. -/
abbrev bV (b : ℕ) (X : Lie N) (M : TKer N (Pt ℤ) JLink) : Vx N :=
  vv (trc (kSlots (T := JSite) Sum.inr Sum.inl (tl M.lab)) (dB b X))


/-- **The core of Step 1** (B:722, B:549-551) for the joint data: `⟨𝔭,𝒢∘𝒦𝔟(ℳ)⟩ = ⟨𝔭,𝔟(ℳ)⟩` over the cell. -/
theorem step1_cs (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)
    (hKj : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-(QprimeKer K X).adj) (-(QprimeKer K X)) TKer.one)
    (hQQ : (QprimeKer K X).adj.MulSummable (QprimeKer K X))
    (hQD : (QprimeKer K X).mul (Dker0 (fineX K.b X)) = (Dker0 X).mul (Joint.restrZ K.b))
    {J : JointData N} (hV : J.Valid K W0 X)
    (hI1 : (TKer.one - PiCirc K X J.So).mul (J.Itil K X) = (TKer.one - PiCirc K X J.So).mul J.I)
    (hXP : (XiC (J.Itil K X)).PairSymm X (jointLinkSites K.b) linkSites)
    (hXD : (XiC (J.Itil K X)).ExpDecay X (jointLinkSites K.b) linkSites)
    {L : Pt ℤ → Prop} {Kk : TKer N JLink JLink} {D : TKer N JLink (Pt ℤ)} {Ig : TKer N (Pt ℤ) (Pt ℤ)}
    {G' : TKer N JLink JLink} {Nc : TKer N (Pt ℤ) (Link ℤ)}
    (hPP : IsPairS X L (jointLinkSites K.b) (finePtSites K.b) Kk D Ig G' (TKer.jrow (DcircPlus K X J.So) Nc))
    (hL : ∀ u, L u) {G : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink}
    (hG : G.CommMagnetic X (jointLinkSites K.b) (jointLinkSites K.b)) (hGc : G.CommColourX X)
    (hGp : G.PolyGrowth (jointLinkSites K.b) (jointLinkSites K.b))
    (hN : Nk.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))
    (hNc : Nk.CommColourX X) (hNp : Nk.PolyGrowth (finePtSites K.b) (jointLinkSites K.b))
    (hGi : G.CommInversion (jointLinkSites K.b) (jointLinkSites K.b))
    (hNi : Nk.CommInversion (finePtSites K.b) (jointLinkSites K.b))
    (hw : ∀ (φ : GLab N) (n : Fin 3), ∑' i : JLab N, coefProd ![(jointSpace K W0 X W1 H).dV 0 ![] i φ,
      fun m => (jointSpace K W0 X W1 H).tadpole G.lab Nk.lab i m] n = 0)
    {M : TKer N (Pt ℤ) JLink} (hM : M.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))
    (hMc : M.CommColourX X) (hMp : M.PolyGrowth (finePtSites K.b) (jointLinkSites K.b)) :
    cs K.b (tadV K X W0 W1 H G Nk) (av (emb jf jf J.Go) (av (emb Sum.inl Sum.inl (jointKker K W0 X)) (bV K.b X M))) =
      cs K.b (tadV K X W0 W1 H G Nk) (bV K.b X M) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hb1 : 1 ≤ K.b := hb
  obtain ⟨hF, hS, hGo, -⟩ := hV
  have eK := ed_kfq K W0 X hKj
  obtain ⟨hGK, eG, eP, eDp⟩ := go_kfq hS hGo eK (kfq_fineD hF hQQ hQD)
  obtain ⟨iM, iC, -, iD⟩ := it_props hXP hXD
  have eI : ED K.b (emb jf jc (J.Itil K X)) := ed_emb jf_inj jc_inj (fun _ => rfl) (fun _ => rfl) (bnd_expDecay iD)
  have hGQ := goQ K X hI1 eI eP
  have eD := ed_fineD K X
  have vβ : VOk X (jointSiteSites K.b) fun _ : Unit => trc (kSlots (T := JSite) Sum.inr Sum.inl (tl M.lab)) (dB K.b X) :=
    vok_wardBg K X hM hMc hMp
  refine cs_core hb (go_kj_av hb hKj eG eK (ed_Qa hKj) ed_Kj eP eI hGK hGQ (vg_vv hb vβ)) (pi_mm hb eD eDp)
    av_one_f (tadV_off hG hGc hGp hN hNc hNp hGi hNi) (tadV_D hG hGc hGp hN hNc hNp hGi hNi hw)
    (tadV_It W1 H hG hGc hGp hN hNc hNp hGi hNi iM iC (it_props hXP hXD).2.2.1 iD)
    (cv2_emb hb jf_inj jp_inj (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (cm_fineD hb1 X).1)
    (cv2_emb hb jp_inj jf_inj (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (cm_Dp hPP hL).1)
    (cv2_emb hb jf_inj jc_inj (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) iM)
    (ed_one K.b) eD eDp eI (cv1_tadV hG hGc hGp hN hNc hNp) (cv1_vv vβ) (vg_tadV hG hGc hGp hN hNc hNp) (vg_vv hb vβ)

end YMFlow.M3.Proofs.Compare
