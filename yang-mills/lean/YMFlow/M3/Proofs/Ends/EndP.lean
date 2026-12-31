module

public import YMFlow.M3.Proofs.Ends.LineD
public import YMFlow.M3.Proofs.Ends.GapEnd

/-!
# l.ends, helper: the kernels at `ϑ = 1`

The gapped kernels are `(𝒢∘, 𝒟∘⁺)` on the fine links (`gker_plus`, from x.graphs); the retained line is `Ξ_c𝒢_RΞ_c*`; the ghosts of the coarse columns of
`𝒩₊` are those of `𝒩_R = 𝒮_R𝒟*` on the coarse lattice (`np_coarse`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

theorem blk_eq (A : TKer N (Link ℤ) (Link ℤ)) : TKer.jblock A 0 0 0 = TKer.jcol (TKer.jrow A 0) (0 : TKer N (Link ℤ) JLink) := by
  funext n e e'
  rcases e with e | e <;> rcases e' with e' | e' <;> rfl

theorem blk_eq' (A : TKer N (Link ℤ) (Link ℤ)) : TKer.jblock 0 0 0 A = TKer.jcol (0 : TKer N (Link ℤ) JLink) (TKer.jrow 0 A) := by
  funext n e e'
  rcases e with e | e <;> rcases e' with e' | e' <;> rfl

theorem kf_blk_symm {A : TKer N (Link ℤ) (Link ℤ)} (h : ∀ n e e', A n e' e = (A n e e').transpose) (a a' : JLab N) :
    kf (TKer.jblock A 0 0 0) ![a, a'] = kf (TKer.jblock A 0 0 0) ![a', a] := by
  obtain ⟨e | e, α⟩ := a <;> obtain ⟨e' | e', α'⟩ := a'
  · exact T3.ext fun n => (congrFun (congrFun (h n e' e) α) α')
  all_goals rfl

theorem kf_blk_symm' {A : TKer N (Link ℤ) (Link ℤ)} (h : ∀ n e e', A n e' e = (A n e e').transpose) (a a' : JLab N) :
    kf (TKer.jblock 0 0 0 A) ![a, a'] = kf (TKer.jblock 0 0 0 A) ![a', a] := by
  obtain ⟨e | e, α⟩ := a <;> obtain ⟨e' | e', α'⟩ := a'
  · rfl
  · rfl
  · rfl
  · exact T3.ext fun n => (congrFun (congrFun (h n e' e) α) α')

/-- **The gapped kernels at `ϑ = 1`.** -/
theorem gker_plus (hGr : Graphs.Stmt N ε K) (hJ : Joint.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) (hX : ‖X‖ = 1) (H : HaarChart N)
    {J : JointData N} (hV : J.ValidGap K (Fd.Winf 0) X) :
    GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨G0, hG0⟩ := exists_G0 hJ hq Fd hX
  have hP := graphsPair_gapped hX (funext fun n => funext fun e => funext fun x => gaugeNull hJ hq Fd hX n e x) hV.1 hV.2.1
  obtain ⟨⟨invZ, invT, hg⟩, -, h3⟩ := hGr q hq Fd X hX H
  obtain ⟨hp, hGe, hNe, -⟩ := (h3 invZ invT hg G0 hG0).2 _ _ hP
  obtain ⟨hs, hGm, hGc, -, -, hNm, hNc, -⟩ := hp
  have gm : J.Go.CommMagnetic X (fineLinkSites K.b) (fineLinkSites K.b) :=
    mag_units hb (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hGm
  have nm : (DcircPlus K X J.So).CommMagnetic X (finePtSites K.b) (fineLinkSites K.b) :=
    mag_units hb (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hNm
  have ge : J.Go.ExpDecay X (fineLinkSites K.b) (fineLinkSites K.b) := hV.2.1.2.1
  have ne : (DcircPlus K X J.So).ExpDecay X (finePtSites K.b) (fineLinkSites K.b) := exp_units hb (fun _ => rfl) (fun _ => rfl) hNe
  exact
    { gm := by rw [blk_eq]; exact mag_jcol (mag_jrow gm YMFlow.Lib.Resolvent.sz_cm_zero) YMFlow.Lib.Resolvent.sz_cm_zero
      gc := by rw [blk_eq]; exact col_jcol (col_jrow (col_units hb hGc) col_zero) col_zero
      ge := by rw [blk_eq]; exact exp_jcol (exp_jrow ge exp_zero) exp_zero
      gs := kf_blk_symm hs
      nm := mag_jrow nm YMFlow.Lib.Resolvent.sz_cm_zero
      nc := col_jrow (col_units hb hNc) col_zero
      ne := exp_jrow ne exp_zero }

/-! ## The retained line -/

theorem kf_cv {T : Type} {dS : SiteData T} (hT : SOk dS) {F : TKer N T T} (hM : F.CommMagnetic X dS dS) : Cv X dS (kf F) := by
  rw [kf_slots]
  exact fun u s α => kSlots_cv hT Function.injective_id Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hM u s α

/-- The retained line `Ξ𝒢Ξ*` as the dressed kernel. -/
theorem ret_line {b : ℕ} (hb : 0 < b) {ι : Link ℤ → JLink} (hi : Function.Injective ι) {dR : SiteData (Link ℤ)} (hw : IsWt (wS (N := N) dR))
    {L Gr : (Fin 2 → JLab N) → T3} {F : TKer N JLink (Link ℤ)} {Gk : TKer N (Link ℤ) (Link ℤ)}
    (hL : ∀ (i : JLab N) (e : FLab N), L ![i, (ι e.1, e.2)] = tl F.lab i e) (h0 : ∀ i (a : JLab N), (¬∃ e, a.1 = ι e) → L ![i, a] = 0)
    (hG : ∀ z : Fin 2 → FLab N, Gr (lz ι z) = tl Gk.lab (z 0) (z 1)) (vL : Vx X (jointLinkSites b) L) (vG : Tp X (jointLinkSites b) Gr)
    (lF : LL (wS (jointLinkSites b)) (wS dR) (tl F.lab)) (gG : GG (wS dR) (wS dR) (tl Gk.lab)) (x : Fin 2 → JLab N) :
    app (fun _ => L) Gr x = tl (F.mul (Gk.mul F.adj)).lab (x 0) (x 1) := by
  have wJ := isWt_joint (N := N) hb
  have n1 : NN Gk F.adj := nn_gg_ll hw hw wJ gG (ll_adj lF)
  refine app_ker hi hL h0 hG (fun x => app_sm (stOk_joint hb) vL vG.gb x) n1 (nn_ll_gg wJ hw wJ lF ?_) x
  rw [n1.mul_lab]
  exact gG.mm_ll hw hw wJ (ll_adj lF)

/-- The lines and the kernels on the coarse labels. -/
@[expose] def LP (It : TKer N (Link ℤ) (Link ℤ)) : (Fin 2 → JLab N) → T3 := kf (TKer.jrow 0 (XiC It))
@[expose] def GP (Gc : TKer N (Link ℤ) (Link ℤ)) : (Fin 2 → JLab N) → T3 := kf (TKer.jblock 0 0 0 Gc)

theorem LP_off (It : TKer N (Link ℤ) (Link ℤ)) (i a : JLab N) (h : ¬∃ e, a.1 = .inr e) : LP It ![i, a] = 0 := by
  obtain ⟨e | e, α⟩ := a
  · rfl
  · exact absurd ⟨e, rfl⟩ h

theorem GP_supp (Gc : TKer N (Link ℤ) (Link ℤ)) (x : Fin 2 → JLab N) (h : GP Gc x ≠ 0) : ∃ z, lz Sum.inr z = x := by
  rcases h0 : x 0 with ⟨e | e, α⟩ <;> rcases h1 : x 1 with ⟨e' | e', α'⟩
  · exact absurd (by unfold GP kf; rw [h0, h1]; rfl) h
  · exact absurd (by unfold GP kf; rw [h0, h1]; rfl) h
  · exact absurd (by unfold GP kf; rw [h0, h1]; rfl) h
  · refine ⟨![(e, α), (e', α')], funext fun r => ?_⟩
    fin_cases r
    exacts [h0.symm, h1.symm]

theorem LP_vx {It : TKer N (Link ℤ) (Link ℤ)} (hS : (XiC It).PairSymm X (jointLinkSites K.b) linkSites) (hE : (XiC It).ExpDecay X (jointLinkSites K.b) linkSites) :
    Vx X (jointLinkSites K.b) (LP It) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  exact ker_vx (sok_jointLink hb) (finCell_jointLink hb) (mag_jrow YMFlow.Lib.Resolvent.sz_cm_zero hS.1) (col_jrow col_zero hS.2.1) (exp_jrow exp_zero hE)

theorem LP_rt {It : TKer N (Link ℤ) (Link ℤ)} (hS : (XiC It).PairSymm X (jointLinkSites K.b) linkSites) : Rt X (LP It) :=
  ker_rt (col_jrow col_zero hS.2.1)

section Fund

variable {c₀ : ℝ} {Cj₀ : ℕ → ℝ} {W0 : LocalTerms N c₀ Cj₀} {Gc : ℝ → TKer N (Link ℤ) (Link ℤ)} {Sc' : ℝ → TKer N (Pt ℤ) (Pt ℤ)}

theorem GP_gb {b : ℕ} (h : IsFundSol W0 X Gc Sc') : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R, 2 ≤ R → Gb (jointLinkSites b) K (A * (1 + Real.log R)) (GP (Gc R)) := by
  obtain ⟨M, A, hA, hg⟩ := fund_gg h
  refine ⟨M, A, hA, fun R hR => ?_⟩
  have l0 : 0 ≤ 1 + Real.log R := zero_le_one.trans (Lib.Taylor.one_le_one_add_log hR)
  have := gb_ret (b := b) (ι := Sum.inr) (Gr := GP (Gc R)) (g := tl (Gc R).lab) (fun _ => rfl) (GP_supp _) zero_le_one (mul_nonneg hA l0)
    (fun e => le_of_eq (one_mul _).symm) (hg R hR)
  simpa using this

theorem GP_tp {b : ℕ} (hb : 0 < b) (h : IsFundSol W0 X Gc Sc') {R : ℝ} (hR : 2 ≤ R) : Tp X (jointLinkSites b) (GP (Gc R)) where
  cv := kf_cv (sok_jointLink hb) (by rw [blk_eq']; exact mag_jcol YMFlow.Lib.Resolvent.sz_cm_zero (mag_jrow YMFlow.Lib.Resolvent.sz_cm_zero (h.1 R hR).2.2.1))
  gb := by
    obtain ⟨M, A, hA, hg⟩ := GP_gb (b := b) h
    exact ⟨M, _, mul_nonneg hA (zero_le_one.trans (Lib.Taylor.one_le_one_add_log hR)), hg R hR⟩

/-- **The line at `ϑ = 1`.** -/
theorem line_plus {Go It : TKer N (Link ℤ) (Link ℤ)} (h : IsFundSol W0 X Gc Sc') (hS : (XiC It).PairSymm X (jointLinkSites K.b) linkSites)
    (hE : (XiC It).ExpDecay X (jointLinkSites K.b) linkSites) {R : ℝ} (hR : 2 ≤ R) :
    ln (Gplus Go It (Gc R)).lab = fun x => app (fun _ => LP It) (GP (Gc R)) x + kf (TKer.jblock Go 0 0 0) x := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  funext x
  rw [ret_line hb Sum.inr_injective isWt_link (fun _ _ => rfl) (LP_off It) (fun _ => rfl) (LP_vx hS hE) (GP_tp hb h hR) (ll_of_expDecay hE)
    (gg_of_poly (h.1 R hR).2.2.2.2.1)]
  exact add_comm (kf (TKer.jblock Go 0 0 0) x) _

end Fund

/-! ## The ghosts -/

theorem dplus_coarse {So : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X So) (y : Pt ℤ) (n : Fin 3) (e : Link ℤ) :
    DcircPlus K X So n (coarseZ K.b y) e = 0 := by
  have h0 : ∀ a u, So a (coarseZ K.b y) u = 0 := fun a u => hS.1 a _ u (.inl fun i => dvd_mul_right _ _)
  simp [DcircPlus, TKer.mul, h0]

/-- **The coarse columns of `𝒩₊` at the points of `bℤ⁴`** are `𝒩_c`. -/
theorem np_coarse {So : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)} (hS : IsGappedLapInv K X So)
    (h0 : ∀ (n : Fin 3) (y y' : Pt ℤ), Itilde0 K X So Go I n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0) (Nc : TKer N (Pt ℤ) (Link ℤ))
    (φ : GLab N) (k : FLab N) : tl (Nplus K X So Go I Nc).lab (cGl K.b φ) (cl k) = tl Nc.lab φ k := by
  have e1 : ∀ n, ((DcircPlus K X So).mul I) n (coarseZ K.b φ.1) k.1 = 0 := fun n => by simp [TKer.mul, dplus_coarse hS]
  have e2 : ∀ n, ((Itilde0 K X So Go I).mul Nc) n (coarseZ K.b φ.1) k.1 = Nc n φ.1 k.1 := fun n => by
    rw [← one_mul_apply Nc n φ.1 k.1]
    unfold TKer.mul TKer.one
    simp only [h0]
  refine T3.ext fun n => ?_
  show (-((DcircPlus K X So).mul I) n (coarseZ K.b φ.1) k.1 + ((Itilde0 K X So Go I).mul Nc) n (coarseZ K.b φ.1) k.1) φ.2 k.2 = Nc n φ.1 k.1 φ.2 k.2
  rw [e1, e2, neg_zero, zero_add]

theorem mF_plus (So : TKer N (Pt ℤ) (Pt ℤ)) (Go I : TKer N (Link ℤ) (Link ℤ)) (Nc : TKer N (Pt ℤ) (Link ℤ)) :
    mF (tl (Nplus K X So Go I Nc).lab) = tl (TKer.jrow (DcircPlus K X So) (0 : TKer N (Pt ℤ) (Link ℤ))).lab := by
  funext φ k
  obtain ⟨e | e, α⟩ := k <;> rfl

theorem ghosts_plus {So : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)} (hS : IsGappedLapInv K X So) (Nc : TKer N (Pt ℤ) (Link ℤ)) (x : Fin 2 → JLab N) :
    gg2 (jD2 K.b X) (tl (Nplus K X So Go I Nc).lab) x = gg2 (jD2 K.b X) (tl (TKer.jrow (DcircPlus K X So) (0 : TKer N (Pt ℤ) (Link ℤ))).lab) x +
        gg2 (jD2 K.b X) (mC (tl (Nplus K X So Go I Nc).lab)) x ∧
      gg1 (jD1 K.b X) (tl (Nplus K X So Go I Nc).lab) x = gg1 (jD1 K.b X) (tl (TKer.jrow (DcircPlus K X So) (0 : TKer N (Pt ℤ) (Link ℤ))).lab) x +
        gg1 (jD1 K.b X) (mC (tl (Nplus K X So Go I Nc).lab)) x := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  rw [← mF_plus So Go I Nc]
  refine ⟨gg2_split hb _ x, gg1_split hb (fun y α k => T3.ext fun n => ?_) x⟩
  exact congrFun (congrFun (dplus_coarse hS y n k.1) α) k.2

/-- The ghost part of the tadpole at a fine label sees the fine columns only. -/
theorem gt_fl {b : ℕ} (hb : 0 < b) (M : GLab N → JLab N → T3) (a : FLab N) : gt (jD1 b X) M (Lib.Graphs.jl a) = gt (jD1 b X) (mF M) (Lib.Graphs.jl a) := by
  unfold gt
  refine tsum_congr fun p => ?_
  by_cases q : jD1 b X (Lib.Graphs.jl a) p.2 p.1 = 0
  · rw [q, mul_zero, mul_zero]
  · have h := (dker_supp hb _ _ _ q).1 0
    obtain ⟨φ, ⟨e | e, α⟩⟩ := p
    · rfl
    · exact absurd h (by simp [Lib.Graphs.jl])

end YMFlow.M3.Proofs.Ends
