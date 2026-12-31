module

public import YMFlow.M3.Proofs.Ends.EndP
public import YMFlow.M3.Proofs.Ends.RepIn
public import YMFlow.M3.Proofs.Ends.Const
public import YMFlow.M3.Proofs.Ends.TadMinus

/-!
# l.ends, helper: the kernels at `ϑ = 0` (B:418-420, B:603)

`𝒢₋ = Ξ_f𝒢_fΞ_f* + (0 ⊕ 1)`: the retained line is `𝒢_f` at the length `bR`, dressed with `Ξ_f`; the gapped line is the identity on the coarse links.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- The gapped line at `ϑ = 0`. -/
abbrev gO (N : ℕ) : TKer N JLink JLink := TKer.jblock 0 0 0 TKer.one

theorem gker_minus {It : TKer N (Link ℤ) (Link ℤ)} (hS : (XiC It).PairSymm X (jointLinkSites K.b) linkSites)
    (hE : (XiC It).ExpDecay X (jointLinkSites K.b) linkSites) : GKer K.b X (gO N) (0 : TKer N (Pt ℤ) JLink) := by
  have gm : (TKer.one : TKer N (Link ℤ) (Link ℤ)).CommMagnetic X linkSites linkSites := fun u h n s s' α β => hS.1 u h n (.inr s) s' α β
  have gc : (TKer.one : TKer N (Link ℤ) (Link ℤ)).CommColourX X := fun n s s' => hS.2.1 n (.inr s) s'
  have ge : (TKer.one : TKer N (Link ℤ) (Link ℤ)).ExpDecay X linkSites linkSites := by
    obtain ⟨C, c, hc, h⟩ := hE
    exact ⟨C, c, hc, fun j s s' => h j (.inr s) s'⟩
  exact
    { gm := by rw [show gO N = _ from blk_eq' TKer.one]; exact mag_jcol YMFlow.Lib.Resolvent.sz_cm_zero (mag_jrow YMFlow.Lib.Resolvent.sz_cm_zero gm)
      gc := by rw [show gO N = _ from blk_eq' TKer.one]; exact col_jcol col_zero (col_jrow col_zero gc)
      ge := by rw [show gO N = _ from blk_eq' TKer.one]; exact exp_jcol exp_zero (exp_jrow exp_zero ge)
      gs := kf_blk_symm' (A := TKer.one) fun n e e' => by
        unfold TKer.one
        by_cases q : n = 0 ∧ e = e'
        · rw [if_pos q, if_pos ⟨q.1, q.2.symm⟩, Matrix.transpose_one]
        · rw [if_neg q, if_neg fun h => q ⟨h.1, h.2.symm⟩, Matrix.transpose_zero]
      nm := YMFlow.Lib.Resolvent.sz_cm_zero
      nc := col_zero
      ne := exp_zero }

theorem XF_kf : XF K X = kf (TKer.jrow (XiF K X) 0) := funext fun x => by
  have e : x = ![x 0, x 1] := by funext r; fin_cases r <;> rfl
  rcases h : x 1 with ⟨e' | e', β⟩
  · rw [e, h]
    exact XF_lab (x 0) (e', β)
  · rw [e, h]
    exact XF_coarse (x 0) (e', β)

theorem XF_off (i a : JLab N) (h : ¬∃ e, a.1 = .inl e) : XF K X ![i, a] = 0 := by
  obtain ⟨e | e, α⟩ := a
  · exact absurd ⟨e, rfl⟩ h
  · exact XF_coarse i (e, α)

section Sym

variable (hS : (XiF K X).PairSymm X (jointLinkSites K.b) (fineLinkSites K.b)) (hE : (XiF K X).ExpDecay X (jointLinkSites K.b) (fineLinkSites K.b))

include hS hE in
theorem XF_vx : Vx X (jointLinkSites K.b) (XF K X) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  rw [XF_kf]
  exact ker_vx (sok_jointLink hb) (finCell_jointLink hb) (mag_jrow hS.1 YMFlow.Lib.Resolvent.sz_cm_zero) (col_jrow hS.2.1 col_zero) (exp_jrow hE exp_zero)

include hS in
theorem XF_rt : Rt X (XF K X) := by
  rw [XF_kf]
  exact ker_rt (col_jrow hS.2.1 col_zero)

include hE in
/-- The kernel `Ξ_f` reproduces the affine fields. -/
theorem rep_minus (hQ : (QprimeKer K X).ReproducesAffine linkSites.pos (fun _ => 1) Prod.snd (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd) :
    Rep K.b (XF K X) :=
  rep_of (ι := Sum.inl) (dR := fineLinkSites K.b) (A := XiF K X) (YMFlow.Lib.Misc.K_b_pos K) Sum.inl_injective (ll_of_expDecay hE)
    (YMFlow.Lib.Resolvent.isWt_fineLink (YMFlow.Lib.Misc.K_b_pos K)) XF_off (fun i e => XF_lab i e) (fun _ => rfl) fun c d s => by
      rcases s with e | e
      · have h0 : ∀ e' : Link ℤ, e' ≠ e → matAct ((TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e') (af K.b c d (.inl e')) = 0 := fun e' q => by
          have : (TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e' = 0 := if_neg fun h => q h.2.symm
          rw [this, zero_matAct]
        have h1 : matAct ((TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e) (af K.b c d (.inl e)) = af K.b c d (.inl e) := by
          have : (TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e = 1 := if_pos ⟨rfl, rfl⟩
          rw [this, YMFlow.Lib.SUChart.matAct_one]
        refine ⟨summable_of_ne_finset_zero (s := {e}) fun e' q => ?_, ?_⟩
        · show ‖matAct ((TKer.one : TKer N (Link ℤ) (Link ℤ)) 0 e e') (af K.b c d (.inl e'))‖ = 0
          rw [h0 e' fun h => q (Finset.mem_singleton.2 h), norm_zero]
        · exact (tsum_eq_single e h0).trans h1
      · exact hQ c d e

end Sym

/-- The retained line at `ϑ = 0` on the fine labels. -/
@[expose] def GM (Gf : TKer N (Link ℤ) (Link ℤ)) : (Fin 2 → JLab N) → T3 := kf (TKer.jblock Gf 0 0 0)

theorem GM_supp (Gf : TKer N (Link ℤ) (Link ℤ)) (x : Fin 2 → JLab N) (h : GM Gf x ≠ 0) : ∃ z, lz Sum.inl z = x := by
  obtain ⟨p, q, e⟩ := kf_blk_ne h
  exact ⟨![p, q], by rw [← e]; funext r; fin_cases r <;> rfl⟩

section Fund

variable {c₀ : ℝ} {Cj₀ : ℕ → ℝ} {W0 : LocalTerms N c₀ Cj₀} {Gf : ℝ → TKer N (Link ℤ) (Link ℤ)} {Sf : ℝ → TKer N (Pt ℤ) (Pt ℤ)} {b : ℕ}

theorem two_le_bR (hb : 0 < b) {R : ℝ} (hR : 2 ≤ R) : 2 ≤ (b : ℝ) * R := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

theorem log_bR (hb : 0 < b) {R : ℝ} (hR : 2 ≤ R) : 0 ≤ Real.log b ∧ 1 + Real.log (b * R) ≤ (1 + Real.log b) * (1 + Real.log R) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have l1 := Real.log_nonneg hb1
  have l2 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R)
  refine ⟨l1, ?_⟩
  rw [Real.log_mul (by positivity) (by positivity)]
  nlinarith [mul_nonneg l1 l2]

theorem wt_fine (hb : 0 < b) (e : Link ℤ) : 1 + enorm4 (midpt e) ≤ b * (1 + enorm4 ((fineLinkSites b).pos e)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h : enorm4 ((fineLinkSites b).pos e) = (b : ℝ)⁻¹ * enorm4 (midpt e) := YMFlow.Lib.Misc.enorm4_smul (by positivity) _
  rw [h, mul_add, mul_one, mul_inv_cancel_left₀ (by positivity)]
  linarith

theorem GM_gb (hb : 0 < b) (h : IsFundSol W0 (fineX b X) Gf Sf) :
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R, 2 ≤ R → Gb (jointLinkSites b) K (A * (1 + Real.log R)) (GM (Gf (b * R))) := by
  obtain ⟨M, A, hA, hg⟩ := fund_gg h
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨M, A * (1 + Real.log b) * ((b : ℝ) * b) ^ M, ?_, fun R hR => ?_⟩
  · have := (log_bR hb (le_refl (2 : ℝ))).1
    positivity
  obtain ⟨l1, l2⟩ := log_bR hb hR
  have hR' := two_le_bR hb hR
  have l0 : 0 ≤ 1 + Real.log (b * R) := zero_le_one.trans (Lib.Taylor.one_le_one_add_log hR')
  have h1 := gb_ret (b := b) (ι := Sum.inl) (Gr := GM (Gf (b * R))) (g := tl (Gf (b * R)).lab) (fun _ => rfl) (GM_supp _) hb0 (mul_nonneg hA l0)
    (wt_fine hb) (hg _ hR')
  refine h1.weak (by positivity) le_rfl ?_
  calc A * (1 + Real.log (b * R)) * ((b : ℝ) * b) ^ M ≤ A * ((1 + Real.log b) * (1 + Real.log R)) * ((b : ℝ) * b) ^ M := by gcongr
    _ = _ := by ring

theorem gg_gf (hb : 0 < b) (h : IsFundSol W0 (fineX b X) Gf Sf) {R : ℝ} (hR : 2 ≤ R) :
    GG (wS (N := N) (fineLinkSites b)) (wS (fineLinkSites b)) (tl (Gf (b * R)).lab) := by
  obtain ⟨M, A, hA, hg⟩ := fund_gg h
  have hR' := two_le_bR hb hR
  have l0 : 0 ≤ 1 + Real.log (b * R) := zero_le_one.trans (Lib.Taylor.one_le_one_add_log hR')
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨M, A * (1 + Real.log (b * R)) * ((b : ℝ) * b) ^ M, by positivity, fun p q => (hg _ hR' p q).trans ?_⟩
  have w : ∀ p : FLab N, wS linkSites p ≤ b * wS (fineLinkSites b) p := fun p => wt_fine hb p.1
  have w0 : ∀ p : FLab N, 0 ≤ wS linkSites p := fun p => zero_le_one.trans (wS_one_le _ p)
  have w1 : ∀ p : FLab N, 0 ≤ wS (fineLinkSites b) p := fun p => zero_le_one.trans (wS_one_le _ p)
  have := mul_le_mul (w p) (w q) (w0 q) (mul_nonneg hb0 (w1 p))
  calc _ ≤ A * (1 + Real.log (b * R)) * (b * wS (fineLinkSites b) p * (b * wS (fineLinkSites b) q)) ^ M := by
        gcongr
        exact mul_nonneg (w0 p) (w0 q)
    _ = _ := by
        rw [show b * wS (fineLinkSites b) p * (b * wS (fineLinkSites b) q) = ((b : ℝ) * b) * (wS (fineLinkSites b) p * wS (fineLinkSites b) q) by ring, mul_pow]
        unfold wS
        simp only [mul_pow]
        ring

theorem GM_tp (hb : 0 < b) (h : IsFundSol W0 (fineX b X) Gf Sf) {R : ℝ} (hR : 2 ≤ R) : Tp X (jointLinkSites b) (GM (Gf (b * R))) where
  cv := by
    have hm : (Gf (b * R)).CommMagnetic X (fineLinkSites b) (fineLinkSites b) :=
      mag_units hb (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun u _ => (h.1 _ (two_le_bR hb hR)).2.2.1 u trivial
    exact kf_cv (sok_jointLink hb) (by rw [blk_eq]; exact mag_jcol (mag_jrow hm YMFlow.Lib.Resolvent.sz_cm_zero) YMFlow.Lib.Resolvent.sz_cm_zero)
  gb := by
    obtain ⟨M, A, hA, hg⟩ := GM_gb hb h
    exact ⟨M, _, mul_nonneg hA (zero_le_one.trans (Lib.Taylor.one_le_one_add_log hR)), hg R hR⟩

/-- **The line at `ϑ = 0`.** -/
theorem line_minus (h : IsFundSol W0 (fineX K.b X) Gf Sf) (hS : (XiF K X).PairSymm X (jointLinkSites K.b) (fineLinkSites K.b))
    (hE : (XiF K X).ExpDecay X (jointLinkSites K.b) (fineLinkSites K.b)) {R : ℝ} (hR : 2 ≤ R) :
    ln (Gminus K X (Gf (K.b * R))).lab = fun x => app (fun _ => XF K X) (GM (Gf (K.b * R))) x + kf (gO N) x := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  funext x
  rw [ret_line hb Sum.inl_injective (YMFlow.Lib.Resolvent.isWt_fineLink hb) (fun i e => XF_lab i e) XF_off (fun _ => rfl) (XF_vx hS hE) (GM_tp hb h hR) (ll_of_expDecay hE)
    (gg_gf hb h hR)]
  rfl

end Fund

end YMFlow.M3.Proofs.Ends
