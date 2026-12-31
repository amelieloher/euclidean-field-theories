module

public import SigmaModel.Proofs.Lift.OneSmooth.Germ

/-! LiftOneSmooth, L3995 and L4016–L4020. The closed receiving window supplies
a coherent completion, and the common squared-chord cutoff glues its local
smooth trace to the constant prediction. -/

public section

namespace SigmaModel

open LiftOneSmoothProof LiftOneProof LiftFlatScore LiftUncutSmoothProof Filter
open scoped Topology Matrix

noncomputable section

private def geometry_ready {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (φ : ℝ → ℝ) (Q : ℝ) (hq : 1 ≤ Q)
    (hgrid : D.grid = ordinaryGrid φ L) (hr : ChartReady D)
    (hlog : max 16 (16 * Q) ≤ Real.log D.strength)
    (hnext : D.strength ≤ Q * D.nextStrength)
    (X : TorusChain) (i : ℕ) (hper : LiftPatchPeriod D X i) :
    Geometry D X i Q := by
  have hscale : spinNoise D.strength * Real.log D.strength ^ 60 < 1 := by
    refine hr.scale_small.trans_le ?_
    apply inv_le_one_of_one_le₀
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [spinNoise, inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hr.positive), mul_one] at hscale
  refine ⟨φ, hgrid, hper, (le_max_left _ _).trans hlog, hnext, hq, ?_, hscale.le⟩
  exact ((le_max_right _ _).trans hlog).trans (le_self_pow₀ hr.hs (by decide))

private theorem auxiliary_card_bound {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {X : TorusChain} {i : ℕ} {Q : ℝ} (H : Geometry D X i Q) :
    (Fintype.card (AuxCoarse D) : ℝ) ≤ 4 * D.strength := by
  have h := (LiftFlat.auxiliary_card (L := L) H.log_one).2
  have ht := (sq_le_sq₀ (by positivity : 0 ≤ H.s ^ 60) (Real.sqrt_nonneg _)).mpr H.scale
  rw [Real.sq_sqrt H.positive.le, ← pow_mul] at ht
  exact h.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ H.log_one (by decide : 80 ≤ 60 * 2)).trans ht) (by norm_num))

private theorem kernel_smooth_of_uncut {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {X : TorusChain} {i : ℕ} {Q : ℝ} (H : Geometry D X i Q)
    (hn : 3 ≤ n) (hb : Real.exp 1 ≤ D.strength)
    (huncut : ∀ e x α (p : Config (JointSite D) n),
      LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) →
      ∃ G : AmbientPair D → ℝ, ContDiffAt ℝ (⊤ : ENat) G (Bg.ambientConfig p) ∧
        ∀ᶠ v in 𝓝 p, G (Bg.ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α) :
    LiftSmoothKernel (D.kernel X i) := by
  classical
  let e₀ : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  apply smoothKernel_of_entries D X i (fun _ => e₀)
  intro x α q
  by_cases h : ClosedChords (D := D) x.1 (q ∘ Sum.inl) (q ∘ Sum.inr)
  · let e := q (Sum.inr ((X.per i).blockOf D.grid (X.per (i + 1)) x.1))
    have hc := copied_coherent D X i H x.1 q h
    choose G hG he using fun j : AuxCoarse D =>
      huncut e (auxAnchor D X i x.1, x.2) (j, α.2) (copied D X i x.1 q) hc
    exact ⟨entryExtension D X i x α G, entry_smooth D X i q x α G hG,
      entry_eventually D X i H.positive.le H.next_positive.le q x α G he⟩
  · exact ⟨fun _ => prediction D X i x α, contDiffAt_const,
      (off_window X i D hb q x α h).mono (fun _ hv => hv.symm)⟩

private theorem uniform_coefficient_jet {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {X : TorusChain} {i : ℕ} {Q : ℝ} (H : Geometry D X i Q)
    (hr : ChartReady D) (r E Ecut : ℕ) (B U C : ℝ)
    (hB : 0 < B) (hU : 0 < U) (hC : 0 ≤ C)
    (hb : Real.exp 1 ≤ D.strength)
    (hpred : ∀ x α, ‖prediction D X i x α‖ ≤ B)
    (haux : ∀ x α, ‖auxPred D x α‖ ≤ B)
    (hcut : ∀ x (q : Config (Sites X i) n),
      LiftFlatScore.JetAt r (ambientCutoff D X i x) (Bg.ambientConfig q) (C * D.strength^Ecut))
    (hready : RawReady D)
    (hu : ∀ e x α (p : Config (JointSite D) n),
      LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) →
      LiftFlatScore.JetAt r (ambientUncut D e x α) (Bg.ambientConfig p) (U * D.strength^E))
    (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n)
    (q : Config (Sites X i) n) :
    ∃ G : (Sites X i → Amb n) → ℝ,
      (∀ᶠ v in 𝓝 q, G (Bg.ambientConfig v) =
        D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x α) ∧
      LiftFlatScore.JetAt r G (Bg.ambientConfig q)
        ((B + 2^r*C*(4*(U+B))) * D.strength^(E+Ecut+1)) := by
  classical
  let N := B + 2^r*C*(4*(U+B))
  have hN : B ≤ N := by dsimp [N]; exact le_add_of_nonneg_right (by positivity)
  have hconstant : B ≤ N * D.strength^(E+Ecut+1) :=
    hN.trans (le_mul_of_one_le_right (hB.le.trans hN) (one_le_pow₀ hr.hb))
  by_cases h : ClosedChords (D := D) x.1 (q ∘ Sum.inl) (q ∘ Sum.inr)
  · let e := q (Sum.inr ((X.per i).blockOf D.grid (X.per (i + 1)) x.1))
    let G := fun j : AuxCoarse D => ambientUncut D e (auxAnchor D X i x.1, x.2) (j, α.2)
    have hc := copied_coherent D X i H x.1 q h
    have hG (j : AuxCoarse D) := hu e (auxAnchor D X i x.1, x.2) (j, α.2)
      (copied D X i x.1 q) hc
    have he (j : AuxCoarse D) := ambientUncut_eventually D hready e
      (auxAnchor D X i x.1, x.2) (j, α.2) (copied D X i x.1 q) hc
    refine ⟨entryExtension D X i x α G,
      entry_eventually D X i H.positive.le H.next_positive.le q x α G he, ?_⟩
    have hj := entry_jets D X i r q x α G B (U*D.strength^E) (C*D.strength^Ecut)
      hB.le (by positivity [hr.positive]) (hpred x α) (fun j => haux _ _) (hcut x.1 q) hG
    refine hj.mono ?_
    have hcard := auxiliary_card_bound H
    have hsum : U * D.strength^E + B ≤ (U+B) * D.strength^E := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hB.le (one_le_pow₀ hr.hb))
    calc
      _ ≤ B + 2^r*(C*D.strength^Ecut) * ((4*D.strength) * ((U+B)*D.strength^E)) := by
        gcongr <;> positivity [hr.positive]
      _ = B + (2^r*C*(4*(U+B))) * D.strength^(E+Ecut+1) := by
        rw [pow_succ, pow_add]; ring
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right hB.le (one_le_pow₀ hr.hb)) le_rfl
  · exact ⟨fun _ => prediction D X i x α,
      (off_window X i D hb q x α h).mono (fun _ hv => hv.symm),
      (LiftFlatScore.JetAt.const r _ _).mono ((hpred x α).trans hconstant)⟩

theorem LiftOneSmooth.proof : LiftOneSmooth.Stmt := by
  classical
  intro n hn L _ hL φ A F σpoly Bpoly d c C Q hc hcC hQ r
  by_cases hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2
  · obtain ⟨E, hjet⟩ := ambientUncut_jets n L r hn hL φ A F σpoly Bpoly d c C hc hcC hσ
    obtain ⟨_, hsmooth⟩ := LiftUncutSmooth.proof n hn L hL φ A F σpoly Bpoly d c C hc hcC r
    obtain ⟨R, hR, hcut⟩ := cutoff_jets r Q hQ
    obtain ⟨B, hB, hpred⟩ := prediction_entries A F L
    obtain ⟨W, hW, hword⟩ := ambient_word_bound r
    obtain ⟨T, hT, hchart⟩ := chart_threshold n
    let Ecut := r * (r+1)
    let Ccut := (2000*(L:ℝ)^2*R*Q^r)^r
    refine ⟨E+Ecut+1, fun J Cjet => ?_⟩
    obtain ⟨U, Tu, hU, hTu, hu⟩ := hjet J Cjet
    obtain ⟨_, Ts, _, _, hsm⟩ := hsmooth J Cjet
    let b₀ := max (max (max T Tu) Ts) (Real.exp (max 16 (16*Q)))
    let K := W * (B + 2^r*Ccut*(4*(U+B)))
    refine ⟨K, b₀, by positivity [hQ, hR], ?_, ?_⟩
    · exact hT.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    intro D hb hJ hl hupper hspec hnext hnext' X i hper
    have hT' : T ≤ D.strength :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb
    have hTu' : Tu ≤ D.strength :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hb
    have hTs' : Ts ≤ D.strength := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
    have hbig := (le_max_right (max (max T Tu) Ts) (Real.exp (max 16 (16*Q)))).trans hb
    have hlog := Real.log_le_log (Real.exp_pos _) hbig
    rw [Real.log_exp] at hlog
    have hphys := hchart D.strength hT'
    have hr : ChartReady D := ⟨(Real.exp_pos _).trans_le hbig, by linarith [le_max_left 16 (16*Q)],
      hphys.2⟩
    have H := geometry_ready D φ Q hQ hl.1 hr hlog hnext X i hper
    have hb' : Real.exp 1 ≤ D.strength := (hT.trans_le hT').le
    have hready : RawReady D :=
      ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
    have hpred' := hpred D φ hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1
    have haux := hpred' (liftAux L D.strength) 0 (aux_coarse D hl.1)
    refine ⟨kernel_smooth_of_uncut H hn hb' (fun e x α p hp =>
      (hsm D hTs' hJ hl hupper hspec e x α p hp).1), ?_⟩
    intro w hw hunit x α q
    obtain ⟨G, he, hG⟩ := uniform_coefficient_jet H hr r E Ecut B U Ccut hB hU
      (by positivity) hb' (hpred' X i hper.1) haux (hcut H hnext')
      hready (hu D hTu' hr hJ hl hupper hspec) x α q
    exact (hword q G _ _ he hG w hw hunit).trans (by dsimp [K]; ring_nf; exact le_rfl)
  · refine ⟨0, fun J Cjet => ⟨1, Real.exp 2, zero_lt_one, Real.exp_lt_exp.mpr (by norm_num), ?_⟩⟩
    intro D _ _ hl
    exact False.elim (hσ (fun p hp => (hl.2.2.2.2.1 p hp).1))

end

end SigmaModel

