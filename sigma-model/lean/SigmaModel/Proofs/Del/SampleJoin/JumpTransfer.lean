module

public import SigmaModel.Proofs.Del.SampleJoin.MoveTransfer
public import SigmaModel.Proofs.Del.SampleJoin.RoundedWindow
public import SigmaModel.Proofs.Del.SampleJoin.ShrinkTransfer
public import SigmaModel.Proofs.Del.SampleJoin.SampleChain

/-!
# Transferring one continuum jump for DelSampleJoin

Round the centre, move to the common cutoff ratio, shrink logarithmically,
and take the prescribed profile jump. The reverse orientation uses the same
three pieces in reverse order, P2:L4509–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Set

theorem jump_transfer {L : ℕ} {rules : Rules 3 L} (hL : 1 ≤ L)
    {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {frame : Sph 3 → Sph 3} (hframe : Del.IsFrame frame)
    {r b e eps D s C₁ C₂ s₀ b₀ K : ℝ} (hr : 1 ≤ r) (hb : 0 < b) (he : 0 < e)
    (heps : e ≤ eps / 2) (hD : 1 ≤ D) (hs : 4 ≤ s) (hs₀ : s₀ ≤ s) (_hb₀ : 1 ≤ b₀)
    (hK : 0 < K) (hC₁ : C₁ / D ^ 2 ≤ e) (hC₂ : C₂ / D ^ 2 ≤ e)
    (hmove : MoveRule rules ψ C₁) (hshrink : ShrinkRule rules ψ frame e b C₂ D s₀ b₀ K)
    {anchor flat round : JoinContField}
    (hf : JoinContRegular (bufferRadius r + 1) flat)
    (hrnd : JoinContRegular (bufferRadius r + 1) round)
    (hex : EqOn flat anchor (Metric.ball (0 : E2) r)ᶜ)
    (hi : JoinContInsertion ψ (10000 * (D + 1)) (bufferRadius r + 1)
      (Metric.ball 0 r) flat round) :
    ∃ h₀ c₀ len : ℝ, 0 < h₀ ∧ 1 ≤ c₀ ∧ 0 < len ∧
      ∀ (k : ℕ), let h := (L : ℝ) ^ (-(k : ℤ))
      ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {δ : ℝ},
      ∀ W : PatchWindow rules.t o r h δ, W.anchor = anchor →
        h ≤ h₀ → c₀ ≤ J.stiffness → 0 < δ → b + 2 * δ ≤ min rules.t.τ rules.t.ε →
        2 * δ ≤ s ^ (-4 : ℝ) →
        ∀ M : ℝ, J.energy (W.sample flat) ≤ M + 3 * e - 4 * Real.pi →
        J.energy (W.sample round) ≤ M + 3 * e →
        chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) b (W.sample flat) →
        SampleChain (J := J) W ψ D s frame M eps 3 (len * (1 + k))
          (W.sample round) (W.sample flat) := by
  obtain ⟨z, t, D', A, O, ht, hDD, _, hdisc, _, hform, hfr, hgap⟩ := hi
  have hDD' : D ≤ D' := by linarith
  obtain ⟨h₁, c₁, B, len₁, hh₁, hc₁, hB, hlen₁, hround⟩ :=
    hmove hD hDD' ht hr A O z hf hrnd hex hdisc hform hfr hgap e he
  let h₀ := min (min h₁ (b / B)) (min (t / s) (D' * t / 2))
  have hD' : 0 < D' := by linarith
  have hs' : 0 < s := by linarith
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hC : 0 < h₀ := lt_min (lt_min hh₁ (by positivity)) (lt_min (by positivity) (by positivity))
  let c₀ := max c₁ b₀
  let Q := |Real.log (t / s)| + Real.log (L : ℝ)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hQ : 0 ≤ Q := add_nonneg (abs_nonneg _) (Real.log_nonneg hL')
  let len := len₁ + Real.pi / 2 * (K * Q + 1)
  refine ⟨h₀, c₀, len, hC, hc₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro k h J o δ W hanchor hh hc₀ hδ hguard hδs M hflatEn hrndEn hflatChord
  have hh₁' : h ≤ h₁ := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hBh : B * h ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ hB').mp (hh.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hst : s ≤ t / h := by
    have hn := (le_div_iff₀ hs').mp (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (le_div_iff₀ W.hg).mpr (by linarith)
  have hht : h ≤ t := by
    have hn := (le_div_iff₀ W.hg).mp hst
    nlinarith only [hn, hs, mul_nonneg (sub_nonneg.mpr hs) W.hg.le, W.hg.le]
  obtain ⟨p, hp, hF, hFA, hpF, htest, hbase, hout, hperiod⟩ :=
    rounded_window_exists hψ hframe hD hDD hs W.hg W.hsmall hr hst W.side_for_increment
      (o := o) hdisc
  have hz' : facePoint h o p ∈ Metric.closedBall z (D' * t / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hp.trans (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hmoved, hme, harc⟩ := hround J W hanchor hh₁' ((le_max_left _ _).trans hc₀) hδ
    (by linarith only [hBh, hguard]) _ hz'
  have harc' := compactArc_mono_energy (show
    J.energy (W.sample round) + (C₁ / D ^ 2 + e) ≤ M + 4 * eps by linarith) harc
  have hchain₁ := SampleChain.of_arc (ψ := ψ) (D := D) (s := s) (frame := frame)
    (W.sample_agreesOff round) harc'
  have hflatReads (x : Site J.side J.side) (hx : x ∈ ball p
      (Nat.ceil (100 * (2 * D + 12) * (t / h)))) :
      (W.sample flat x : Amb 3) = O (EuclideanSpace.single 2 1) :=
    (W.sample_reads (regular_restrict (by linarith) hf) (hanchor.symm ▸ hex) x
      (W.support_subset_window (hFA hx))).trans (hform _ (hF x hx)).1
  have hchain₂ := hshrink J ((le_max_right _ _).trans hc₀) s hs₀ (t / h) hst hperiod W
    hguard hδs hδ A O (W.sample flat) (hFA.trans W.support_subset) hflatReads hout htest hpF hbase
    (W.sample_agreesOff flat) hflatChord M eps (by linarith) (by linarith [Real.pi_pos])
    (by linarith)
  have hmatch := rounded_profile_eq_sample hψ hD hDD W hht hp hdisc A O
    (regular_restrict (by linarith) hf) (hanchor.symm ▸ hex) (fun x hx => (hform x hx).1)
    hmoved (hanchor.symm ▸ hme)
  unfold SampleChain at hchain₁ ⊢
  rw [hmatch] at hchain₁
  have hchain := ChainWithin.trans hchain₁ hchain₂
  have hlog : |Real.log s - Real.log (t / h)| ≤ Q * (1 + k) := by
    rw [abs_sub_comm]
    exact profile_log_length_le hL' ht hs' k
  refine hchain.weaken ?_ (fun _ hx => hx) (fun _ _ _ hx => hx)
  have hsm : K * |Real.log s - Real.log (t / h)| + 1 ≤ K * (Q * (1 + k)) + 1 :=
    add_le_add (mul_le_mul_of_nonneg_left hlog hK.le) le_rfl
  have hp₂ : 0 ≤ Real.pi / 2 := by positivity
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsm hp₂))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  dsimp only [len]
  nlinarith only [mul_nonneg hlen₁.le hk, mul_nonneg Real.pi_pos.le hk]

end SigmaModel.DelSampleJoin
