module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Join.Cutoff.BoxShells
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry

/-!
# Chord margins for DelSampleJoin

A chord bound gives the chart, cutoff, and insertion margins used at P2:L4515–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

variable {R : ℕ} [NeZero R]

theorem chord_le_add_dist (q v : Spins R 3) (e : Bond R) :
    chord v e ≤ chord q e + 2 * dist q v := by
  have h₁ : ‖(v e.1 : Amb 3) - q e.1‖ ≤ dist q v := by
    rw [← dist_eq_norm]
    change dist (v e.1) (q e.1) ≤ dist q v
    rw [dist_comm (v e.1)]
    exact dist_le_pi_dist q v e.1
  have h₂ : ‖(q e.tip : Amb 3) - v e.tip‖ ≤ dist q v := by
    rw [← dist_eq_norm]
    change dist (q e.tip) (v e.tip) ≤ dist q v
    exact dist_le_pi_dist q v e.tip
  unfold chord
  calc
    ‖(v e.1 : Amb 3) - v e.tip‖ ≤
        ‖(v e.1 : Amb 3) - q e.1‖ + ‖(q e.1 : Amb 3) - q e.tip‖ +
          ‖(q e.tip : Amb 3) - v e.tip‖ := by
      simpa only [dist_eq_norm] using
        (dist_triangle4 (v e.1 : Amb 3) (q e.1 : Amb 3) (q e.tip : Amb 3) (v e.tip : Amb 3))
    _ ≤ _ := by linarith

theorem marginAt_of_chords {t : Tests} {P : Finset (Site R R)} {δ : ℝ}
    {q : Spins R 3}
    (hchart : ∀ e : Bond R, chord q e + 2 * δ ≤ t.τ)
    (hcut : ∀ x, affectsCutoff t P x → ∀ e : Bond R, bondDistance x e ≤ t.rcut →
      chord q e + 2 * δ ≤ t.ε) :
    marginAt t P δ q := by
  intro v hv
  have hlt (e : Bond R) : chord v e < chord q e + 2 * δ :=
    (chord_le_add_dist q v e).trans_lt (by linarith)
  refine ⟨fun e => (hlt e).trans_le (hchart e), fun x hx => ?_⟩
  have hz : t.Ezero v x = 0 := by
    unfold Tests.Ezero
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with he
    · rw [t.chordCut.one _ ((hlt e).le.trans (hcut x hx e he)), sub_self, mul_zero]
    · rfl
  rw [Tests.χ, hz, zero_div, t.cut.one _ zero_le_one]

theorem marginInsertion_of_flat {D s δ : ℝ} {p : Site R R} {q : Spins R 3}
    (hflat : ∀ x ∈ testSquare D s p, q x = q p) (hδ : 2 * δ ≤ s^(-4 : ℝ)) :
    marginInsertion D s p δ q := by
  intro v hv e h₁ h₂
  have hzero : chord q e = 0 := by
    rw [chord, hflat _ h₁, hflat _ h₂, sub_self, norm_zero]
  have hlt := chord_le_add_dist q v e
  rw [hzero] at hlt
  exact (show chord v e < 2 * δ by linarith).trans_le hδ

private theorem chord_le_of_Ecut {q : Spins R 3} {a rate : ℝ} (ha : 0 ≤ a)
    (hq : Ecut rate q ≤ a ^ Compact.p) (e : Bond R) : chord q e ≤ a := by
  by_contra! h
  exact ((Real.rpow_lt_rpow ha h (by norm_num [Compact.p])).not_ge
    ((CompactMargins.chord_pow_le_Ecut q rate e).trans hq))

private theorem chordWindow_of_cutoff {t : Tests} {o x : Site R R} {r : ℕ}
    (hx : affectsCutoff t (ball o r) x) {e : Bond R} (he : bondDistance x e ≤ t.rcut) :
    e.1 ∈ ball o (r + 2 * t.rcut + 2) := by
  obtain ⟨b, hb, hbcut⟩ := hx
  have hdis (y : Site R R) (hy : y = b.1 ∨ y = b.tip) : siteDist x y ≤ t.rcut + 1 := by
    rcases hy with rfl | rfl
    · exact (CompactMargins.site_dist_tip x b).trans (Nat.add_le_add_right hbcut 1)
    · have hstep : siteDist b.1 b.tip ≤ 1 := Bg.PathGeometry.dist_step_le b
      have htri := Bg.PathGeometry.dist_triangle x b.1 b.tip
      have hmin : siteDist x b.1 ≤ t.rcut ∨ siteDist x b.tip ≤ t.rcut := by
        simpa only [bondDistance, min_le_iff] using hbcut
      omega
  obtain ⟨y, hy, hyd⟩ : ∃ y ∈ ball o r, siteDist x y ≤ t.rcut + 1 := by
    rcases hb with hb | hb
    · exact ⟨b.1, hb, hdis _ (Or.inl rfl)⟩
    · exact ⟨b.tip, hb, hdis _ (Or.inr rfl)⟩
  have hxe := (CompactMargins.site_dist_tip x e).trans (Nat.add_le_add_right he 1)
  have hxy := Bg.PathGeometry.dist_triangle e.1 x y
  rw [Bg.PathGeometry.dist_comm e.1 x] at hxy
  rw [JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist] at hy ⊢
  have htri := MovesMixture.siteMaxDist_triangle e.1 y o
  have hmax := MovesMixture.siteMaxDist_le_siteDist e.1 y
  omega

theorem marginAt_of_chordWindow {t : Tests} {o : Site R R} {r : ℕ} {δ a b : ℝ}
    {q v : Spins R 3}
    (ha : 0 ≤ a) (hq : Ecut t.rate q ≤ a ^ Compact.p) (hδτ : a + 2 * δ ≤ t.τ)
    (hδb : b + 2 * δ ≤ min t.τ t.ε)
    (hv : agreesOff (ball o r) q v) (hw : chordWindow o (r + 2 * t.rcut + 2) b v) :
    marginAt t (ball o r) δ v := by
  refine marginAt_of_chords (fun e => ?_) (fun x hx e he => ?_)
  · by_cases he : e.1 ∈ ball o r ∨ e.tip ∈ ball o r
    · have hedge : e.1 ∈ ball o (r + 2 * t.rcut + 2) := by
        rw [JoinCutoff.mem_ball_iff]
        rcases he with hbase | htip
        · have hb := (JoinCutoff.mem_ball_iff o e.1 r).mp hbase
          omega
        · have ht := (JoinCutoff.mem_ball_iff o e.tip r).mp htip
          have hstep := (JoinCutoff.radius_step o e.1 e.2).2
          change joinRadius o e.1 ≤ joinRadius o e.tip + 1 at hstep
          omega
      exact (add_le_add_left (hw e hedge) _).trans (hδb.trans (min_le_left _ _))
    · push Not at he
      have heq : chord v e = chord q e := by rw [chord, ← hv _ he.1, ← hv _ he.2]; rfl
      rw [heq]
      exact (add_le_add_left (chord_le_of_Ecut ha hq e) _).trans hδτ
  · exact (add_le_add_left (hw e (chordWindow_of_cutoff hx he)) _).trans
      (hδb.trans (min_le_right _ _))

end SigmaModel.DelSampleJoin


