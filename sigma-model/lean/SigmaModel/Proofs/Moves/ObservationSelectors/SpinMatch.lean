module

public import SigmaModel.Proofs.Moves.ObservationSelectors.ComputedAgreement
public import SigmaModel.Proofs.Moves.ObservationSelectors.BuildBank
public import SigmaModel.Statements.Moves.Candidates

/-!
# Local matching of lifted spin candidates
P2:L973–978, L1726–1738, L1769.

The fine singleton match identifies the read fields inside the coarse
patch. The maps and their inverses use the same cutoff on this match.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {n : ℕ} {g g' : Grid} {P : SpinParameters} {d : Tests} {p : Bounds}
variable {U : Config g.X n → ℝ} {U' : Config g'.X n → ℝ}
variable {Δ : Finset g.X → Config g.X n → Config g.X n → ℝ}
variable {Δ' : Finset g'.X → Config g'.X n → Config g'.X n → ℝ}
variable {hn : 3 ≤ n} {ε step E : ℝ} {r : ℕ}
variable (S : WeightSetup P d U Δ hn p step ε E r)
variable (S' : WeightSetup P d U' Δ' hn p step ε E r)
variable {M : MeanTransport n} {φ : ℝ → ℝ} {o : Sph n}

private theorem transport_cutoff {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} (Q : RulePatchMap g.index id g'.index id m)
    (y : {x : g.X // g.index x ∈ neighbourhood A s}) (high : Bool) (hP : P.Valid)
    (T : WindowIso y.val (Q.fine y).val (P.readSize d r p.Dsw high))
    (hT : ∀ a : ball y.val (P.readSize d r p.Dsw high),
      ∃ ha : g.index a.val ∈ neighbourhood A s,
        (T.site a).val = (Q.fine ⟨a.val, ha⟩).val)
    (x : {x : g.X // g.index x ∈ neighbourhood A s}) :
    P.cutoff high y.val x.val = P.cutoff high (Q.fine y).val (Q.fine x).val := by
  by_cases hx : x.val ∈ ball y.val (P.readSize d r p.Dsw high)
  · obtain ⟨ha, he⟩ := hT ⟨x.val, hx⟩
    change (T.site ⟨x.val, hx⟩).val = (Q.fine x).val at he
    rw [← he]
    cases high
    · change logMoveCutoff _ _ _ = logMoveCutoff _ _ _
      rw [logMoveCutoff, logMoveCutoff, T.maxDist]
    · change massMoveCutoff _ _ _ = massMoveCutoff _ _ _
      rw [massMoveCutoff, massMoveCutoff, T.maxDist]
  · have hsub (R : ℕ) [NeZero R] (y : Site R R) :
        ball y (P.radius high) ⊆ ball y (P.readSize d r p.Dsw high) :=
      Replace.Compare.ball_mono (by unfold SpinParameters.readSize; omega)
    have hx' : (Q.fine x).val ∉ ball (Q.fine y).val (P.readSize d r p.Dsw high) := by
      intro hc
      let a := T.site.symm ⟨(Q.fine x).val, hc⟩
      obtain ⟨ha, he⟩ := hT a
      have h := congrArg Subtype.val (T.site.apply_symm_apply ⟨(Q.fine x).val, hc⟩)
      rw [he] at h
      have hh := congrArg Subtype.val (Q.fine.injective (Subtype.ext h))
      exact hx (hh ▸ a.2)
    rw [P.cutoff_eq_zero hP high y.val x.val (fun h => hx (hsub _ _ h)),
      P.cutoff_eq_zero hP high (Q.fine y).val (Q.fine x).val (fun h => hx' (hsub _ _ h))]

include S S' in
theorem spinRule_marksAgree (hfine : CompactFineMatch.Stmt)
    (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L) (hφ : IsBump φ)
    (hside : 100 * (p.D + 1) ≤ g.coarse) (hside' : 100 * (p.D + 1) ≤ g'.coarse)
    {A : Finset g.Y} {A' : Finset g'.Y} {s ρ : ℕ} {m : Match A A' s} {same : Bool}
    (hm : m.sameGrid = same) (hle : same = true → g.fine = g'.fine)
    (hle' : same = false → g.fine ≤ g'.fine)
    (Q : RulePatchMap g.index id g'.index id m) (hQ : Q.GridOffsets)
    (hs : ρ + 4 * p.D ≤ s) (hr : 3 * (r + P.extraRead d p.Dsw) ≤ p.D)
    (hΔ : IncrementsAgree d.τ P.k r same Δ Δ')
    (y : {x : g.X // g.index x ∈ neighbourhood A s})
    (hy : g.index y.val ∈ neighbourhood A ρ) (high : Bool) :
    MarksAgree Q (spinRule M φ o P d p step ε r Δ hn high y.val)
      (spinRule M φ o P d p step ε r Δ' hn high (Q.fine y).val) true := by
  let W := P.weightData d p.b step r p.Dsw Δ high y.val
  let V := P.weightData d p.b step r p.Dsw Δ' high (Q.fine y).val
  let k := P.readSize d r p.Dsw high
  have hk : 3 * k ≤ p.D := by
    have := P.readSize_le S.valid d r p.Dsw high
    omega
  have hR := coarse_le_fine hg
  obtain ⟨m₀, hm₀, hmap⟩ := hfine g g' hg hg' hL p.D hside hside' A A' s m
    (fun h => hle (hm ▸ h)) (fun h => hle' (hm ▸ h)) Q hQ (by omega) y
    (nbhd_mono (by omega) hy)
  have hX (x : neighbourhood {y.val} (2 * p.D)) : g.index x.val ∈ neighbourhood A s := by
    obtain ⟨u, hu, hd⟩ := Compact.mem_nbhd.mp x.2
    obtain rfl := Finset.mem_singleton.mp hu
    have h := (CompactMinimumComparison.index_dist_le g hg x.val y.val).trans hd
    exact nbhd_mono (by omega) (nbhd_of_dist hy h)
  obtain ⟨T, hT⟩ := WindowIso.exists_of_match m₀ (by omega : 6 * k ≤ 2 * p.D)
    (by omega : 4 * k < g.fine)
  have hTk (x : ball y.val k) : ∃ hx : g.index x.val ∈ neighbourhood A s,
      (T.site x).val = (Q.fine ⟨x.val, hx⟩).val := by
    obtain ⟨hx, hm⟩ := hT x
    exact ⟨hX ⟨x.val, hx⟩, hm.trans (hmap ⟨x.val, hx⟩ _)⟩
  have hk' := P.radius_le S.valid high
  have hDk : 4 * P.radius high ≤ 2 * p.D := by
    have h₀ : P.radius high ≤ k := by dsimp [k, SpinParameters.readSize]; omega
    omega
  obtain ⟨mb, hmb, hbmap⟩ := exists_ball_rebase m₀ (r := r) hDk (by
    have h₀ : r ≤ k := by dsimp [k, SpinParameters.readSize]; omega
    omega) (by omega : 2 * P.radius high < g.fine)
  have hmatch : ComputedAgree (b := p.b) (step := step) (Δ := Δ) (Δ' := Δ') (hn := hn) T :=
    computedAgree_of_match S.valid S.positive S.small_time S.side S'.side S.range
      hΔ T mb (hmb.trans (hm₀.trans hm)) fun x => by
        obtain ⟨hx, he⟩ := hbmap x
        obtain ⟨hx', ht'⟩ := hT ⟨x.val, W.buffer_subset (nbhd_mono (Nat.le_succ _) x.2)⟩
        exact he.trans ht'.symm
  refine flowCandidate_marksAgree Q hg hg' hφ hQ
    (transport_cutoff (d := d) (r := r) (p := p) Q y high S.valid T hTk) (P.time high)
    (fun a => W.weight hn ε o a.1.1 a.2) (fun a => V.weight hn ε o a.1.1 a.2)
    ?_ (g.index y.val) (g'.index (Q.fine y).val) _ _ _ _
  intro a a' ha z
  refine weight_on_window T S.side S'.side hmatch S.eps_pos S.eps_le o
    (rawSet_closed S o high y.val) ?_ z
  intro x
  obtain ⟨hx, he⟩ := hTk x
  rw [he]
  exact ha.1 ⟨x.val, hx⟩

end
end SigmaModel.CompactObservationSelectors.SpinParameters

