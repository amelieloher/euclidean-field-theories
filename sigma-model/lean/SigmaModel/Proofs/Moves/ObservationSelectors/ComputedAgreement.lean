module

public import SigmaModel.Proofs.Moves.ObservationSelectors.WeightTransfer
public import SigmaModel.Proofs.Moves.ObservationSelectors.MatchWindows
public import SigmaModel.Proofs.Hist.ObservationSymmetry.BondPermutation

/-!
# Exact computation of increments in matched windows
P2:L1726–1729, L1769.

The retraction match is reduced to the moving square with its specified
read margin. The explicit penalty depends only on the corresponding bonds.
-/

public section

open Set SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {R R' n : ℕ} [NeZero R] [NeZero R']
variable {P : SpinParameters} {d : Tests} {b step : ℝ} {r Dsw : ℕ} {high : Bool}
variable {y : Site R R} {y' : Site R' R'} {hn : 3 ≤ n}
variable {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
variable {Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ}

local notation "W" => P.weightData d b step r Dsw Δ high y
local notation "V" => P.weightData d b step r Dsw Δ' high y'
local notation "S" => ball y (P.readSize d r Dsw high)

theorem abs_of_step {step t u : ℝ} (hs : |step| ≤ u) (ht : t = -step ∨ t = 0 ∨ t = step) :
    |t| ≤ u := by
  rcases ht with rfl | rfl | rfl
  · rwa [abs_neg]
  · rw [abs_zero]
    exact (abs_nonneg _).trans hs
  · exact hs

theorem computedAgree_of_match (hP : P.Valid) (hτ : 0 < d.τ) (hs : |step| ≤ d.τ / 64)
    (hR : 3 ≤ R) (hR' : 3 ≤ R') (hr : 1 ≤ r) {same : Bool}
    (hΔ : IncrementsAgree d.τ P.k r same Δ Δ')
    (T : WindowIso y y' (P.readSize d r Dsw high))
    (m : Match (W).supportSites (V).supportSites r) (hm : m.sameGrid = same)
    (he : ∀ x : neighbourhood (W).supportSites r,
      (m.equiv x).val = (T.site ⟨x.val, (W).buffer_subset (nbhd_mono (Nat.le_succ _) x.2)⟩).val) :
    ComputedAgree (b := b) (step := step) (Δ := Δ) (Δ' := Δ') (hn := hn) T := by
  intro q q' hq hW hV z t ht
  let f := fineFlow hn (W).cutoff z t
  let f' := fineFlow hn (V).cutoff z t
  have hWt := (W).incrementPairs_of_buffer hn hτ (P.cutoff_bounds high y)
    (P.cutoff_eq_zero hP high y) t (abs_of_step hs ht) q z hW
  have hVt := (V).incrementPairs_of_buffer hn hτ (P.cutoff_bounds high y')
    (P.cutoff_eq_zero hP high y') t (abs_of_step hs ht) q' z hV
  let read (x : neighbourhood (W).supportSites r) : S :=
    ⟨x.val, (W).buffer_subset (nbhd_mono (Nat.le_succ _) x.2)⟩
  have hq' : m.agree q q' := fun x => (hq (read x)).trans (congrArg q' (he x).symm)
  have hf : m.agree (f q) (f' q') := fun x =>
    (fineFlow_on_window (b := b) (step := step) (Δ := Δ) (Δ' := Δ') (hn := hn)
      T hq z t (read x)).trans (congrArg (f' q') (he x).symm)
  have hA : (W).supportSites ⊆ ball y P.k :=
    Replace.Compare.ball_mono (P.radius_le hP high)
  have hInc : Δ (W).supportSites q (f q) = Δ' (V).supportSites q' (f' q') :=
    hΔ (W).supportSites (V).supportSites y r hA le_rfl m hm (q, f q) hWt (q', f' q') hVt hq' hf
  have hPen : penaltyIncrement d (W).supportSites q (f q) =
      penaltyIncrement d (V).supportSites q' (f' q') :=
    penaltyIncrement_on_match hR hR' d hr m hWt.1 hVt.1 hq' hf
  unfold WeightData.energy computedSpinIncrement guardedIncrement
  rw [ite_eq_left hWt, ite_eq_left hVt]
  change P.scale high *
      (Δ (W).supportSites q (f q) + penaltyIncrement d (W).supportSites q (f q)) =
    P.scale high *
      (Δ' (V).supportSites q' (f' q') + penaltyIncrement d (V).supportSites q' (f' q'))
  rw [hInc, hPen]

section Symmetry

variable {f : Site R R ≃ Site R R}
variable (hsym : TorusSymmetry f)

include hsym in
open HistoryObservationSymmetry in
private theorem penalty_perm (hR : 3 ≤ R) (q : Config (Site R R) n) :
    d.V (q ∘ f.symm) = d.V q := by
  obtain ⟨E, hE⟩ := exists_bondPerm hR f (SigmaModel.MovesMixture.torusSymmetry_siteDist hsym)
  unfold Tests.V
  rw [← Equiv.sum_comp E]
  simp only [chord_perm (hE _)]

/-- The symmetry of the computed increments gives the symmetry of the energy tests. -/
theorem computedAgree_of_symmetry (hP : P.Valid) (hτ : 0 < d.τ) (hs : |step| ≤ d.τ / 64)
    (hR : 3 ≤ R) (hr : 1 ≤ r)
    {C agr : ℝ} {s : ℕ} {U : Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement d.τ C agr s P.k r U Δ)
    (hI : ∀ (A : Finset (Site R R)) (y : Site R R), A ⊆ ball y P.k →
      ∀ z ∈ IncrementPairs (n := n) d.τ A r,
      Δ (A.map f.toEmbedding) (z.1 ∘ f.symm) (z.2 ∘ f.symm) = Δ A z.1 z.2) :
    ComputedAgree (b := b) (step := step) (Δ := Δ) (Δ' := Δ) (hn := hn) (y' := f y)
      (WindowIso.of_equiv f y (P.readSize d r Dsw high)
        (SigmaModel.MovesMixture.torusSymmetry_siteDist hsym)
        (fun a => SigmaModel.MovesMixture.torusSymmetry_siteMaxDist hsym a y)) := by
  intro q q' hq hW hV z t ht
  let Wf := P.weightData d b step r Dsw Δ high (f y)
  let T := WindowIso.of_equiv f y (P.readSize d r Dsw high)
    (SigmaModel.MovesMixture.torusSymmetry_siteDist hsym)
    (fun a => SigmaModel.MovesMixture.torusSymmetry_siteMaxDist hsym a y)
  let Q := fineFlow hn (W).cutoff z t q
  let v := q ∘ f.symm
  let Qv := fineFlow hn Wf.cutoff z t v
  let Q' := fineFlow hn Wf.cutoff z t q'
  have hQ : Qv = Q ∘ f.symm := by
    funext a
    obtain ⟨x, rfl⟩ := f.surjective a
    simp only [Qv, Q, v, fineFlow_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hη : Wf.cutoff (f x) = (W).cutoff x := by
      cases high
      · change logMoveCutoff _ _ _ = logMoveCutoff _ _ _
        rw [logMoveCutoff, logMoveCutoff, SigmaModel.MovesMixture.torusSymmetry_siteMaxDist hsym]
      · change massMoveCutoff _ _ _ = massMoveCutoff _ _ _
        rw [massMoveCutoff, massMoveCutoff, SigmaModel.MovesMixture.torusSymmetry_siteMaxDist hsym]
    rw [hη]
  have hv : ∀ x ∈ Wf.readSet, v x = q' x := by
    intro x hx
    let a := T.site.symm ⟨x, hx⟩
    have h := hq a
    have hfa : f a.val = x := congrArg Subtype.val (T.site.apply_symm_apply ⟨x, hx⟩)
    change q a.val = q' (f a.val) at h
    rw [← hfa]
    simpa only [v, Function.comp_apply, Equiv.symm_apply_apply] using h
  have htW := (W).incrementPairs_of_buffer hn hτ (P.cutoff_bounds high y)
    (P.cutoff_eq_zero hP high y) t (abs_of_step hs ht) q z hW
  have htV := Wf.incrementPairs_of_buffer hn hτ (P.cutoff_bounds high (f y))
    (P.cutoff_eq_zero hP high (f y)) t (abs_of_step hs ht) q' z hV
  have hvV : Wf.BufferGuard v := by
    intro e h₁ h₂
    have he₁ := hv e.1 (Wf.buffer_subset h₁)
    have he₂ := hv e.tip (Wf.buffer_subset h₂)
    simp only [chord, he₁, he₂]
    exact hV e h₁ h₂
  have htv := Wf.incrementPairs_of_buffer hn hτ (P.cutoff_bounds high (f y))
    (P.cutoff_eq_zero hP high (f y)) t (abs_of_step hs ht) v z hvV
  have hA : (W).supportSites ⊆ ball y P.k := Replace.Compare.ball_mono (P.radius_le hP high)
  have hA' : Wf.supportSites ⊆ ball (f y) P.k := Replace.Compare.ball_mono (P.radius_le hP high)
  have he := computedSpinIncrement_congr hΔ hA' hR hr htv.1 htV.1
    (fun x hx => by
      have hh := hv x (Wf.buffer_subset (nbhd_mono (Nat.le_succ _) hx))
      exact ⟨hh, by simp only [fineFlow_apply, hh]⟩)
  have hP' := congrArg (P.scale high * ·) he
  change (W).energy hn q z t = Wf.energy hn q' z t
  rw [← show Wf.energy hn v z t = Wf.energy hn q' z t from hP']
  have hI' := hI (W).supportSites y hA (q, Q) htW
  have hMap : (W).supportSites.map f.toEmbedding = Wf.supportSites :=
    (CompactSquareReplacement.symmetry_ball hsym y _).symm
  rw [hMap] at hI'
  have hpen : penaltyIncrement d (W).supportSites q Q =
      penaltyIncrement d Wf.supportSites v Qv := by
    rw [penaltyIncrement_eq d _ htW.1, penaltyIncrement_eq d _ htv.1]
    change d.V Q - d.V q = d.V Qv - d.V v
    rw [hQ, penalty_perm hsym hR Q, show d.V v = d.V q from penalty_perm hsym hR q]
  unfold WeightData.energy computedSpinIncrement guardedIncrement
  rw [ite_eq_left htW, ite_eq_left htv]
  change P.scale high * (Δ (W).supportSites q Q + penaltyIncrement d (W).supportSites q Q) =
    P.scale high * (Δ Wf.supportSites v Qv + penaltyIncrement d Wf.supportSites v Qv)
  rw [← hpen, hQ, hI']

end Symmetry

end
end SigmaModel.CompactObservationSelectors.SpinParameters
