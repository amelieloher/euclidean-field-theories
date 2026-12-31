module

public import SigmaModel.Proofs.Moves.ObservationSelectors.WindowGeometry
public import SigmaModel.Proofs.Moves.ObservationSelectors.SpinParameters

/-!
# Transport of the local guards
P2:L1726–1738, L1769.

The short-chord guards, high-flow square tests and truncated-energy switch
are all determined by the graph of the read window and its spins.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesMixture SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {R R' n : ℕ} [NeZero R] [NeZero R']
variable {P : SpinParameters} {d : Tests} {b step : ℝ} {r Dsw : ℕ} {high : Bool}
variable {y : Site R R} {y' : Site R' R'}
variable {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
variable {Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ}

local notation "W" => P.weightData d b step r Dsw Δ high y
local notation "V" => P.weightData d b step r Dsw Δ' high y'
local notation "S" => ball y (P.readSize d r Dsw high)
local notation "S'" => ball y' (P.readSize d r Dsw high)

variable (T : WindowIso y y' (P.readSize d r Dsw high))
variable (E : InnerBond (ball y (P.readSize d r Dsw high)) ≃
  InnerBond (ball y' (P.readSize d r Dsw high)))
variable (hE : ∀ e, Joins (E e).val
  (T.site ⟨e.val.1, e.2.1⟩).val (T.site ⟨e.val.tip, e.2.2⟩).val)

variable {q : Config (Site R R) n} {q' : Config (Site R' R') n}
  (hq : ∀ x : ball y (P.readSize d r Dsw high), q x.val = q' (T.site x).val)

omit [NeZero R] [NeZero R'] in
private theorem ends_prop {a : Site R R} {b : Site R R} {c : Site R' R'} {d : Site R' R'}
    {F : Site R R → Prop} {G : Site R' R' → Prop} {e : Bond R} {e' : Bond R'}
    (ha : e.1 = a) (hb : e.tip = b) (h : Joins e' c d) (h₁ : F a ↔ G c) (h₂ : F b ↔ G d) :
    (F e.1 ∧ F e.tip ↔ G e'.1 ∧ G e'.tip) ∧ (F e.1 ∨ F e.tip ↔ G e'.1 ∨ G e'.tip) := by
  rw [ha, hb]
  rcases h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · rw [h₃, h₄]
    exact ⟨and_congr h₁ h₂, or_congr h₁ h₂⟩
  · rw [h₃, h₄]
    exact ⟨(and_congr h₁ h₂).trans and_comm, (or_congr h₁ h₂).trans or_comm⟩

include hE hq in
theorem bufferGuard_match : (W).BufferGuard q ↔ (V).BufferGuard q' := by
  have hL :
      (W).BufferGuard q ↔ ∀ e : InnerBond S,
        e.val.1 ∈ neighbourhood (W).supportSites (r + 1) ∧
        e.val.tip ∈ neighbourhood (W).supportSites (r + 1) → chord q e.val ≤ d.τ / 20 := by
    refine ⟨fun h e he => h e.val he.1 he.2, fun h e a b => ?_⟩
    exact h ⟨e, (W).buffer_subset a, (W).buffer_subset b⟩ ⟨a, b⟩
  have hR :
      (V).BufferGuard q' ↔ ∀ e : InnerBond S',
        e.val.1 ∈ neighbourhood (V).supportSites (r + 1) ∧
        e.val.tip ∈ neighbourhood (V).supportSites (r + 1) → chord q' e.val ≤ d.τ / 20 := by
    refine ⟨fun h e he => h e.val he.1 he.2, fun h e a b => ?_⟩
    exact h ⟨e, (V).buffer_subset a, (V).buffer_subset b⟩ ⟨a, b⟩
  rw [hL, hR, ← E.forall_congr_right]
  refine forall_congr' fun e => ?_
  have haux (x : S) := T.aux_nbhd (P.radius high) (r + 1)
    (by unfold SpinParameters.readSize; omega) x
  have h := (ends_prop (F := fun x => x ∈ neighbourhood (ball y (P.radius high)) (r + 1))
    (G := fun x => x ∈ neighbourhood (ball y' (P.radius high)) (r + 1))
    (e := e.val) rfl rfl (hE e) (haux ⟨e.val.1, e.2.1⟩) (haux ⟨e.val.tip, e.2.2⟩)).1
  exact imp_congr h (by rw [chord_innerBond hq e (hE e)])

include hE hq in
theorem endpointGuard_match {z : Sph n} (hn : 3 ≤ n) :
    (∀ e : Incident (W).supportSites, chord q e.val ≤ d.τ / 20 ∧
      chord (fineFlow hn (W).cutoff z (W).time q) e.val ≤ 5 * d.τ / 64) ↔
    (∀ e : Incident (V).supportSites, chord q' e.val ≤ d.τ / 20 ∧
      chord (fineFlow hn (V).cutoff z (V).time q') e.val ≤ 5 * d.τ / 64) := by
  have hL : (∀ e : Incident (W).supportSites, chord q e.val ≤ d.τ / 20 ∧
      chord (fineFlow hn (W).cutoff z (W).time q) e.val ≤ 5 * d.τ / 64) ↔
      ∀ e : InnerBond S, e.val.1 ∈ (W).supportSites ∨ e.val.tip ∈ (W).supportSites →
        chord q e.val ≤ d.τ / 20 ∧
          chord (fineFlow hn (W).cutoff z (W).time q) e.val ≤ 5 * d.τ / 64 :=
    ⟨fun h e he => h ⟨e.val, he⟩, fun h e => h ⟨e.val, (W).ends_subset e.val e.2⟩ e.2⟩
  have hR : (∀ e : Incident (V).supportSites, chord q' e.val ≤ d.τ / 20 ∧
      chord (fineFlow hn (V).cutoff z (V).time q') e.val ≤ 5 * d.τ / 64) ↔
      ∀ e : InnerBond S', e.val.1 ∈ (V).supportSites ∨ e.val.tip ∈ (V).supportSites →
        chord q' e.val ≤ d.τ / 20 ∧
          chord (fineFlow hn (V).cutoff z (V).time q') e.val ≤ 5 * d.τ / 64 :=
    ⟨fun h e he => h ⟨e.val, he⟩, fun h e => h ⟨e.val, (V).ends_subset e.val e.2⟩ e.2⟩
  have hFlow (x : S) :
      fineFlow hn (W).cutoff z (W).time q x.val =
      fineFlow hn (V).cutoff z (V).time q' (T.site x).val := by
    rw [fineFlow_apply, fineFlow_apply, hq x]
    have hη : (W).cutoff x.val = (V).cutoff (T.site x).val := by
      cases high
      · change logMoveCutoff _ _ _ = logMoveCutoff _ _ _
        rw [logMoveCutoff, logMoveCutoff, T.maxDist]
      · change massMoveCutoff _ _ _ = massMoveCutoff _ _ _
        rw [massMoveCutoff, massMoveCutoff, T.maxDist]
    rw [hη]
    rfl
  rw [hL, hR, ← E.forall_congr_right]
  refine forall_congr' fun e => ?_
  have h := (ends_prop (F := fun x => x ∈ ball y (P.radius high))
    (G := fun x => x ∈ ball y' (P.radius high)) (e := e.val) rfl rfl (hE e)
    (T.square _ ⟨e.val.1, e.2.1⟩) (T.square _ ⟨e.val.tip, e.2.2⟩)).2
  exact imp_congr h (by rw [chord_innerBond hq e (hE e), chord_innerBond hFlow e (hE e)])

include hE hq in
theorem power_match {s : ℕ} (hs : s ≤ 4 * P.squareSide) :
    squarePower q y s = squarePower q' y' s :=
  squarePower_match E hE (Replace.Compare.ball_mono (by unfold SpinParameters.readSize; omega))
    (Replace.Compare.ball_mono (by unfold SpinParameters.readSize; omega)) (T.square _) hq

include hE hq in
theorem switch_match (a : ℝ) :
    (∀ x, siteDist x y ≤ Dsw → d.Ezero q x ≤ a) ↔
      (∀ x, siteDist x y' ≤ Dsw → d.Ezero q' x ≤ a) := by
  have hs : ∀ x, siteDist x y ≤ Dsw → x ∈ S := by
    intro x hx
    rw [CompactPass.mem_ball_iff, siteMaxDist_comm']
    exact ((siteMaxDist_le_siteDist x y).trans hx).trans (by unfold SpinParameters.readSize; omega)
  have hs' : ∀ x, siteDist x y' ≤ Dsw → x ∈ S' := by
    intro x hx
    rw [CompactPass.mem_ball_iff, siteMaxDist_comm']
    exact ((siteMaxDist_le_siteDist x y').trans hx).trans (by unfold SpinParameters.readSize; omega)
  let W0 : WeightData R n := P.weightData d 0 0 r Dsw (fun _ _ _ => (0 : ℝ)) high y
  let V0 : WeightData R' n := P.weightData d 0 0 r Dsw (fun _ _ _ => (0 : ℝ)) high y'
  have hOn (x : S) (hx : siteDist x.val y ≤ Dsw) : d.Ezero q x.val = d.Ezero q' (T.site x).val :=
    Ezero_match E hE d x T.dist
      ((W0 : WeightData R n).switch_bond_subset hx)
      (V0.switch_bond_subset (by
        change siteDist (T.site x).val y' ≤ Dsw
        rwa [T.dist_centre])) hq
  constructor
  · intro h x hx
    let v : S' := ⟨x, hs' x hx⟩
    let u := T.site.symm v
    have hu : T.site u = v := T.site.apply_symm_apply v
    have ht : siteDist u.val y ≤ Dsw := by rw [← T.dist_centre u, hu]; exact hx
    have h' := h u.val ht
    rwa [hOn u ht, hu] at h'
  · intro h x hx
    let u : S := ⟨x, hs x hx⟩
    rw [hOn u hx]
    exact h (T.site u).val (by rwa [T.dist_centre])

end
end SigmaModel.CompactObservationSelectors.SpinParameters


