module

public import SigmaModel.Proofs.Hist.TerminalMatch.Assemble
public import SigmaModel.Proofs.Hist.TerminalMatch.Cutoff

/-!
# HistoryTerminalMatch: the matched rules of the last stage (P2:L1463, L1769, L5821–5823)

Bonds correspond by the translation of the match. The terminal intervals are respected by
hypothesis, so the prescribed passes agree on agreeing states; the cutoffs agree by
`cutoff_match`; everything about the rules then follows from their agreement near one bond.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

/-- A bond and its partner lie in the inner halves together, and their ends correspond. -/
private theorem HistoryTerminalMatch.bond_pair {R R' l : ℕ} [NeZero R] [NeZero R']
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} (m : Match A A' l)
    (hm : m.sameGrid = false) (hR : 3 ≤ R') (e : Bond R) (e' : Bond R') (hdir : e'.2 = e.2)
    (h1 : e.1 ∈ neighbourhood A l) (hbase : (m.equiv ⟨e.1, h1⟩).val = e'.1)
    (hin : ({e.1, e.tip} : Finset (Site R R)) ⊆ neighbourhood A (l / 2) ∨
      ({e'.1, e'.tip} : Finset (Site R' R')) ⊆ neighbourhood A' (l / 2)) :
    ({e.1, e.tip} : Finset (Site R R)) ⊆ neighbourhood A (l / 2) ∧
      ({e'.1, e'.tip} : Finset (Site R' R')) ⊆ neighbourhood A' (l / 2) ∧
      (∃ h2 : e.tip ∈ neighbourhood A l, (m.equiv ⟨e.tip, h2⟩).val = e'.tip) ∧
      ∀ x : neighbourhood A l, x.val ∈ ({e.1, e.tip} : Finset (Site R R)) ↔
        (m.equiv x).val ∈ ({e'.1, e'.tip} : Finset (Site R' R')) := by
  have half : ∀ x : neighbourhood A l, x.val ∈ neighbourhood A (l / 2) ↔
      (m.equiv x).val ∈ neighbourhood A' (l / 2) :=
    fun x => match_nbhd_iff m (Nat.div_le_self l 2) x
  have htip' : e'.tip = e'.1 + step R' R' e.2 := by rw [← hdir]; rfl
  have base : e.1 ∈ neighbourhood A (l / 2) ↔ e'.1 ∈ neighbourhood A' (l / 2) := by
    rw [← hbase]; exact half ⟨e.1, h1⟩
  have key : ∃ h2 : e.tip ∈ neighbourhood A l, (m.equiv ⟨e.tip, h2⟩).val = e'.tip ∧
      e.tip ∈ neighbourhood A (l / 2) ∧ e.1 ∈ neighbourhood A (l / 2) := by
    rcases hin with hin | hin
    · have b1 := hin (Finset.mem_insert_self _ _)
      have b2 := hin (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h2 : e.tip ∈ neighbourhood A l := nbhd_mono (Nat.div_le_self l 2) b2
      refine ⟨h2, ?_, b2, b1⟩
      rw [HistoryTerminalMatch.equiv_step m hm ⟨e.1, h1⟩ ⟨e.tip, h2⟩ e.2 rfl, hbase, htip']
    · have b1 := hin (Finset.mem_insert_self _ _)
      have b2 := hin (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h2' : e'.tip ∈ neighbourhood A' l := nbhd_mono (Nat.div_le_self l 2) b2
      let z := m.equiv.symm ⟨e'.tip, h2'⟩
      have hmz : (m.equiv z).val = e'.tip := by simp [z]
      have hz : z.val = e.tip :=
        HistoryTerminalMatch.step_of_equiv_step m hm hR ⟨e.1, h1⟩ z e.2
          (by rw [hmz, hbase, htip'])
      have h2 : e.tip ∈ neighbourhood A l := hz ▸ z.property
      have hz' : z = ⟨e.tip, h2⟩ := Subtype.ext hz
      rw [hz'] at hmz
      refine ⟨h2, hmz, ?_, base.mpr b1⟩
      exact (half ⟨e.tip, h2⟩).mpr (by rw [hmz]; exact b2)
  obtain ⟨h2, htip, c2, c1⟩ := key
  refine ⟨?_, ?_, ⟨h2, htip⟩, fun x => ?_⟩
  · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨c1, c2⟩
  · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, ← htip]
    exact ⟨base.mp c1, (half ⟨e.tip, h2⟩).mp c2⟩
  · have iff (y : neighbourhood A l) : x.val = y.val ↔ (m.equiv x).val = (m.equiv y).val :=
      ⟨fun h => by rw [Subtype.ext h],
        fun h => congrArg Subtype.val (m.equiv.injective (Subtype.ext h))⟩
    rw [Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton,
      ← hbase, ← htip]
    exact or_congr (iff ⟨e.1, h1⟩) (iff ⟨e.tip, h2⟩)

/-- The terminal pass agrees on matched bonds whose intervals correspond. -/
private theorem HistoryTerminalMatch.pass_eq {n R R' : ℕ} {mesh : ℕ} {a₁ a₂ : ℝ}
    {cut : PassProfile 1 2} {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    {e : Bond R} {e' : Bond R'} (hdir : e'.2 = e.2) (h1 : q e.1 = q' e'.1)
    (h2 : q e.tip = q' e'.tip)
    (ax1 : e.1.1.val ∈ terminalAxis mesh R ↔ e'.1.1.val ∈ terminalAxis mesh R')
    (ax2 : e.1.2.val ∈ terminalAxis mesh R ↔ e'.1.2.val ∈ terminalAxis mesh R') :
    terminalPass mesh a₁ a₂ cut q e = terminalPass mesh a₁ a₂ cut q' e' := by
  have hc : chord q e = chord q' e' := by unfold chord; rw [h1, h2]
  have ha : (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis mesh R ↔
      (if e'.2 = 0 then e'.1.2.val else e'.1.1.val) ∈ terminalAxis mesh R' := by
    rw [hdir]
    split
    · exact ax2
    · exact ax1
  unfold terminalPass
  rw [hc]
  exact congrArg (fun a => cut.f (mesh * chord q' e' / a)) (if_congr ha rfl rfl)

theorem HistoryTerminalMatch.proof : HistoryTerminalMatch.Stmt := by
  intro n _ t _ cut a₂ _
  refine ⟨20 + 4 * (t.rcut + 1), by omega, ?_⟩
  intro k D b B _ _ R R' _ _ hR hR' U U' rules rules' hF hF' hpaths hEM E E' budget cap
    budget' cap' A A' l _ hl m hm hax p
  have hl' : 20 * (D + 1) ≤ l :=
    (Nat.mul_le_mul_right (D + 1) (by omega : 20 ≤ 20 + 4 * (t.rcut + 1))).trans hl
  refine HistoryTerminalMatch.assemble (s := 10 * (D + 1))
    (terminalData t U b rules E budget cap) (terminalData t U' b rules' E' budget' cap') p
    (fun e : Bond R => {e.1, e.tip}) (fun e : Bond R' => {e.1, e.tip})
    (B := B) (fun j => (hF.2.1 j).2.1) (fun j => (hF'.2.1 j).2.1) hpaths
    (fun j => (hF.2.1 j).2.2.2.2.2.2.2.2.2.2.1)
    (fun j => (hF'.2.1 j).2.2.2.2.2.2.2.2.2.2.1)
    (by omega)
    (fun j j' => j'.2 = j.2 ∧ ∃ h : j.1 ∈ neighbourhood A l, (m.equiv ⟨j.1, h⟩).val = j'.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun y => y.val.elim)
  · intro j hj
    have h : j.1 ∈ neighbourhood A l :=
      nbhd_mono (Nat.div_le_self l 2) (hj (Finset.mem_insert_self _ _))
    exact ⟨((m.equiv ⟨j.1, h⟩).val, j.2), rfl, h, rfl⟩
  · intro j' hj'
    have h : j'.1 ∈ neighbourhood A' l :=
      nbhd_mono (Nat.div_le_self l 2) (hj' (Finset.mem_insert_self _ _))
    exact ⟨((m.equiv.symm ⟨j'.1, h⟩).val, j'.2), rfl, (m.equiv.symm ⟨j'.1, h⟩).property,
      by simp⟩
  · rintro j j' k' ⟨d1, _, e1⟩ ⟨d2, _, e2⟩
    exact Prod.ext (e1.symm.trans e2) (d1.trans d2.symm)
  · rintro j k j' ⟨d1, h1, e1⟩ ⟨d2, h2, e2⟩
    have := m.equiv.injective (Subtype.ext (e1.trans e2.symm))
    exact Prod.ext (congrArg Subtype.val this) (d1.symm.trans d2)
  · rintro j j' ⟨hdir, h1, hbase⟩ hin
    obtain ⟨c1, c2, -, c3⟩ :=
      HistoryTerminalMatch.bond_pair m hm (by omega) j j' hdir h1 hbase hin
    exact ⟨c1, c2, c3⟩
  · rintro j j' ⟨hdir, h1, hbase⟩ hj m₁ p₁ hg _ hfine _
    obtain ⟨-, -, ⟨h2, htip⟩, -⟩ :=
      HistoryTerminalMatch.bond_pair m hm (by omega) j j' hdir h1 hbase (Or.inl hj)
    refine hEM j j' _ le_rfl (Finset.insert_nonempty _ _) m₁ (hg.trans hm) p₁
      fun r r' hr => ?_
    have at_end (x : Site R R) (hx : x ∈ ({j.1, j.tip} : Finset (Site R R)))
        (h : x ∈ neighbourhood A l) : r.1 x = r'.1 (m.equiv ⟨x, h⟩).val := by
      have hself : x ∈ neighbourhood ({j.1, j.tip} : Finset (Site R R)) (10 * (D + 1)) :=
        mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
      refine (hr.1 ⟨x, hself⟩).trans (congrArg r'.1 ?_)
      exact (hfine ⟨x, hself⟩ h).trans (p.fine_block ⟨x, h⟩)
    have q1 := at_end j.1 (Finset.mem_insert_self _ _) h1
    have q2 := at_end j.tip (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h2
    rw [hbase] at q1
    rw [htip] at q2
    have ax := hax ⟨j.1, h1⟩
    rw [hbase] at ax
    exact HistoryTerminalMatch.pass_eq hdir q1 q2 ax.1 ax.2
  · intro x hb
    have hx : x.val ∈ neighbourhood A l := x.property
    have he : (p.fine x).val = (m.equiv ⟨x.val, hx⟩).val := p.fine_block x
    change (ball x.val (t.rcut + 1) ⊆ neighbourhood A l ∨
      ball (p.fine x).val (t.rcut + 1) ⊆ neighbourhood A' l) at hb
    rw [he] at hb
    obtain ⟨c1, c2, c3, c4⟩ :=
      HistoryTerminalMatch.cutoff_match m hm t (by omega) ⟨x.val, hx⟩ hb
    refine ⟨c1, ?_, ?_, fun r r' hr => ?_⟩
    · change ball (p.fine x).val (t.rcut + 1) ⊆ neighbourhood A' l
      rw [he]
      exact c2
    · intro y
      change y.val ∈ ball x.val (t.rcut + 1) ↔
        (m.equiv y).val ∈ ball (p.fine x).val (t.rcut + 1)
      rw [he]
      exact c3 y
    · change t.χ r.1 x.val = t.χ r'.1 (p.fine x).val
      rw [he]
      exact c4 r.1 r'.1 fun y =>
        (hr.1 ⟨y.val, y.property⟩).trans (congrArg r'.1 (p.fine_block ⟨y.val, y.property⟩))

end SigmaModel

end
