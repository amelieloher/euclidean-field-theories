module

public import Phi44.Proofs.Foundations.GPPS.Support.DegreeBound

/-! # Recovering the preimage from an allocation of neighbors

The two currents are determined by the output, the joining vertex, the
vacated label and the subset of occupied neighbors that used to meet that
label. This allows unmarked branches at the joining vertex to be allocated
to either old component.
-/

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem current_recover {V : Type} [Fintype V] [DecidableEq V]
    (A B C : Finset V) {n m : Current V} {x y : V}
    (hx : x ∈ A) (hy : y ∉ A) (hx' : x ∈ B) (hy' : y ∉ B)
    (hn : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0)
    (hm : ∀ a ∈ B, ∀ b ∉ B, m s(a, b) = 0)
    (hdn : ∀ z, n s(z, z) = 0) (hdm : ∀ z, m s(z, z) = 0)
    (hGlue : gluedCurrent A x y n = gluedCurrent B x y m)
    (hLeft : ∀ z ∈ C, n s(x, z) = 0 ∧ m s(x, z) = 0)
    (hRight : ∀ z ∉ C, n s(y, z) = 0 ∧ m s(y, z) = 0) :
    n = m := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have he (a b : V) := congrArg (fun q : Current V => q s(a, b)) hGlue
  have hsame (z : V) (hzx : z ≠ x) (hzy : z ≠ y) :
      n s(x, z) = m s(x, z) ∧ n s(y, z) = m s(y, z) := by
    have hh := he x z
    rw [gluedCurrent_at_join A n hx hy hzx hzy hn,
      gluedCurrent_at_join B m hx' hy' hzx hzy hm] at hh
    by_cases hz : z ∈ C
    · obtain ⟨hl, hr⟩ := hLeft z hz
      exact ⟨hl.trans hr.symm, by simpa only [hl, hr, zero_add] using hh⟩
    · obtain ⟨hl, hr⟩ := hRight z hz
      exact ⟨by simpa only [hl, hr, add_zero] using hh, hl.trans hr.symm⟩
  have hAtX (z : V) : n s(x, z) = m s(x, z) := by
    rcases eq_or_ne z x with h | hzx
    · rw [h]; rw [hdn, hdm]
    · rcases eq_or_ne z y with h | hzy
      · rw [h]; rw [hn x hx y hy, hm x hx' y hy']
      · exact (hsame z hzx hzy).1
  have hAtY (z : V) : n s(y, z) = m s(y, z) := by
    rcases eq_or_ne z y with h | hzy
    · rw [h]; rw [hdn, hdm]
    · rcases eq_or_ne z x with h | hzx
      · rw [h]
        exact (show (s(x, y) : Edge V) = s(y, x) from Sym2.eq_swap) ▸ hAtX y
      · exact (hsame z hzx hzy).2
  ext b
  obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective b
  change n s(u, v) = m s(u, v)
  rcases eq_or_ne u x with h | hux
  · rw [h]; exact hAtX v
  rcases eq_or_ne u y with h | huy
  · rw [h]; exact hAtY v
  rcases eq_or_ne v x with h | hvx
  · rw [h]
    exact (show (s(x, u) : Edge V) = s(u, x) from Sym2.eq_swap) ▸ hAtX u
  rcases eq_or_ne v y with h | hvy
  · rw [h]
    exact (show (s(y, u) : Edge V) = s(u, y) from Sym2.eq_swap) ▸ hAtY u
  exact (gluedCurrent_away A n hux huy hvx hvy hn).symm.trans
    ((he u v).trans (gluedCurrent_away B m hux huy hvx hvy hm))

public theorem gluedPair_recover {V : Type} [Fintype V] [DecidableEq V]
    (A B : Finset V) {q r : CurrentPair V} {x y : V}
    (hx : x ∈ A) (hy : y ∉ A) (hx' : x ∈ B) (hy' : y ∉ B)
    (hn : ∀ a ∈ A, ∀ b ∉ A, q.1 s(a, b) = 0 ∧ q.2 s(a, b) = 0)
    (hm : ∀ a ∈ B, ∀ b ∉ B, r.1 s(a, b) = 0 ∧ r.2 s(a, b) = 0)
    (hdq : ∀ z, q.1 s(z, z) = 0 ∧ q.2 s(z, z) = 0)
    (hdr : ∀ z, r.1 s(z, z) = 0 ∧ r.2 s(z, z) = 0)
    (hGlue : gluedPair A x y q = gluedPair B x y r)
    (hCode : occupiedNeighbors (q.1 + q.2) y = occupiedNeighbors (r.1 + r.2) y) :
    q = r := by
  let C := occupiedNeighbors (q.1 + q.2) y
  have hout (z : V) (hz : z ∈ C) : z ∉ A ∧ z ∉ B := by
    have hzq := (mem_occupiedNeighbors.mp hz).2
    have hzr := (mem_occupiedNeighbors.mp (hCode ▸ (show z ∈ occupiedNeighbors (q.1 + q.2) y from hz))).2
    constructor
    · intro ha
      obtain ⟨h₁, h₂⟩ := hn z ha y hy
      have hh : (q.1 + q.2) s(y, z) = 0 := by
        rw [show (s(y, z) : Edge V) = s(z, y) from Sym2.eq_swap, Finsupp.add_apply, h₁, h₂, add_zero]
      exact (Nat.ne_of_gt hzq) hh
    · intro hb
      obtain ⟨h₁, h₂⟩ := hm z hb y hy'
      have hh : (r.1 + r.2) s(y, z) = 0 := by
        rw [show (s(y, z) : Edge V) = s(z, y) from Sym2.eq_swap, Finsupp.add_apply, h₁, h₂, add_zero]
      exact (Nat.ne_of_gt hzr) hh
  have hcq (z : V) (hz : z ∉ C) : q.1 s(y, z) = 0 ∧ q.2 s(y, z) = 0 := by
    by_cases he : z = y
    · exact he.symm ▸ hdq y
    · have hnot := fun hp : 0 < (q.1 + q.2) s(y, z) => hz (mem_occupiedNeighbors.mpr ⟨he, hp⟩)
      exact Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hnot)
  have hcr (z : V) (hz : z ∉ C) : r.1 s(y, z) = 0 ∧ r.2 s(y, z) = 0 := by
    by_cases he : z = y
    · exact he.symm ▸ hdr y
    · have hnot (hp : 0 < (r.1 + r.2) s(y, z)) : False :=
        hz (show z ∈ occupiedNeighbors (q.1 + q.2) y from
          hCode.symm ▸ (mem_occupiedNeighbors.mpr ⟨he, hp⟩))
      exact Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hnot)
  apply Prod.ext
  · exact current_recover A B C hx hy hx' hy' (fun a ha b hb => (hn a ha b hb).1)
      (fun a ha b hb => (hm a ha b hb).1) (fun z => (hdq z).1) (fun z => (hdr z).1)
      (congrArg Prod.fst hGlue)
      (fun z hz => ⟨(hn x hx z (hout z hz).1).1, (hm x hx' z (hout z hz).2).1⟩)
      (fun z hz => ⟨(hcq z hz).1, (hcr z hz).1⟩)
  · exact current_recover A B C hx hy hx' hy' (fun a ha b hb => (hn a ha b hb).2)
      (fun a ha b hb => (hm a ha b hb).2) (fun z => (hdq z).2) (fun z => (hdr z).2)
      (congrArg Prod.snd hGlue)
      (fun z hz => ⟨(hn x hx z (hout z hz).1).2, (hm x hx' z (hout z hz).2).2⟩)
      (fun z hz => ⟨(hcq z hz).2, (hcr z hz).2⟩)

public theorem gluedPair_neighbor_subset {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (q : CurrentPair V) {x y : V} (hx : x ∈ A) (hy : y ∉ A)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, (q.1 + q.2) s(a, b) = 0) :
    occupiedNeighbors (q.1 + q.2) y ⊆
      occupiedNeighbors ((gluedPair A x y q).1 + (gluedPair A x y q).2) x := by
  intro z hz
  obtain ⟨hzy, hp⟩ := mem_occupiedNeighbors.mp hz
  have hzx : z ≠ x := by
    intro h
    have he := hcut x hx y hy
    rw [h, show (s(y, x) : Edge V) = s(x, y) from Sym2.eq_swap] at hp
    exact (Nat.ne_of_gt hp) he
  refine mem_occupiedNeighbors.mpr ⟨hzx, ?_⟩
  rw [gluedPair_add, gluedCurrent_at_join A (q.1 + q.2) hx hy hzx hzy hcut]
  exact hp.trans_le (Nat.le_add_left _ _)

end Phi44.Proofs.GPPSSupport
