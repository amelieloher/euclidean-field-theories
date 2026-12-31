module

public import SigmaModel.Statements.Stiff.GridParts
public import SigmaModel.Proofs.Hist.PatchMatch.Proof
public import SigmaModel.Proofs.Moves.PatchLift.Proof

/-!
# `MatchedPatch` (Paper 2, P2:L973–978, L2764–2766)

The match is restricted to half its margin about the changed set, with `HistoryPatchMatch`
applied to the changed set itself; the set on the other side is then the other changed set.
On an axis which is moved (or across two grids) the old margin keeps every block of the smaller
patch beyond the remainder, so all matched intervals have equal widths, and
`CompactMovePatchLift` lifts the match to the fine sites.
-/

public section

open SigmaModel.Compact

namespace SigmaModel

namespace MatchedPatch

/-- A coordinate near one which is at least `q` away from both ends is nearby as a natural
number. -/
private theorem val_near {R q : ℕ} [NeZero R] {u v : ZMod R}
    (h : (u - v).valMinAbs.natAbs ≤ q) (h1 : q ≤ v.val) (h2 : v.val + q < R) :
    v.val ≤ u.val + q := by
  set w := (u - v).valMinAbs with hw
  have hu : u = (((v.val : ℤ) + w : ℤ) : ZMod R) := by
    push_cast
    rw [hw, ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]
    ring
  have hval : (u.val : ℤ) = (v.val : ℤ) + w := by
    conv_lhs => rw [hu]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- A block within `s / 2` of a block with margin `s` lies beyond `s / 2`, on either axis. -/
private theorem coord_far {R s : ℕ} [NeZero R] {x a : Site R R} (hd : siteDist x a ≤ s / 2)
    (j : Fin 2)
    (h : s + 1 ≤ (![a.1.val, a.2.val] : Fin 2 → ℕ) j ∧
      (![a.1.val, a.2.val] : Fin 2 → ℕ) j + s + 2 ≤ R) :
    s / 2 ≤ if j = 0 then x.1.val else x.2.val := by
  unfold siteDist at hd
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at h
    simp only [Fin.zero_eta, Fin.isValue, ite_true]
    have := val_near (R := R) (q := s / 2) (u := x.1) (v := a.1)
      (by omega) (by omega) (by omega)
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    have := val_near (R := R) (q := s / 2) (u := x.2) (v := a.2)
      (by omega) (by omega) (by omega)
    omega

/-- The match of half the margin about the same changed sets. -/
private theorem restrict {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {s : ℕ} (m : Match A A' s) :
    ∃ m' : Match A A' (s / 2), m'.sameGrid = m.sameGrid ∧ m'.sign = m.sign ∧
      m'.shift = m.shift ∧
      ∀ x : neighbourhood A (s / 2), ∃ h : x.val ∈ neighbourhood A s,
        (m'.equiv x).val = (m.equiv ⟨x.val, h⟩).val := by
  have mem : ∀ {N : ℕ} [NeZero N] (B : Finset (Site N N)) (t : ℕ), ∀ b ∈ B,
      b ∈ neighbourhood B t := fun B t b hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, by simp [siteDist]⟩
  obtain ⟨F, m', -, hg, hsign, hshift, hsub, -, heq⟩ :=
    HistoryPatchMatch.proof R R' A A' s m A (s / 2) (fun a ha => mem A _ a ha) (by omega)
  have hF : F = A' := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := m'.equiv.surjective ⟨z, mem F _ z hz⟩
      have hxA : x.val ∈ A := (m'.changed x).mpr (by rw [hx]; exact hz)
      have h1 := (m.changed ⟨x.val, hsub x.property⟩).mp hxA
      rw [← heq x (hsub x.property), hx] at h1
      exact h1
    · intro hz
      obtain ⟨x, hx⟩ := m.equiv.surjective ⟨z, mem A' _ z hz⟩
      have hxA : x.val ∈ A := (m.changed x).mpr (by rw [hx]; exact hz)
      have h1 := (m'.changed ⟨x.val, mem A _ _ hxA⟩).mp hxA
      rw [heq _ x.property] at h1
      change (m.equiv x).val ∈ F at h1
      rwa [hx] at h1
  subst hF
  exact ⟨m', hg, hsign, hshift, fun x => ⟨hsub x.property, heq x _⟩⟩

end MatchedPatch

open MatchedPatch in
/-- A match of coarse blocks contains a match of half the margin, with the same changed sets,
which lifts to the fine sites with their offsets (P2:L973–978, L2764–2766). -/
theorem MatchedPatch.proof : MatchedPatch.Stmt := by
  intro g g' hg hg' hL A A' s m _ hs hsame hcross
  obtain ⟨m', hgrid, hsign, hshift, heq⟩ := restrict m
  refine ⟨m', hgrid, fun n V V' h x => ?_, ?_⟩
  · obtain ⟨hx, he⟩ := heq x
    rw [he]
    exact h ⟨x.val, hx⟩
  refine CompactMovePatchLift.proof g g' hg hg' hL A A' (s / 2) m'
    (fun h => (hsame (hgrid ▸ h)).1) (fun Y j => ?_)
  -- an axis which is moved keeps both blocks beyond the remainders
  have hrem : g.remainder < g.L := hg.2.2.2.1
  have far : m'.sign j ≠ 1 ∨ m'.shift j ≠ 0 ∨ m'.sameGrid = false →
      (g.remainder ≤ if j = 0 then Y.val.1.val else Y.val.2.val) ∧
      (g'.remainder ≤ if j = 0 then (m'.equiv Y).val.1.val else (m'.equiv Y).val.2.val) := by
    intro hmov
    rw [hsign, hshift, hgrid] at hmov
    have hmov' : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0 :=
      hmov.elim (fun h => .inr (.inl h)) (fun h => h.elim (fun h => .inr (.inr h)) .inl)
    obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp Y.property
    have h1 := coord_far hd j (m.margin a ha j hmov')
    refine ⟨by omega, ?_⟩
    cases hm : m.sameGrid
    · rw [hcross hm]
      exact Nat.zero_le _
    · have hne : m.sign j ≠ 1 ∨ m.shift j ≠ 0 :=
        hmov'.resolve_left (by simp [hm])
      obtain ⟨-, a', ha', hd'⟩ := Finset.mem_filter.mp (m'.equiv Y).property
      have h2 := coord_far hd' j (m.target_margin a' ha' j hm hne)
      have hr : g'.remainder = g.remainder := by
        obtain ⟨hf, hc⟩ := hsame hm
        simp only [Grid.remainder, hf, hc, hL]
      omega
  by_cases hmov : m'.sign j ≠ 1 ∨ m'.shift j ≠ 0 ∨ m'.sameGrid = false
  · obtain ⟨h1, h2⟩ := far hmov
    refine ⟨?_, fun _ => ⟨h1, h2⟩⟩
    simp only [Grid.width, ite_eq_right (not_lt.mpr h1), ite_eq_right (not_lt.mpr h2), hL]
  · refine ⟨?_, fun h => absurd h hmov⟩
    simp only [not_or, not_not, Bool.not_eq_false] at hmov
    obtain ⟨h1, h2, h3⟩ := hmov
    have hr : g'.remainder = g.remainder := by
      obtain ⟨hf, hc⟩ := hsame (hgrid ▸ h3)
      simp only [Grid.remainder, hf, hc, hL]
    have hy : (if j = 0 then (m'.equiv Y).val.1.val else (m'.equiv Y).val.2.val) =
        if j = 0 then Y.val.1.val else Y.val.2.val := by
      have h := m'.coordinate Y j
      simp only [h3, ite_true, h1, h2, one_mul, add_zero] at h
      fin_cases j
      all_goals
        simp at h ⊢
        rw [← ZMod.natCast_val, ← ZMod.natCast_val] at h
        exact_mod_cast h
    simp only [Grid.width, hy, hr, hL]

end SigmaModel
