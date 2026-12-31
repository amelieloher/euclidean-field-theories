module

public import SigmaModel.Statements.Stiff.MatchedEnergyParts
import SigmaModel.Proofs.Hist.TerminalMatch.PatchRestrict
import SigmaModel.Proofs.Stiff.MatchRestriction.Walk
import Mathlib.Tactic.FinCases

/-!
# `MatchRestriction`: a match restricts to a smaller changed set

Target: `MatchRestriction.Stmt` (Paper 2, P2:L1769, L1976–1980).

A shortest path from `B` of length at most `s` stays in the `s`-neighbourhood of `B`, hence in the
patch, and the match transports neighbours. So the match and its inverse keep the
`s`-neighbourhoods of `B` and `B'`. In a transformed axis every point of the patch has its
coordinate in `[1, R - 2]`, and `s` steps from a point of `B` in both directions give the margins.
-/

public section

open SigmaModel.Compact

namespace SigmaModel

namespace MatchRestriction

/-- A site whose `s`-ball avoids the cut in one axis keeps the margin `s` there. -/
private theorem margin_of_ball {R s : ℕ} [NeZero R] (x : Site R R) (j : Fin 2)
    (h : ∀ z : Site R R, siteDist z x ≤ s →
      1 ≤ (![z.1.val, z.2.val] : Fin 2 → ℕ) j ∧
        (![z.1.val, z.2.val] : Fin 2 → ℕ) j + 2 ≤ R) :
    s + 1 ≤ (![x.1.val, x.2.val] : Fin 2 → ℕ) j ∧
      (![x.1.val, x.2.val] : Fin 2 → ℕ) j + s + 2 ≤ R := by
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
    exact val_margin_of_forall_near x.1 s fun w hw => h (w, x.2) (by simpa [siteDist] using hw)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    exact val_margin_of_forall_near x.2 s fun w hw => h (x.1, w) (by simpa [siteDist] using hw)

/-- A patch about sites with margin `l` does not meet the cut. -/
private theorem patch_interior {R l : ℕ} [NeZero R] {A : Finset (Site R R)} (j : Fin 2)
    (h : ∀ a ∈ A, l + 1 ≤ (![a.1.val, a.2.val] : Fin 2 → ℕ) j ∧
      (![a.1.val, a.2.val] : Fin 2 → ℕ) j + l + 2 ≤ R)
    {z : Site R R} (hz : z ∈ neighbourhood A l) :
    1 ≤ (![z.1.val, z.2.val] : Fin 2 → ℕ) j ∧
      (![z.1.val, z.2.val] : Fin 2 → ℕ) j + 2 ≤ R := by
  obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hz
  have h' := h a ha
  unfold siteDist at hd
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at h' ⊢
    have := HistoryTerminalMatch.val_near (q := l) (u := z.1) (v := a.1)
      (by omega) (by omega) (by omega)
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h' ⊢
    have := HistoryTerminalMatch.val_near (q := l) (u := z.2) (v := a.2)
      (by omega) (by omega) (by omega)
    omega

/-- The margins of `B`, from the margins of `A` and `neighbourhood B s ⊆ neighbourhood A l`. -/
private theorem margin_restrict {R l s : ℕ} [NeZero R] {A B : Finset (Site R R)}
    (hsub : neighbourhood B s ⊆ neighbourhood A l) (j : Fin 2)
    (h : ∀ a ∈ A, l + 1 ≤ (![a.1.val, a.2.val] : Fin 2 → ℕ) j ∧
      (![a.1.val, a.2.val] : Fin 2 → ℕ) j + l + 2 ≤ R)
    {x : Site R R} (hx : x ∈ B) :
    s + 1 ≤ (![x.1.val, x.2.val] : Fin 2 → ℕ) j ∧
      (![x.1.val, x.2.val] : Fin 2 → ℕ) j + s + 2 ≤ R :=
  margin_of_ball x j fun _ hz => patch_interior j h (hsub (mem_nbhd.mpr ⟨x, hx, hz⟩))

end MatchRestriction

open MatchRestriction in
/-- A match about `A` gives a match about any set `B` whose neighbourhood of radius `s` lies in the
patch (P2:L1769, L1976–1980). -/
theorem MatchRestriction.proof : MatchRestriction.Stmt := by
  classical
  intro R R' _ _ A A' l m B B' s h1 h2 h3
  have hmem0 : ∀ {N : ℕ} [NeZero N] {D : Finset (Site N N)}, ∀ b ∈ D, b ∈ neighbourhood D 0 :=
    fun b hb => mem_nbhd.mpr ⟨b, hb, by simp [siteDist]⟩
  have fwd := HistoryTerminalMatch.dist_le_of_adj (A := B) (l := s)
    (fun x => m.equiv ⟨x.val, h1 x.2⟩) (fun x y h => (m.adjacency _ _).mpr h)
  have bwd := HistoryTerminalMatch.dist_le_of_adj (A := B') (l := s)
    (fun y => m.equiv.symm ⟨y.val, h2 y.2⟩) (fun x y h => by
      have := m.adjacency (m.equiv.symm ⟨x.val, h2 x.2⟩) (m.equiv.symm ⟨y.val, h2 y.2⟩)
      simp only [Equiv.apply_symm_apply] at this
      exact this.mp h)
  have key : ∀ x : neighbourhood A l, x.val ∈ neighbourhood B s ↔
      (m.equiv x).val ∈ neighbourhood B' s := by
    intro x
    constructor
    · intro hx
      obtain ⟨b, hb, hd⟩ := mem_nbhd.mp hx
      obtain ⟨_, hb', h⟩ := fwd s 0 x.val b (hmem0 b hb) (by omega) hd
      exact mem_nbhd.mpr ⟨_, (h3 ⟨b, h1 hb'⟩).mp hb, h⟩
    · intro hx
      obtain ⟨b, hb, hd⟩ := mem_nbhd.mp hx
      obtain ⟨_, hb', h⟩ := bwd s 0 _ b (hmem0 b hb) (by omega) hd
      refine mem_nbhd.mpr ⟨(m.equiv.symm ⟨b, h2 hb'⟩).val,
        (h3 _).mpr (by rw [Equiv.apply_symm_apply]; exact hb), ?_⟩
      simpa using h
  let e : neighbourhood B s ≃ neighbourhood B' s :=
    { toFun := fun x => ⟨(m.equiv ⟨x.val, h1 x.2⟩).val, (key _).mp x.2⟩
      invFun := fun y => ⟨(m.equiv.symm ⟨y.val, h2 y.2⟩).val, (key _).mpr (by
        rw [Equiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  refine ⟨⟨e, fun x => h3 ⟨x.val, h1 x.2⟩, fun x y => m.adjacency _ _, m.sign, m.shift,
    m.sign_ok, m.sameGrid, m.same_side, m.cross, fun x => m.coordinate ⟨x.val, h1 x.2⟩, ?_, ?_⟩,
    rfl, rfl, rfl, fun x h => rfl⟩
  · intro x hx j hj
    exact margin_restrict h1 j (fun a ha => m.margin a ha j hj) hx
  · intro y hy j hs ht
    exact margin_restrict h2 j (fun a ha => m.target_margin a ha j hs ht) hy

end SigmaModel
