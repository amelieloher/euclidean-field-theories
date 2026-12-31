module

public import SigmaModel.Statements.Hist.Matches
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Ends.Geometry
import Mathlib.Tactic.FinCases

/-!
# Restriction of a match to a set in its inner half, P2:L1769, L2139

A match of the neighbourhoods of two arbitrary sets restricts to a match about any set in the
inner half, at a radius which keeps the neighbourhood inside. Used for HistoryTerminalMatch.


-/

public section

open SigmaModel.Compact

namespace SigmaModel.HistoryTerminalMatch

/-- Representatives of nearby residues are near, away from the cut. -/
theorem val_near {R q : ℕ} [NeZero R] {u v : ZMod R} (h : (u - v).valMinAbs.natAbs ≤ q)
    (h1 : q ≤ v.val) (h2 : v.val + q < R) : v.val ≤ u.val + q ∧ u.val ≤ v.val + q := by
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

/-- A bijection which keeps neighbours does not increase distances inside the domain. -/
theorem dist_le_of_adj {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {N' : Finset (Site R' R')} {l : ℕ} (e : neighbourhood A l → N')
    (hadj : ∀ x y : neighbourhood A l, siteDist x.val y.val = 1 →
      siteDist (e x).val (e y).val = 1) :
    ∀ (k j : ℕ) (x f : Site R R), f ∈ neighbourhood A j → j + k ≤ l → siteDist x f ≤ k →
      ∃ (hx : x ∈ neighbourhood A l) (hf : f ∈ neighbourhood A l),
        siteDist (e ⟨x, hx⟩).val (e ⟨f, hf⟩).val ≤ k := by
  intro k
  induction k with
  | zero =>
    intro j x f hf hj hd
    obtain rfl : x = f := (Bg.PathGeometry.dist_zero_iff _ _).mp (Nat.le_zero.mp hd)
    have hx : x ∈ neighbourhood A l := nbhd_mono (by omega) hf
    refine ⟨hx, hx, ?_⟩
    simp [siteDist]
  | succ k ih =>
    intro j x f hf hj hd
    rcases Nat.lt_or_ge k (siteDist x f) with h | h
    · have hxf : x ∈ neighbourhood ({f} : Finset (Site R R)) (k + 1) :=
        mem_nbhd.mpr ⟨f, Finset.mem_singleton_self f, hd⟩
      have hnot : x ∉ neighbourhood ({f} : Finset (Site R R)) k := fun hc => by
        obtain ⟨y, hy, hdy⟩ := mem_nbhd.mp hc
        obtain rfl := Finset.mem_singleton.mp hy
        omega
      obtain ⟨z, hz, h1⟩ := nbhd_succ hxf hnot
      have h2 : siteDist z f ≤ k := by
        obtain ⟨y, hy, hdy⟩ := mem_nbhd.mp hz
        obtain rfl := Finset.mem_singleton.mp hy
        exact hdy
      obtain ⟨hz', hf', h3⟩ := ih j z f hf (by omega) h2
      have hx : x ∈ neighbourhood A l :=
        nbhd_mono (by omega) (nbhd_of_dist (t := k + 1) hf hd)
      refine ⟨hx, hf', ?_⟩
      have h4 := hadj ⟨x, hx⟩ ⟨z, hz'⟩ h1
      have h5 := CompactLocalCentres.siteDist_triangle (e ⟨x, hx⟩).val
        (e ⟨z, hz'⟩).val (e ⟨f, hf'⟩).val
      omega
    · obtain ⟨h1, h2, h3⟩ := ih j x f hf (by omega) h
      exact ⟨h1, h2, by omega⟩

/-- The margins of the smaller match. -/
private theorem margin_near {R l s : ℕ} [NeZero R] {x a : Site R R} (hs : l / 2 + s ≤ l)
    (hd : siteDist x a ≤ l / 2) (j : Fin 2)
    (h : l + 1 ≤ (![a.1.val, a.2.val] : Fin 2 → ℕ) j ∧
      (![a.1.val, a.2.val] : Fin 2 → ℕ) j + l + 2 ≤ R) :
    s + 1 ≤ (![x.1.val, x.2.val] : Fin 2 → ℕ) j ∧
      (![x.1.val, x.2.val] : Fin 2 → ℕ) j + s + 2 ≤ R := by
  unfold siteDist at hd
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
    have := val_near (R := R) (q := l / 2) (u := x.1) (v := a.1) (by omega) (by omega) (by omega)
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    have := val_near (R := R) (q := l / 2) (u := x.2) (v := a.2) (by omega) (by omega) (by omega)
    omega

/-- A match of graph neighbourhoods restricts to a match about any set in the inner half. -/
theorem patchMatch : HistoryPatchMatch.Stmt := by
  classical
  intro R R' _ _ A A' l m F s hF hs
  have fwd := dist_le_of_adj (A := A) (l := l) (fun x => m.equiv x)
    (fun x y h => (m.adjacency x y).mpr h)
  have bwd := dist_le_of_adj (A := A') (l := l) (fun y => m.equiv.symm y) (fun x y h => by
    have := m.adjacency (m.equiv.symm x) (m.equiv.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this.mp h)
  have hFl : ∀ x ∈ F, x ∈ neighbourhood A l := fun x hx => nbhd_mono (by omega) (hF hx)
  let F' : Finset (Site R' R') := F.attach.image fun x => (m.equiv ⟨x.val, hFl _ x.property⟩).val
  have memF' : ∀ y, y ∈ F' ↔ ∃ (x : Site R R) (h : x ∈ F), (m.equiv ⟨x, hFl x h⟩).val = y := by
    intro y; simp [F']
  have changed : ∀ x : neighbourhood A l, x.val ∈ F ↔ (m.equiv x).val ∈ F' := by
    intro x
    rw [memF']
    constructor
    · exact fun h => ⟨x.val, h, rfl⟩
    · rintro ⟨y, hy, he⟩
      have := m.equiv.injective (Subtype.ext he)
      rw [← this]; exact hy
  have hmem0 : ∀ a ∈ A, a ∈ neighbourhood A 0 := fun a ha =>
    mem_nbhd.mpr ⟨a, ha, by simp [siteDist]⟩
  have hF' : F' ⊆ neighbourhood A' (l / 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (memF' y).mp hy
    obtain ⟨a, ha, hd⟩ := mem_nbhd.mp (hF hx)
    obtain ⟨hx', ha', h⟩ := fwd (l / 2) 0 x a (hmem0 a ha) (by omega) hd
    exact mem_nbhd.mpr ⟨_, (m.changed ⟨a, ha'⟩).mp ha, h⟩
  have hsub : neighbourhood F s ⊆ neighbourhood A l := by
    intro x hx
    obtain ⟨f, hf, hd⟩ := mem_nbhd.mp hx
    exact (fwd s (l / 2) x f (hF hf) hs hd).choose
  have hsub' : neighbourhood F' s ⊆ neighbourhood A' l := by
    intro x hx
    obtain ⟨f, hf, hd⟩ := mem_nbhd.mp hx
    exact (bwd s (l / 2) x f (hF' hf) hs hd).choose
  have key : ∀ x : neighbourhood A l, x.val ∈ neighbourhood F s ↔
      (m.equiv x).val ∈ neighbourhood F' s := by
    intro x
    constructor
    · intro hx
      obtain ⟨f, hf, hd⟩ := mem_nbhd.mp hx
      obtain ⟨_, h2, h3⟩ := fwd s (l / 2) x f (hF hf) hs hd
      exact mem_nbhd.mpr ⟨_, (changed ⟨f, h2⟩).mp hf, h3⟩
    · intro hx
      obtain ⟨f, hf, hd⟩ := mem_nbhd.mp hx
      obtain ⟨_, h2, h3⟩ := bwd s (l / 2) _ f (hF' hf) hs hd
      refine mem_nbhd.mpr ⟨(m.equiv.symm ⟨f, h2⟩).val,
        (changed _).mpr (by rw [Equiv.apply_symm_apply]; exact hf), ?_⟩
      simpa using h3
  let e : neighbourhood F s ≃ neighbourhood F' s :=
    { toFun := fun x => ⟨(m.equiv ⟨x.val, hsub x.property⟩).val, (key _).mp x.property⟩
      invFun := fun y => ⟨(m.equiv.symm ⟨y.val, hsub' y.property⟩).val, (key _).mpr (by
        rw [Equiv.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  refine ⟨F', ⟨e, fun x => changed ⟨x.val, hsub x.property⟩, fun x y => m.adjacency _ _, m.sign,
    m.shift, m.sign_ok, m.sameGrid, m.same_side, m.cross,
    fun x => m.coordinate ⟨x.val, hsub x.property⟩, ?_, ?_⟩, hF', rfl, rfl, rfl, hsub, hsub',
    fun x h => rfl⟩
  · intro x hx j hj
    obtain ⟨a, ha, hd⟩ := mem_nbhd.mp (hF hx)
    exact margin_near hs hd j (m.margin a ha j hj)
  · intro y hy j h1 h2
    obtain ⟨a, ha, hd⟩ := mem_nbhd.mp (hF' hy)
    exact margin_near hs hd j (m.target_margin a ha j h1 h2)

end SigmaModel.HistoryTerminalMatch

end
