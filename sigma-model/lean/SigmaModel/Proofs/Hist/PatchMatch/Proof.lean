module

public import SigmaModel.Statements.Hist.Matches
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# `HistoryPatchMatch`: restriction of a match to a set in the inner half

Target: `HistoryPatchMatch.Stmt` (Paper 2, P2:L1769, L2139).

A match keeps neighbours in both directions, so neither it nor its inverse increases distances
between sites whose geodesics stay in the neighbourhood (`dist_le_of_adj`). The image of the set,
the two neighbourhoods and the margins of the smaller match follow.

-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel

namespace HistoryPatchMatch

/-- A coordinate at distance `k + 1` from zero has a unit step towards zero. -/
private theorem natAbs_step {R k : ℕ} [NeZero R] {a : ZMod R}
    (h : a.valMinAbs.natAbs = k + 1) :
    ∃ e : ZMod R, e.valMinAbs.natAbs = 1 ∧ (a - e).valMinAbs.natAbs = k := by
  obtain ⟨-, hs2, hs3⟩ := (ZMod.valMinAbs_spec a a.valMinAbs).mp rfl
  have hR : 2 ≤ R := by omega
  have h1 : (1 : ZMod R).valMinAbs.natAbs = 1 := by
    have : (1 : ZMod R).valMinAbs = 1 :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨by simp, by omega, by omega⟩
    rw [this]; rfl
  rcases lt_or_ge 0 a.valMinAbs with hp | hn
  · refine ⟨1, h1, ?_⟩
    have : (a - 1).valMinAbs = a.valMinAbs - 1 :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨by push_cast; simp, by omega, by omega⟩
    rw [this]; omega
  · refine ⟨-1, by rw [ZMod.natAbs_valMinAbs_neg]; exact h1, ?_⟩
    have : (a - -1).valMinAbs = a.valMinAbs + 1 :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨by push_cast; simp, by omega, by omega⟩
    rw [this]; omega

/-- Two sites at distance `k + 1` have a neighbour of the first at distance `k` from the
second. -/
private theorem dist_step {R k : ℕ} [NeZero R] {x y : Site R R} (h : siteDist x y = k + 1) :
    ∃ z, siteDist x z = 1 ∧ siteDist z y = k := by
  unfold siteDist at h
  rcases Nat.eq_zero_or_pos (x.1 - y.1).valMinAbs.natAbs with h0 | h0
  · rw [h0, zero_add] at h
    obtain ⟨e, he, he'⟩ := natAbs_step h
    refine ⟨(x.1, x.2 - e), ?_, ?_⟩
    · simp [siteDist, he]
    · have : x.2 - e - y.2 = x.2 - y.2 - e := by ring
      simp only [siteDist, this, he', h0, zero_add]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    obtain ⟨e, he, he'⟩ := natAbs_step hj
    refine ⟨(x.1 - e, x.2), ?_, ?_⟩
    · simp [siteDist, he]
    · have : x.1 - e - y.1 = x.1 - y.1 - e := by ring
      simp only [siteDist, this, he']
      omega

private theorem dist_eq_zero {R : ℕ} [NeZero R] {x y : Site R R} (h : siteDist x y = 0) :
    x = y := by
  unfold siteDist at h
  have h1 : (x.1 - y.1).valMinAbs.natAbs = 0 := by omega
  have h2 : (x.2 - y.2).valMinAbs.natAbs = 0 := by omega
  rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at h1 h2
  exact Prod.ext h1 h2

private theorem dist_self {R : ℕ} (x : Site R R) : siteDist x x = 0 := by simp [siteDist]

/-- A map which keeps neighbours does not increase distances inside the domain. -/
private theorem dist_le_of_adj {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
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
    obtain rfl := dist_eq_zero (Nat.le_zero.mp hd)
    obtain ⟨-, a, ha, hda⟩ := Finset.mem_filter.mp hf
    have hx : x ∈ neighbourhood A l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, by omega⟩
    exact ⟨hx, hx, (dist_self _).le⟩
  | succ k ih =>
    intro j x f hf hj hd
    rcases Nat.lt_or_ge k (siteDist x f) with h | h
    · obtain ⟨z, h1, h2⟩ := dist_step (show siteDist x f = k + 1 by omega)
      obtain ⟨hz, hf', h3⟩ := ih j z f hf (by omega) h2.le
      obtain ⟨-, a, ha, hda⟩ := Finset.mem_filter.mp hf
      have hx : x ∈ neighbourhood A l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, by
        have := CompactLocalCentres.siteDist_triangle x f a
        omega⟩
      refine ⟨hx, hf', ?_⟩
      have h4 := hadj ⟨x, hx⟩ ⟨z, hz⟩ h1
      have h5 := CompactLocalCentres.siteDist_triangle (e ⟨x, hx⟩).val
        (e ⟨z, hz⟩).val (e ⟨f, hf'⟩).val
      omega
    · obtain ⟨h1, h2, h3⟩ := ih j x f hf (by omega) h
      exact ⟨h1, h2, by omega⟩

/-- A site near a coordinate away from the cut has a nearby representative. -/
private theorem val_near {R q : ℕ} [NeZero R] {u v : ZMod R}
    (h : (u - v).valMinAbs.natAbs ≤ q) (h1 : q ≤ v.val) (h2 : v.val + q < R) :
    v.val ≤ u.val + q ∧ u.val ≤ v.val + q := by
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
    have := val_near (R := R) (q := l / 2) (u := x.1) (v := a.1)
      (by omega) (by omega) (by omega)
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
    have := val_near (R := R) (q := l / 2) (u := x.2) (v := a.2)
      (by omega) (by omega) (by omega)
    omega

end HistoryPatchMatch

open HistoryPatchMatch in
/-- A match of graph neighbourhoods restricts to a match about any set in the inner half
(P2:L1769, L2139). -/
theorem HistoryPatchMatch.proof : HistoryPatchMatch.Stmt := by
  classical
  intro R R' _ _ A A' l m F s hF hs
  have fwd := dist_le_of_adj (A := A) (l := l) (fun x => m.equiv x)
    (fun x y h => (m.adjacency x y).mpr h)
  have bwd := dist_le_of_adj (A := A') (l := l) (fun y => m.equiv.symm y) (fun x y h => by
    have := m.adjacency (m.equiv.symm x) (m.equiv.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this.mp h)
  have hFl : ∀ x ∈ F, x ∈ neighbourhood A l := fun x hx => by
    obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp (hF hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, by omega⟩
  let F' : Finset (Site R' R') := F.attach.image fun x => (m.equiv ⟨x.val, hFl _ x.property⟩).val
  have memF' : ∀ y, y ∈ F' ↔
      ∃ (x : Site R R) (h : x ∈ F), (m.equiv ⟨x, hFl x h⟩).val = y := by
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
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, (dist_self a).le⟩
  -- the image lies in the inner half
  have hF' : F' ⊆ neighbourhood A' (l / 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (memF' y).mp hy
    obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp (hF hx)
    obtain ⟨hx', ha', h⟩ := fwd (l / 2) 0 x a (hmem0 a ha) (by omega) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, (m.changed ⟨a, ha'⟩).mp ha, h⟩
  have hsub : neighbourhood F s ⊆ neighbourhood A l := by
    intro x hx
    obtain ⟨-, f, hf, hd⟩ := Finset.mem_filter.mp hx
    exact (fwd s (l / 2) x f (hF hf) hs hd).choose
  have hsub' : neighbourhood F' s ⊆ neighbourhood A' l := by
    intro x hx
    obtain ⟨-, f, hf, hd⟩ := Finset.mem_filter.mp hx
    exact (bwd s (l / 2) x f (hF' hf) hs hd).choose
  have key : ∀ x : neighbourhood A l, x.val ∈ neighbourhood F s ↔
      (m.equiv x).val ∈ neighbourhood F' s := by
    intro x
    constructor
    · intro hx
      obtain ⟨-, f, hf, hd⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2, h3⟩ := fwd s (l / 2) x f (hF hf) hs hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, (changed ⟨f, h2⟩).mp hf, h3⟩
    · intro hx
      obtain ⟨-, f, hf, hd⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2, h3⟩ := bwd s (l / 2) _ f (hF' hf) hs hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (m.equiv.symm ⟨f, h2⟩).val,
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
    obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp (hF hx)
    exact margin_near hs hd j (m.margin a ha j hj)
  · intro y hy j h1 h2
    obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp (hF' hy)
    exact margin_near hs hd j (m.target_margin a ha j h1 h2)

end SigmaModel
