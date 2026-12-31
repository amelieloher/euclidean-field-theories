module

public import SigmaModel.Proofs.Moves.FineMatch.Squares

/-!
# Cross-grid matches, for `GapSeamSpin` (P2:L5822–5824)

A cross-grid match is a translation away from the cut. Two facts are used for the increments of
the terminal energy: it restricts to any smaller sets whose neighbourhoods it contains, and the
penalty has equal increments on the two grids.
-/

public section

namespace SigmaModel.GapSeamSpin

open Compact Bg.PathGeometry

/-- A coordinate near one which keeps the margin `l` stays off the two sides of the cut. -/
private theorem val_inside {R l : ℕ} [NeZero R] {u a : ZMod R}
    (hd : (u - a).valMinAbs.natAbs ≤ l) (h1 : l + 1 ≤ a.val) (h2 : a.val + l + 2 ≤ R) :
    1 ≤ u.val ∧ u.val + 2 ≤ R := by
  have hu : u = (((a.val : ℤ) + (u - a).valMinAbs : ℤ) : ZMod R) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
    ring
  have hval : (u.val : ℤ) = (a.val : ℤ) + (u - a).valMinAbs := by
    have h := congrArg (fun z : ZMod R => (z.val : ℤ)) hu
    simp only [ZMod.val_intCast] at h
    rw [h]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- The neighbourhood of the changed set of a cross-grid match does not meet the cut. -/
private theorem inside {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {l : ℕ} (m : Match A A' l) (hm : m.sameGrid = false)
    {z : Site R R} (hz : z ∈ neighbourhood A l) :
    (1 ≤ z.1.val ∧ z.1.val + 2 ≤ R) ∧ (1 ≤ z.2.val ∧ z.2.val + 2 ≤ R) := by
  obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hz
  unfold siteDist at hd
  have h0 := m.margin a ha 0 (Or.inl hm)
  have h1 := m.margin a ha 1 (Or.inl hm)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact ⟨val_inside (l := l) (by omega) h0.1 h0.2, val_inside (l := l) (by omega) h1.1 h1.2⟩

/-- A coordinate within `s` of the cut has a site on one side of the cut within `s`. -/
private theorem margin_coord {R s : ℕ} [NeZero R] (a : ZMod R)
    (h : ∀ u : ZMod R, (u - a).valMinAbs.natAbs ≤ s → 1 ≤ u.val ∧ u.val + 2 ≤ R) :
    s + 1 ≤ a.val ∧ a.val + s + 2 ≤ R := by
  have ha := ZMod.val_lt a
  have hR : 0 < R := Nat.pos_of_neZero R
  constructor
  · by_contra hc
    have hd : ((0 : ZMod R) - a).valMinAbs.natAbs ≤ s := by
      have e : (0 : ZMod R) - a = (((-(a.val : ℤ)) : ℤ) : ZMod R) := by
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, zero_sub]
      rw [e]
      exact (FineMatch.natAbs_valMinAbs_intCast_le _).trans (by omega)
    have := (h 0 hd).1
    rw [ZMod.val_zero] at this
    omega
  · by_contra hc
    have hd : (((R - 1 : ℕ) : ZMod R) - a).valMinAbs.natAbs ≤ s := by
      have e : ((R - 1 : ℕ) : ZMod R) - a = (((((R - 1 : ℕ) : ℤ) - a.val) : ℤ) : ZMod R) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [e]
      exact (FineMatch.natAbs_valMinAbs_intCast_le _).trans (by omega)
    have := (h _ hd).2
    rw [ZMod.val_natCast_of_lt (by omega)] at this
    omega

/-- A map which keeps neighbours sends the neighbourhood of `B` into that of `B'`, when it sends
`B` into `B'`. -/
private theorem maps_nbhd {R R' : ℕ} [NeZero R] [NeZero R'] {N B : Finset (Site R R)}
    {B' : Finset (Site R' R')} {s : ℕ} (hN : neighbourhood B s ⊆ N) (e : N → Site R' R')
    (hadj : ∀ x y : N, siteDist x.val y.val = 1 → siteDist (e x) (e y) = 1)
    (hB : ∀ x : N, x.val ∈ B → e x ∈ B') {x : Site R R} (hx : x ∈ neighbourhood B s)
    (hxN : x ∈ N) : e ⟨x, hxN⟩ ∈ neighbourhood B' s := by
  obtain ⟨b, hb, hd⟩ := mem_nbhd.mp hx
  have hself : siteDist b b = 0 := (dist_zero_iff _ _).mpr rfl
  have hbN : b ∈ N := hN (mem_nbhd.mpr ⟨b, hb, by omega⟩)
  have key : ∀ k ≤ s, ∀ z ∈ neighbourhood {b} k, ∃ hz : z ∈ N,
      siteDist (e ⟨z, hz⟩) (e ⟨b, hbN⟩) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      obtain ⟨y, hy, hzd⟩ := mem_nbhd.mp hz
      rw [Finset.mem_singleton] at hy
      obtain rfl : z = b := hy ▸ (dist_zero_iff _ _).mp (Nat.le_zero.mp hzd)
      exact ⟨hbN, ((dist_zero_iff _ _).mpr rfl).le⟩
    | succ k ih =>
      intro hk z hz
      by_cases h : z ∈ neighbourhood {b} k
      · obtain ⟨hz', h'⟩ := ih (by omega) z h
        exact ⟨hz', by omega⟩
      · obtain ⟨w, hw, h1⟩ := nbhd_succ hz h
        obtain ⟨hwN, h2⟩ := ih (by omega) w hw
        obtain ⟨y, hy, hzd⟩ := mem_nbhd.mp hz
        rw [Finset.mem_singleton] at hy
        subst hy
        have hzN : z ∈ N := hN (mem_nbhd.mpr ⟨y, hb, by omega⟩)
        have h3 := hadj ⟨z, hzN⟩ ⟨w, hwN⟩ h1
        have h4 := dist_triangle (e ⟨z, hzN⟩) (e ⟨w, hwN⟩) (e ⟨y, hbN⟩)
        exact ⟨hzN, by omega⟩
  obtain ⟨_, h⟩ := key s le_rfl x (mem_nbhd.mpr ⟨b, Finset.mem_singleton_self b, hd⟩)
  exact mem_nbhd.mpr ⟨_, hB ⟨b, hbN⟩ hb, h⟩

/-- A cross-grid match restricts to any pair of matched sets whose neighbourhoods it contains. -/
theorem restrict {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {l : ℕ} (m : Match A A' l) (hm : m.sameGrid = false)
    {B : Finset (Site R R)} {B' : Finset (Site R' R')} {s : ℕ}
    (hN : neighbourhood B s ⊆ neighbourhood A l)
    (hN' : neighbourhood B' s ⊆ neighbourhood A' l)
    (hB : ∀ x : neighbourhood A l, x.val ∈ B ↔ (m.equiv x).val ∈ B') :
    ∃ m' : Match B B' s, m'.sameGrid = false ∧
      ∀ (x : neighbourhood B s) (hx : x.val ∈ neighbourhood A l),
        (m'.equiv x).val = (m.equiv ⟨x.val, hx⟩).val := by
  have fwd : ∀ x : neighbourhood B s,
      (m.equiv ⟨x.val, hN x.property⟩).val ∈ neighbourhood B' s := fun x =>
    maps_nbhd (B' := B') hN (fun z => (m.equiv z).val) (fun a b h => (m.adjacency a b).mpr h)
      (fun a ha => (hB a).mp ha) x.property (hN x.property)
  have bwd : ∀ y : neighbourhood B' s,
      (m.equiv.symm ⟨y.val, hN' y.property⟩).val ∈ neighbourhood B s := fun y => by
    refine maps_nbhd (B' := B) hN' (fun z => (m.equiv.symm z).val) (fun a b h => ?_)
      (fun a ha => ?_) y.property (hN' y.property)
    · have := m.adjacency (m.equiv.symm a) (m.equiv.symm b)
      simp only [Equiv.apply_symm_apply] at this
      exact this.mp h
    · exact (hB _).mpr (by rwa [Equiv.apply_symm_apply])
  let f : neighbourhood B s ≃ neighbourhood B' s :=
    { toFun := fun x => ⟨_, fwd x⟩
      invFun := fun y => ⟨_, bwd y⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  refine ⟨{
    equiv := f
    changed := fun x => hB ⟨x.val, hN x.property⟩
    adjacency := fun x y => m.adjacency ⟨x.val, hN x.property⟩ ⟨y.val, hN y.property⟩
    sign := m.sign
    shift := m.shift
    sign_ok := m.sign_ok
    sameGrid := false
    same_side := fun h => by simp at h
    cross := fun _ => m.cross hm
    coordinate := fun x j => by
      have h := m.coordinate ⟨x.val, hN x.property⟩ j
      rw [hm] at h
      exact h
    margin := fun x hx j _ => by
      have h : ∀ z : Site R R, siteDist z x ≤ s →
          (1 ≤ z.1.val ∧ z.1.val + 2 ≤ R) ∧ (1 ≤ z.2.val ∧ z.2.val + 2 ≤ R) :=
        fun z hz => inside m hm (hN (mem_nbhd.mpr ⟨x, hx, hz⟩))
      have h0 := margin_coord (s := s) x.1 fun u hu => (h (u, x.2) (by simpa [siteDist])).1
      have h1 := margin_coord (s := s) x.2 fun u hu => (h (x.1, u) (by simpa [siteDist])).2
      fin_cases j
      · exact h0
      · exact h1
    target_margin := fun _ _ _ h => by simp at h }, rfl, fun x hx => rfl⟩

/-- The increments of the penalty agree on the two sides of a cross-grid match. -/
theorem penalty_increment {R R' n : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} {l : ℕ} (m : Match A A' l) (hm : m.sameGrid = false) (hl : 2 ≤ l)
    (t : Tests) (q₀ q₁ : Config (Site R R) n) (v₀ v₁ : Config (Site R' R') n)
    (hq : ∀ x ∉ A, q₀ x = q₁ x) (hv : ∀ x ∉ A', v₀ x = v₁ x)
    (h₀ : m.agree q₀ v₀) (h₁ : m.agree q₁ v₁) :
    t.V q₁ - t.V q₀ = t.V v₁ - t.V v₀ := by
  have one : ∀ j, m.sign j = 1 := (m.cross hm).2
  have near : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A →
      e.1 ∈ neighbourhood A 1 ∧ e.tip ∈ neighbourhood A 2 := by
    intro e he
    have h1 : e.1 ∈ neighbourhood A 1 := by
      rcases he with h | h
      · exact mem_nbhd.mpr ⟨_, h, by rw [(dist_zero_iff _ _).mpr rfl]; omega⟩
      · exact mem_nbhd.mpr ⟨_, h, dist_step_le e⟩
    refine ⟨h1, nbhd_of_dist (s := 1) (t := 1) h1 ?_⟩
    rw [dist_comm]
    exact dist_step_le e
  have le1 : neighbourhood A 1 ⊆ neighbourhood A l := nbhd_mono (by omega)
  have le2 : neighbourhood A 2 ⊆ neighbourhood A l := nbhd_mono hl
  have tip : ∀ (e : Bond R) (h1 : e.1 ∈ neighbourhood A 1) (h2 : e.tip ∈ neighbourhood A l),
      (m.equiv ⟨e.tip, h2⟩).val = (m.equiv ⟨e.1, le1 h1⟩).val + step R' R' e.2 := by
    intro e h1 h2
    have h := FineMatch.match_step m ⟨e.1, le1 h1⟩ ⟨e.tip, h2⟩ h1 hl e.2 rfl
    have ht : FineMatch.turn m.sign (FineMatch.unit e.2) = FineMatch.unit e.2 := by
      simp [FineMatch.turn, one]
    rwa [ht, FineMatch.offs_unit] at h
  set S : Finset (Bond R) := Finset.univ.filter fun e => e.1 ∈ A ∨ e.tip ∈ A with hS
  set S' : Finset (Bond R') := Finset.univ.filter fun e => e.1 ∈ A' ∨ e.tip ∈ A' with hS'
  have mem : ∀ e ∈ S, e.1 ∈ A ∨ e.tip ∈ A := fun e he => (Finset.mem_filter.mp he).2
  have diff : ∀ {N : ℕ} [NeZero N] (B : Finset (Site N N)) (p₀ p₁ : Config (Site N N) n),
      (∀ x ∉ B, p₀ x = p₁ x) → t.V p₁ - t.V p₀ =
        t.ζ * ∑ e ∈ Finset.univ.filter (fun e : Bond N => e.1 ∈ B ∨ e.tip ∈ B),
          (t.B t.δ (chord p₁ e) - t.B t.δ (chord p₀ e)) := by
    intro N _ B p₀ p₁ h
    unfold Tests.V
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
    unfold chord
    rw [h _ he.1, h _ he.2, sub_self]
  rw [diff A q₀ q₁ hq, diff A' v₀ v₁ hv]
  congr 1
  refine Finset.sum_bij
    (fun e he => ((m.equiv ⟨e.1, le1 (near e (mem e he)).1⟩).val, e.2)) ?_ ?_ ?_ ?_
  · intro e he
    have n := near e (mem e he)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have et : Bond.tip ((m.equiv ⟨e.1, le1 n.1⟩).val, e.2) =
        (m.equiv ⟨e.tip, le2 n.2⟩).val := (tip e n.1 (le2 n.2)).symm
    rw [et]
    exact (mem e he).imp (m.changed ⟨_, _⟩).mp (m.changed ⟨_, _⟩).mp
  · intro a ha b hb h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext (congrArg (fun z : neighbourhood A l => z.val)
      (m.equiv.injective (Subtype.ext h1))) h2
  · intro e' he'
    have hmem : e'.1 ∈ A' ∨ e'.tip ∈ A' := (Finset.mem_filter.mp he').2
    have h1' : e'.1 ∈ neighbourhood A' 1 := by
      rcases hmem with h | h
      · exact mem_nbhd.mpr ⟨_, h, by rw [(dist_zero_iff _ _).mpr rfl]; omega⟩
      · exact mem_nbhd.mpr ⟨_, h, dist_step_le e'⟩
    have h1l : e'.1 ∈ neighbourhood A' l := nbhd_mono (by omega) h1'
    set x := m.equiv.symm ⟨e'.1, h1l⟩ with hx
    have hxm : m.equiv x = ⟨e'.1, h1l⟩ := m.equiv.apply_symm_apply _
    have x1 : x.val ∈ neighbourhood A 1 := match_nbhd_symm m (by omega) _ h1'
    let e : Bond R := (x.val, e'.2)
    have x2 : e.tip ∈ neighbourhood A l := by
      refine le2 (nbhd_of_dist (s := 1) (t := 1) x1 ?_)
      rw [dist_comm]
      exact dist_step_le e
    have htip : (m.equiv ⟨e.tip, x2⟩).val = e'.tip := by
      rw [tip e x1 x2]
      change (m.equiv x).val + step R' R' e'.2 = e'.tip
      rw [hxm]
      rfl
    have heS : e ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.imp (fun h => ?_) (fun h => ?_)⟩
      · exact (m.changed x).mpr (by rw [hxm]; exact h)
      · exact (m.changed ⟨e.tip, x2⟩).mpr (by rw [htip]; exact h)
    refine ⟨e, heS, Prod.ext ?_ rfl⟩
    change (m.equiv x).val = e'.1
    rw [hxm]
  · intro e he
    have he' := near e (mem e he)
    have c : ∀ (q : Config (Site R R) n) (v : Config (Site R' R') n), m.agree q v →
        chord v ((m.equiv ⟨e.1, le1 he'.1⟩).val, e.2) = chord q e := by
      intro q v h
      have et : Bond.tip ((m.equiv ⟨e.1, le1 he'.1⟩).val, e.2) =
          (m.equiv ⟨e.tip, le2 he'.2⟩).val := (tip e he'.1 (le2 he'.2)).symm
      unfold chord
      rw [et, h ⟨e.1, le1 he'.1⟩, h ⟨e.tip, le2 he'.2⟩]
    rw [c q₀ v₀ h₀, c q₁ v₁ h₁]

end SigmaModel.GapSeamSpin
