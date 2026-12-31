module

public import SigmaModel.Proofs.Moves.FineMatch.Squares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# `CompactFineMatch` (P2:L973–978, L1726, L1769)

A match of blocks with equal offsets is a match of fine sites. The map is `P.fine` on the square of
radius `2D` about a site `y` whose block lies at distance `S - 4D` from the changed set. It moves
offsets by the signs of the match (`FineMatch.fine_apply_add`), so it keeps distances; an axis
on which the match of blocks is the identity carries no shift on the fine sites either, and on the
other axes the margin of `4D + 1` blocks leaves a margin of `2D + 1` fine sites.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.FineMatch

namespace CompactFineMatch

/-- A block at distance `t` from a fine coordinate that is far from the cut gives a fine
coordinate far from the cut. -/
private theorem fine_margin {g : Grid} (hg : g.Legal) {a Y s D : ℕ}
    (hlo : axisStart g.L g.remainder Y ≤ a) (hhi : a < axisStart g.L g.remainder (Y + 1))
    (h1 : s + 1 ≤ Y) (h2 : Y + s + 2 ≤ g.coarse) (hs : 2 * D ≤ s) :
    2 * D + 1 ≤ a ∧ a + 2 * D + 2 ≤ g.fine := by
  have hL : 2 ≤ g.L := hg.2.1
  have hlow : 2 * Y ≤ axisStart g.L g.remainder Y :=
    (Nat.mul_le_mul_right Y hL).trans (Nat.le_add_right _ _)
  refine ⟨by omega, ?_⟩
  have hup : axisStart g.L g.remainder (Y + 1 + (s + 1)) ≤ g.fine :=
    (axisStart_mono _ _ (show Y + 1 + (s + 1) ≤ g.coarse by omega)).trans_eq (axisStart_coarse hg)
  have hstep : axisStart g.L g.remainder (Y + 1) + 2 * (s + 1) ≤
      axisStart g.L g.remainder (Y + 1 + (s + 1)) := by
    unfold axisStart
    rw [Nat.mul_add g.L (Y + 1)]
    have := Nat.mul_le_mul_right (s + 1) hL
    have := min_le_min_right g.remainder (Nat.le_add_right (Y + 1) (s + 1))
    omega
  omega

/-- A representative keeps a margin from the cut when it is near one with a larger margin. -/
private theorem coarse_margin {R : ℕ} [NeZero R] (a u : ZMod R) {S t : ℕ} (h1 : S + 1 ≤ a.val)
    (h2 : a.val + S + 2 ≤ R) (hd : (u - a).valMinAbs.natAbs ≤ t) (ht : t ≤ S) :
    S - t + 1 ≤ u.val ∧ u.val + (S - t) + 2 ≤ R := by
  obtain ⟨d, hdef⟩ : ∃ d : ℤ, d = (u - a).valMinAbs := ⟨_, rfl⟩
  have hu : u = (((a.val : ℤ) + d : ℤ) : ZMod R) := by
    rw [hdef]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [← hdef] at hd
  have hval : (u.val : ℤ) = a.val + d := by
    rw [hu, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The margin of the changed blocks gives the margin of the fine sites near them. -/
private theorem fine_margin_of_near {g : Grid} (hg : g.Legal) (x : g.X) (a : g.Y) (j : Fin 2)
    {S D : ℕ} (hm : S + 1 ≤ (![a.1.val, a.2.val] j) ∧ (![a.1.val, a.2.val] j) + S + 2 ≤ g.coarse)
    (hd : siteDist (g.index x) a ≤ S - 4 * D) (hS : 4 * D ≤ S) :
    2 * D + 1 ≤ (![x.1.val, x.2.val] j) ∧ (![x.1.val, x.2.val] j) + 2 * D + 2 ≤ g.fine := by
  have hp := CompactMinimumComparison.partition_index g hg x j
  unfold siteDist at hd
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, ite_true] at hm hp ⊢
    have h := coarse_margin a.1 (g.index x).1 hm.1 hm.2 (t := S - 4 * D) (by omega) (by omega)
    exact fine_margin hg hp.1 hp.2 (s := 4 * D) (by omega) (by omega) (by omega)
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
      ite_false] at hm hp ⊢
    have h := coarse_margin a.2 (g.index x).2 hm.1 hm.2 (t := S - 4 * D) (by omega) (by omega)
    exact fine_margin hg hp.1 hp.2 (s := 4 * D) (by omega) (by omega) (by omega)

/-- The shift of one axis of a square: an integer offset away from the cut moves both
representatives. -/
private theorem val_offset {R : ℕ} [NeZero R] {u x : ZMod R} {v : ℤ} {D : ℕ}
    (hx : x = u + (v : ZMod R)) (h1 : 2 * D + 1 ≤ u.val) (h2 : u.val + 2 * D + 2 ≤ R)
    (hv : v.natAbs ≤ 2 * D) : (x.val : ℤ) = u.val + v := by
  have h : x = (((u.val : ℤ) + v : ℤ) : ZMod R) := by
    rw [hx]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The coordinate clause of a match on one axis, from the offsets of the two sites. -/
private theorem coordinate_axis {R R' : ℕ} [NeZero R] [NeZero R'] (same : Bool)
    (hsame : same = true → R = R') (s : ℤ) (y x : ZMod R) (y' x' : ZMod R') (v : ℤ) (D : ℕ)
    (hx : x = y + (v : ZMod R)) (hx' : x' = y' + ((s * v : ℤ) : ZMod R'))
    (hv : v.natAbs ≤ 2 * D) (hs : s = 1 ∨ s = -1)
    (hcross : same = false → s = 1 ∧ 2 * D + 1 ≤ y.val ∧ y.val + 2 * D + 2 ≤ R)
    (hmargin : same = true → s ≠ 1 ∨ (y'.val : ℤ) - s * y.val ≠ 0 →
      (2 * D + 1 ≤ y.val ∧ y.val + 2 * D + 2 ≤ R) ∧
        (2 * D + 1 ≤ y'.val ∧ y'.val + 2 * D + 2 ≤ R')) :
    if same then (x'.val : ℤ) = s * x.val + ((y'.val : ℤ) - s * y.val)
    else ((x'.val : ℤ) : ZMod R') =
      ((s * x.val + ((y'.val : ℤ) - s * y.val) : ℤ) : ZMod R') := by
  cases same with
  | false =>
    obtain ⟨rfl, h1, h2⟩ := hcross rfl
    have h := val_offset hx h1 h2 hv
    rw [ite_eq_right (by decide), h, hx', one_mul, one_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  | true =>
    rw [ite_eq_left rfl]
    by_cases h0 : s = 1 ∧ (y'.val : ℤ) - s * y.val = 0
    · obtain ⟨rfl, h0⟩ := h0
      obtain rfl := hsame rfl
      have hy : y' = y := ZMod.val_injective _ (by omega)
      rw [hy, one_mul] at hx'
      rw [hy, hx', ← hx]
      ring
    · obtain ⟨⟨h1, h2⟩, h1', h2'⟩ := hmargin rfl (not_and_or.mp h0)
      have h := val_offset hx h1 h2 hv
      have hsv : (s * v).natAbs ≤ 2 * D := by
        rcases hs with rfl | rfl <;> simpa using hv
      rw [val_offset hx' h1' h2' hsv, h]
      ring

end CompactFineMatch

open CompactFineMatch in
/-- A match of blocks with equal offsets is a match of fine sites. -/
theorem CompactFineMatch.proof : CompactFineMatch.Stmt := by
  intro g g' hg hg' hL D hD hD' A A' S m hsf hcf P hP hS y hy
  have hbig (g : Grid) (hg : g.Legal) (hD : 100 * (D + 1) ≤ g.coarse) :
      200 * (D + 1) ≤ g.fine := by
    have := Nat.mul_le_mul hg.2.1 hD
    have := hg.2.2.1
    omega
  have hfine := hbig g hg hD
  have hfine' := hbig g' hg' hD'
  have hle : g.fine ≤ g'.fine := by
    cases h : m.sameGrid with
    | true => exact (hsf h).le
    | false => exact hcf h
  -- the square about `y` lies over the matched neighbourhood
  have hdom (x : neighbourhood {y.val} (2 * D)) : g.index x.val ∈ neighbourhood A S := by
    obtain ⟨z, hz, hd⟩ := mem_nbhd.mp x.2
    rw [Finset.mem_singleton.mp hz] at hd
    have h := (CompactMinimumComparison.index_dist_le g hg x.val y.val).trans hd
    exact nbhd_mono (by omega) (nbhd_of_dist hy h)
  have hmem {R : ℕ} [NeZero R] (o x : Site R R) :
      x ∈ neighbourhood {o} (2 * D) ↔ siteDist x o ≤ 2 * D := by
    simp [mem_nbhd]
  have hy0 : y.val ∈ neighbourhood {y.val} (2 * D) := by
    rw [hmem]
    simp [siteDist]
  -- offsets about `y` and their images
  have hoff (x : neighbourhood {y.val} (2 * D)) :
      ∃ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs ≤ 2 * D ∧ x.val = y.val + offs g.fine v ∧
        (P.fine ⟨x.val, hdom x⟩).val = (P.fine y).val + offs g'.fine (turn m.sign v) := by
    obtain ⟨v, hv, _, _, he⟩ := exists_offs x.val y.val
    have h2 := (hmem _ _).mp x.2
    exact ⟨v, by omega, he, fine_apply_add hg hg' hP y ⟨x.val, hdom x⟩ hy v (by omega) he⟩
  have hdist (v : ℤ × ℤ) (hv : v.1.natAbs + v.2.natAbs ≤ 4 * D) :
      siteDist (offs g'.fine (turn m.sign v)) 0 = siteDist (offs g.fine v) 0 := by
    have h1 := siteDist_add_offs (0 : g.X) v (by omega) (by omega)
    have h2 := siteDist_add_offs (0 : g'.X) (turn m.sign v)
      (by rw [natAbs_turn_fst m.sign_ok]; omega) (by rw [natAbs_turn_snd m.sign_ok]; omega)
    rw [zero_add] at h1 h2
    rw [h1, h2, natAbs_turn_fst m.sign_ok, natAbs_turn_snd m.sign_ok]
  have hsub {R : ℕ} (a b : Site R R) : siteDist a b = siteDist (a - b) 0 := by
    simp [siteDist]
  have hpair (x z : neighbourhood {y.val} (2 * D)) :
      siteDist (P.fine ⟨x.val, hdom x⟩).val (P.fine ⟨z.val, hdom z⟩).val =
        siteDist x.val z.val := by
    obtain ⟨v, hv, hx, hPx⟩ := hoff x
    obtain ⟨w, hw, hz, hPz⟩ := hoff z
    have h1 : x.val - z.val = offs g.fine (v + -w) := by
      rw [hx, hz, offs_add, offs_neg]
      abel
    have h2 : (P.fine ⟨x.val, hdom x⟩).val - (P.fine ⟨z.val, hdom z⟩).val =
        offs g'.fine (turn m.sign (v + -w)) := by
      rw [hPx, hPz, turn_add, turn_neg, offs_add, offs_neg]
      abel
    rw [hsub, h2, hsub x.val, h1]
    refine hdist _ ?_
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    omega
  have hcentre (x : neighbourhood {y.val} (2 * D)) :
      (P.fine ⟨x.val, hdom x⟩).val ∈ neighbourhood {(P.fine y).val} (2 * D) := by
    rw [hmem]
    have h := hpair x ⟨y.val, hy0⟩
    exact h.le.trans ((hmem _ _).mp x.2)
  -- the bijection of the squares
  let F : neighbourhood {y.val} (2 * D) → neighbourhood {(P.fine y).val} (2 * D) :=
    fun x => ⟨(P.fine ⟨x.val, hdom x⟩).val, hcentre x⟩
  have hFinj : Function.Injective F := by
    intro x z h
    have h' : (P.fine ⟨x.val, hdom x⟩).val = (P.fine ⟨z.val, hdom z⟩).val :=
      congrArg (fun a => a.val) h
    have h'' := P.fine.injective (Subtype.ext h')
    exact Subtype.ext (congrArg (fun a : {x : g.X // g.index x ∈ neighbourhood A S} => a.val) h'')
  have hFsurj : Function.Surjective F := by
    intro z
    obtain ⟨w, hw, h1, h2, he⟩ := exists_offs z.val (P.fine y).val
    have hz := (hmem _ _).mp z.2
    have hlen : (turn m.sign w).1.natAbs + (turn m.sign w).2.natAbs ≤ 2 * D := by
      rw [natAbs_turn_fst m.sign_ok, natAbs_turn_snd m.sign_ok]
      omega
    have hx : y.val + offs g.fine (turn m.sign w) ∈ neighbourhood {y.val} (2 * D) := by
      rw [hmem]
      exact (siteDist_add_offs_le _ _).trans hlen
    refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
    have h := fine_apply_add hg hg' hP y ⟨_, hdom ⟨_, hx⟩⟩ hy (turn m.sign w) (by omega) rfl
    rw [turn_turn m.sign_ok, ← he] at h
    exact h
  let E := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
  -- the margins at the two centres, on the axes where the blocks are moved
  have hsource (j : Fin 2)
      (h : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
      2 * D + 1 ≤ (![y.val.1.val, y.val.2.val] j) ∧
        (![y.val.1.val, y.val.2.val] j) + 2 * D + 2 ≤ g.fine := by
    obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hy
    exact fine_margin_of_near hg y.val a j (m.margin a ha j h) hd hS
  have htarget (j : Fin 2) (hs : m.sameGrid = true) (h : m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
      2 * D + 1 ≤ (![(P.fine y).val.1.val, (P.fine y).val.2.val] j) ∧
        (![(P.fine y).val.1.val, (P.fine y).val.2.val] j) + 2 * D + 2 ≤ g'.fine := by
    have hy' : g'.index (P.fine y).val ∈ neighbourhood A' (S - 4 * D) := by
      rw [fine_index]
      exact match_nbhd m (by omega) _ hy
    obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hy'
    exact fine_margin_of_near hg' (P.fine y).val a j (m.target_margin a ha j hs h) hd hS
  -- an axis on which the match of blocks is the identity carries no fine shift
  have hid (j : Fin 2) (hs : m.sameGrid = true) (h1 : m.sign j = 1) (h0 : m.shift j = 0) :
      (![(P.fine y).val.1.val, (P.fine y).val.2.val] j) =
        (![y.val.1.val, y.val.2.val] j) := by
    have hcoarse : g.coarse = g'.coarse := m.same_side hs
    have hrem : g.remainder = g'.remainder := by
      unfold Grid.remainder
      rw [hsf hs, hL, hcoarse]
    have hblock : (![(g'.index (P.fine y).val).1.val, (g'.index (P.fine y).val).2.val] j) =
        (![(g.index y.val).1.val, (g.index y.val).2.val] j) := by
      have h := m.coordinate ⟨g.index y.val, nbhd_mono (Nat.sub_le _ _) hy⟩ j
      rw [ite_eq_left hs, h1, h0, one_mul, add_zero] at h
      rw [fine_index]
      fin_cases j <;> exact Int.ofNat_inj.mp h
    have ho := hP y j
    have p := CompactMinimumComparison.partition_index g hg y.val j
    have p' := CompactMinimumComparison.partition_index g' hg' (P.fine y).val j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, ite_true] at hblock ho p p' h1 ⊢
      have h := ho.2
      rw [ite_eq_left h1, hblock, ← hL, ← hrem] at h
      rw [hblock, ← hL, ← hrem] at p'
      omega
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
        ite_false] at hblock ho p p' h1 ⊢
      have h := ho.2
      rw [ite_eq_left h1, hblock, ← hL, ← hrem] at h
      rw [hblock, ← hL, ← hrem] at p'
      omega
  let shift : Fin 2 → ℤ := ![((P.fine y).val.1.val : ℤ) - m.sign 0 * y.val.1.val,
    ((P.fine y).val.2.val : ℤ) - m.sign 1 * y.val.2.val]
  -- where the fine shift is not trivial, the blocks are moved
  have hmoved (j : Fin 2) (hs : m.sameGrid = true)
      (h : m.sign j ≠ 1 ∨ shift j ≠ 0) : m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    have he := hid j hs hc.1 hc.2
    rcases h with h | h
    · exact h hc.1
    apply h
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at he hc
      simp [shift, hc.1, he]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at he hc
      simp [shift, hc.1, he]
  refine ⟨{
    equiv := E
    changed := fun x => ?_
    adjacency := fun x z => ?_
    sign := m.sign
    shift := shift
    sign_ok := m.sign_ok
    sameGrid := m.sameGrid
    same_side := hsf
    cross := fun h => ⟨hcf h, (m.cross h).2⟩
    coordinate := fun x j => ?_
    margin := fun a ha j h => ?_
    target_margin := fun a ha j hs h => ?_ }, rfl, fun x hx => rfl⟩
  · simp only [Finset.mem_singleton]
    constructor
    · intro h
      change (P.fine ⟨x.val, hdom x⟩).val = (P.fine y).val
      exact congrArg (fun a => (P.fine a).val) (Subtype.ext h : (⟨x.val, hdom x⟩ : {x : g.X //
        g.index x ∈ neighbourhood A S}) = y)
    · intro h
      have h' := P.fine.injective (Subtype.ext h : P.fine ⟨x.val, hdom x⟩ = P.fine y)
      exact congrArg (fun a : {x : g.X // g.index x ∈ neighbourhood A S} => a.val) h'
  · change siteDist (P.fine ⟨x.val, hdom x⟩).val (P.fine ⟨z.val, hdom z⟩).val = 1 ↔ _
    rw [hpair]
  · obtain ⟨v, hv, hx, hPx⟩ := hoff x
    have hcross (j : Fin 2) (h : m.sameGrid = false) :
        m.sign j = 1 ∧ 2 * D + 1 ≤ (![y.val.1.val, y.val.2.val] j) ∧
          (![y.val.1.val, y.val.2.val] j) + 2 * D + 2 ≤ g.fine :=
      ⟨(m.cross h).2 j, hsource j (Or.inl h)⟩
    have hmargin (j : Fin 2) (hs : m.sameGrid = true) (h : m.sign j ≠ 1 ∨ shift j ≠ 0) :=
      And.intro (hsource j (Or.inr (hmoved j hs h))) (htarget j hs (hmoved j hs h))
    fin_cases j
    · exact coordinate_axis m.sameGrid hsf (m.sign 0) y.val.1 x.val.1 (P.fine y).val.1
        (P.fine ⟨x.val, hdom x⟩).val.1 v.1 D (congrArg Prod.fst hx) (congrArg Prod.fst hPx)
        (by omega) (m.sign_ok 0) (hcross 0) (hmargin 0)
    · exact coordinate_axis m.sameGrid hsf (m.sign 1) y.val.2 x.val.2 (P.fine y).val.2
        (P.fine ⟨x.val, hdom x⟩).val.2 v.2 D (congrArg Prod.snd hx) (congrArg Prod.snd hPx)
        (by omega) (m.sign_ok 1) (hcross 1) (hmargin 1)
  · obtain rfl := Finset.mem_singleton.mp ha
    have h' : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
      cases hs : m.sameGrid with
      | false => exact Or.inl rfl
      | true =>
        rcases h with h | h
        · rw [hs] at h
          exact absurd h (by decide)
        · exact Or.inr (hmoved j hs h)
    have h1 := hsource j h'
    fin_cases j <;> exact h1
  · obtain rfl := Finset.mem_singleton.mp ha
    have h1 := htarget j hs (hmoved j hs h)
    fin_cases j <;> exact h1

end SigmaModel
