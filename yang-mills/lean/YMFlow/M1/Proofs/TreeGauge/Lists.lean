module

public import YMFlow.M1.Proofs.TreeGauge.Cov
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01

/-!
# TreeGauge: the loop of a link as a list of signed links

Offsets `w : Pt ℤ` (independent of the lattice): `segOff`, `pathOff`, `loopOff`; `linksOf o` places them at
`o + cst w`; `loopHol U o z i` is the ordered product of `U f` or `(U f)⁻¹` along the list
(`loopHol_eq_lval`); the offsets lie in the box between `0` and `z` (resp. `z + e_i`), and the length is
`Σ|z_α| + 1 + Σ|(z+e_i)_α|`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {R : Type} [CommRing R]

/-- An entry of a loop: the offset of the base point, the direction, the sign. -/
abbrev Ent := Pt ℤ × Dir × Bool

/-- The `|t|` entries of the straight path from the offset `w0` in the direction `k` by `t` steps. -/
def segOff (w0 : Pt ℤ) (k : Dir) (t : ℤ) : List Ent :=
  if 0 ≤ t then (List.range t.toNat).map (fun j : ℕ => (w0 + (j : ℤ) • unit k, k, true))
  else (List.range (-t).toNat).map (fun j : ℕ => (w0 + (-((j : ℤ) + 1)) • unit k, k, false))

/-- The entries of the path from `0` to `z`. -/
def pathOff (z : Pt ℤ) : List Ent :=
  segOff (Lib.Graphs.offPt z 0) 0 (z 0) ++ segOff (Lib.Graphs.offPt z 1) 1 (z 1) ++ segOff (Lib.Graphs.offPt z 2) 2 (z 2) ++
    segOff (Lib.Graphs.offPt z 3) 3 (z 3)

/-- The inverse of a path: reversed, with the signs changed. -/
def invOff (L : List Ent) : List Ent := L.reverse.map fun a => (a.1, a.2.1, !a.2.2)

/-- The entries of the loop of the link `(o + z, i)`. -/
def loopOff (z : Pt ℤ) (i : Dir) : List Ent :=
  pathOff z ++ [(z, i, true)] ++ invOff (pathOff (z + unit i))

/-- The signed links at `o + cst w`. -/
def linksOf (o : Pt R) (L : List Ent) : List (Link R × Bool) :=
  L.map fun a => ((o + cst a.1, a.2.1), a.2.2)

/-- The ordered product of `U f` or `(U f)⁻¹` along a list of signed links. -/
def lval {R G : Type} [Group G] (U : Link R → G) (l : List (Link R × Bool)) : G :=
  (l.map fun f => if f.2 then U f.1 else (U f.1)⁻¹).prod

theorem lval_append {R G : Type} [Group G] (U : Link R → G) (l l' : List (Link R × Bool)) :
    lval U (l ++ l') = lval U l * lval U l' := by
  simp [lval]

theorem linksOf_append (o : Pt R) (L L' : List Ent) :
    linksOf o (L ++ L') = linksOf o L ++ linksOf o L' := by
  simp [linksOf]

theorem cst_smul (m : ℤ) (k : Dir) : (cst (m • (unit k : Pt ℤ)) : Pt R) = (m : R) • unit k := by
  funext x
  by_cases h : x = k <;> simp [cst, unit, h]

theorem pt_off (o : Pt R) (w0 : Pt ℤ) (k : Dir) (m : ℤ) :
    o + cst w0 + (m : R) • unit k = o + cst (w0 + m • (unit k : Pt ℤ)) := by
  rw [cst_add, cst_smul, add_assoc]

theorem pathPt_eq (o : Pt R) (z : Pt ℤ) (k : ℕ) : pathPt o z k = o + cst (Lib.Graphs.offPt z k) := by
  funext a
  have h : ∀ l : Dir, (if (l : ℕ) < k then ((z l : ℤ) : R) • unit l else 0) a =
      if l = a then (if (a : ℕ) < k then ((z a : ℤ) : R) else 0) else 0 := by
    intro l
    by_cases h : l = a
    · subst h
      by_cases h2 : (l : ℕ) < k <;> simp [h2, unit]
    · by_cases h2 : (l : ℕ) < k <;> simp [h2, h, unit, Ne.symm h]
  simp only [pathPt, Pi.add_apply, Finset.sum_apply, h, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, cst, Lib.Graphs.offPt]
  by_cases h2 : (a : ℕ) < k <;> simp [h2]

theorem segPos_eq {G : Type} [Group G] (U : Link R → G) (o : Pt R) (w0 : Pt ℤ) (k : Dir) (n : ℕ) :
    segPos U (o + cst w0) k n =
      lval U (linksOf o ((List.range n).map fun j : ℕ => (w0 + (j : ℤ) • unit k, k, true))) := by
  induction n with
  | zero => simp [segPos, lval, linksOf]
  | succ n ih =>
    rw [segPos, ih, List.range_succ, List.map_append, linksOf_append, lval_append]
    have h := pt_off o w0 k (n : ℤ)
    simp only [Int.cast_natCast] at h
    simp [lval, linksOf, h]

theorem segNeg_eq {G : Type} [Group G] (U : Link R → G) (o : Pt R) (w0 : Pt ℤ) (k : Dir) (n : ℕ) :
    segNeg U (o + cst w0) k n =
      lval U (linksOf o ((List.range n).map fun j : ℕ =>
        (w0 + (-((j : ℤ) + 1)) • unit k, k, false))) := by
  induction n with
  | zero => simp [segNeg, lval, linksOf]
  | succ n ih =>
    rw [segNeg, ih, List.range_succ, List.map_append, linksOf_append, lval_append]
    have h := pt_off o w0 k (-((n : ℤ) + 1))
    have h2 : o + cst w0 - ((n + 1 : ℕ) : R) • unit k = o + cst w0 + ((-((n : ℤ) + 1) : ℤ) : R) •
        unit k := by
      push_cast
      rw [neg_smul, sub_eq_add_neg]
    rw [h2, h]
    simp [lval, linksOf]

theorem segProd_eq {G : Type} [Group G] (U : Link R → G) (o : Pt R) (w0 : Pt ℤ) (k : Dir) (t : ℤ) :
    segProd U (o + cst w0) k t = lval U (linksOf o (segOff w0 k t)) := by
  unfold segProd segOff
  split_ifs
  · exact segPos_eq U o w0 k _
  · exact segNeg_eq U o w0 k _

theorem pathProd_eq {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) :
    pathProd U o z = lval U (linksOf o (pathOff z)) := by
  unfold pathProd pathOff
  simp only [pathPt_eq, segProd_eq, linksOf_append, lval_append]

theorem lval_invOff {G : Type} [Group G] (U : Link R → G) (o : Pt R) (L : List Ent) :
    lval U (linksOf o (invOff L)) = (lval U (linksOf o L))⁻¹ := by
  induction L with
  | nil => simp [invOff, linksOf, lval]
  | cons a L ih =>
    have : invOff (a :: L) = invOff L ++ [(a.1, a.2.1, !a.2.2)] := by simp [invOff]
    rw [this, linksOf_append, lval_append, ih]
    have h2 : linksOf o (a :: L) = linksOf o [a] ++ linksOf o L := by simp [linksOf]
    rw [h2, lval_append, mul_inv_rev]
    obtain ⟨w, k, s⟩ := a
    cases s <;> simp [lval, linksOf]

theorem loopHol_eq_lval {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) (i : Dir) :
    loopHol U o z i = lval U (linksOf o (loopOff z i)) := by
  unfold loopHol loopOff
  rw [linksOf_append, linksOf_append, lval_append, lval_append, lval_invOff, pathProd_eq,
    pathProd_eq]
  simp [lval, linksOf]; rfl

/-! ## The box of a path -/

/-- Both end points of the entry lie in the box. -/
def EntBox (Z : Pt ℤ) (e : Ent) : Prop := Lib.Graphs.Box Z e.1 ∧ Lib.Graphs.Box Z (e.1 + unit e.2.1)

theorem segOff_spec (Z w0 : Pt ℤ) (k : Dir) (hw : ∀ a, a ≠ k → min 0 (Z a) ≤ w0 a ∧ w0 a ≤ max 0 (Z a))
    (hk : w0 k = 0) : ∀ e ∈ segOff w0 k (Z k), e.2.1 = k ∧ EntBox Z e := by
  unfold segOff
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    rintro e ⟨j, hj, rfl⟩
    refine ⟨rfl, fun a => ?_, fun a => ?_⟩ <;>
      by_cases ha : a = k <;> simp [ha, Lib.Misc.unit_apply, hk, hw a] <;> subst ha <;> omega
  · simp only [List.mem_map, List.mem_range]
    rintro e ⟨j, hj, rfl⟩
    refine ⟨rfl, fun a => ?_, fun a => ?_⟩ <;>
      by_cases ha : a = k <;> simp [ha, Lib.Misc.unit_apply, hk, hw a] <;> subst ha <;> omega

theorem pathOff_spec (z : Pt ℤ) : ∀ e ∈ pathOff z, EntBox z e := by
  have key : ∀ m : Dir, ∀ e ∈ segOff (Lib.Graphs.offPt z m) m (z m), EntBox z e := by
    intro m e he
    refine (segOff_spec z (Lib.Graphs.offPt z m) m (fun a ha => ?_) ?_ e he).2
    · by_cases h : (a : ℕ) < m <;> simp [Lib.Graphs.offPt, h]
    · simp [Lib.Graphs.offPt]
  intro e he
  simp only [pathOff, List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · exact key 0 e he
  · exact key 1 e he
  · exact key 2 e he
  · exact key 3 e he

theorem mem_invOff {L : List Ent} {e : Ent} (h : e ∈ invOff L) :
    ∃ b ∈ L, e.1 = b.1 ∧ e.2.1 = b.2.1 := by
  simp only [invOff, List.mem_map, List.mem_reverse] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, rfl, rfl⟩

theorem loopOff_bound (z : Pt ℤ) (i : Dir) (B : ℤ) (hz : ∀ a, |z a| ≤ B)
    (hz' : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ B) :
    ∀ e ∈ loopOff z i, (∀ a, |e.1 a| ≤ B) ∧ ∀ a, |(e.1 + (unit e.2.1 : Pt ℤ)) a| ≤ B := by
  have key : ∀ Z : Pt ℤ, (∀ a, |Z a| ≤ B) → ∀ e : Ent, EntBox Z e →
      (∀ a, |e.1 a| ≤ B) ∧ ∀ a, |(e.1 + (unit e.2.1 : Pt ℤ)) a| ≤ B := fun Z hZ e he =>
    ⟨fun a => (he.1.abs_le a).trans (hZ a), fun a => (he.2.abs_le a).trans (hZ a)⟩
  intro e he
  simp only [loopOff, List.mem_append, List.mem_singleton] at he
  rcases he with (he | rfl) | he
  · exact key z hz e (pathOff_spec z e he)
  · exact ⟨hz, hz'⟩
  · obtain ⟨b, hb, h1, h2⟩ := mem_invOff he
    rw [h1, h2]
    exact key _ hz' b (pathOff_spec _ b hb)

theorem length_segOff (w0 : Pt ℤ) (k : Dir) (t : ℤ) : (segOff w0 k t).length = t.natAbs := by
  unfold segOff
  split_ifs with h <;> simp <;> omega

theorem length_pathOff (z : Pt ℤ) :
    (pathOff z).length = (z 0).natAbs + (z 1).natAbs + (z 2).natAbs + (z 3).natAbs := by
  simp only [pathOff, List.length_append, length_segOff]

theorem length_loopOff (z : Pt ℤ) (i : Dir) :
    (loopOff z i).length = ((z 0).natAbs + (z 1).natAbs + (z 2).natAbs + (z 3).natAbs) + 1 +
      (((z + (unit i : Pt ℤ)) 0).natAbs + ((z + (unit i : Pt ℤ)) 1).natAbs +
        ((z + (unit i : Pt ℤ)) 2).natAbs + ((z + (unit i : Pt ℤ)) 3).natAbs) := by
  simp only [loopOff, invOff, List.length_append, List.length_map, List.length_reverse,
    List.length_singleton, length_pathOff]

/-! ## Projection to a torus -/

theorem linksOf_proj (L : ℕ+) (o : Pt ℤ) (E : List Ent) :
    linksOf (proj L o) E = (linksOf o E).map (fun f => (projLink L f.1, f.2)) := by
  simp only [linksOf, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp, projLink]
  congr 2
  funext x
  simp [proj, cst]

theorem lval_map {G : Type} [Group G] {R S : Type} (φ : Link R → Link S) (U : Link S → G)
    (l : List (Link R × Bool)) :
    lval U (l.map fun f => (φ f.1, f.2)) = lval (fun f => U (φ f)) l := by
  simp only [lval, List.map_map]
  rfl

end YMFlow.M1.TreeGauge
