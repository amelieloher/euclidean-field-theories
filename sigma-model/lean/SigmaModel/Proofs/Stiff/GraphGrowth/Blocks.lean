module

public import SigmaModel.Defs.Moves.Match
public import SigmaModel.Proofs.Compact.GridFacts.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Coordinates of blocks and matched patches (for `GluedGraphGrowth`, P2:L2762–2770)

The two axes of a torus treated together, the intervals of a cut grid read in the cyclic block
coordinate, and the widths and offsets of the fine lift of a match.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.GluedGraphGrowth

/-! ### Coordinates of the torus -/

/-- The coordinate of a site along the axis `j`. -/
@[expose] def crd {a : ℕ} (x : Site a a) (j : Fin 2) : ZMod a := ![x.1, x.2] j

/-- Replace the coordinate along the axis `j`. -/
@[expose] def setCrd {a : ℕ} (w : Site a a) (j : Fin 2) (t : ZMod a) : Site a a :=
  if j = 0 then (t, w.2) else (w.1, t)

theorem crd_setCrd {a : ℕ} (w : Site a a) (j : Fin 2) (t : ZMod a) : crd (setCrd w j t) j = t := by
  fin_cases j <;> simp [crd, setCrd]

theorem siteDist_crd {a : ℕ} (x y : Site a a) :
    siteDist x y =
      (crd x 0 - crd y 0).valMinAbs.natAbs + (crd x 1 - crd y 1).valMinAbs.natAbs := rfl

theorem axis_le_siteDist {a : ℕ} (x y : Site a a) (j : Fin 2) :
    (crd x j - crd y j).valMinAbs.natAbs ≤ siteDist x y := by
  rw [siteDist_crd]
  fin_cases j
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

/-- A single coordinate moved closer to that of `u` does not increase the distance to `u`. -/
theorem siteDist_setCrd_le {a : ℕ} (w u : Site a a) (j : Fin 2) (t : ZMod a)
    (h : (t - crd u j).valMinAbs.natAbs ≤ (crd w j - crd u j).valMinAbs.natAbs) :
    siteDist (setCrd w j t) u ≤ siteDist w u := by
  fin_cases j <;> simp [siteDist, setCrd, crd] at h ⊢ <;> omega

theorem siteDist_setCrd_self {a : ℕ} (u : Site a a) (j : Fin 2) (t : ZMod a) :
    siteDist (setCrd u j t) u = (t - crd u j).valMinAbs.natAbs := by
  fin_cases j <;> simp [siteDist, setCrd, crd]

theorem valMinAbs_le_of_cast {n : ℕ} [NeZero n] (z : ℤ) {x : ZMod n} (h : (z : ZMod n) = x) :
    x.valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two n _ z (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le _)

/-- Near a point away from the cut the cyclic displacement is the difference of the values. -/
theorem val_of_near {R s : ℕ} [NeZero R] (a u : ZMod R) (h : (a - u).valMinAbs.natAbs ≤ s)
    (h1 : s ≤ u.val) (h2 : u.val + s < R) : (a.val : ℤ) = u.val + (a - u).valMinAbs := by
  have e : (((u.val : ℤ) + (a - u).valMinAbs : ℤ) : ZMod R) = a := by
    push_cast
    simp
  conv_lhs => rw [← e]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Points of a set of diameter `2l` fall into nine classes, in each of which the linear
coordinates differ by at most `4l`: the splitting at the cuts of L2770. -/
theorem cover {R : ℕ} [NeZero R] (l : ℕ) (K : Set (Site R R))
    (hK : ∀ c ∈ K, ∀ c' ∈ K, siteDist c c' ≤ 2 * l) :
    ∃ T : Finset (Site R R), T.card ≤ 9 ∧ ∀ c ∈ K, ∃ e ∈ T, e ∈ K ∧
      ∀ j, (((crd e j).val : ℤ) - (crd c j).val).natAbs ≤ 4 * l := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨c0, h0⟩
  · exact ⟨∅, by simp, by simp⟩
  set δ : Site R R → Fin 2 → ℤ := fun c j => (crd c j - crd c0 j).valMinAbs with hδ
  set k : Site R R → Fin 2 → ℤ := fun c j =>
    (((crd c j).val : ℤ) - (crd c0 j).val - δ c j) / R with hk
  have hmul : ∀ c j, ((crd c j).val : ℤ) - (crd c0 j).val - δ c j = R * k c j := by
    intro c j
    refine (Int.mul_ediv_cancel' ?_).symm
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    simp only [hδ, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
    ring
  have hrange : ∀ c j, k c j ∈ Finset.Icc (-1 : ℤ) 1 := by
    intro c j
    have h1 := hmul c j
    have h2 := ZMod.val_lt (crd c j)
    have h3 := ZMod.val_lt (crd c0 j)
    have h4 : (δ c j).natAbs ≤ R / 2 := ZMod.natAbs_valMinAbs_le _
    have hR : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg _
    have h5 : (R : ℤ) * k c j < R * 2 := by omega
    have h6 : (R : ℤ) * (-2) < R * k c j := by omega
    have h7 := lt_of_mul_lt_mul_left h5 hR
    have h8 := lt_of_mul_lt_mul_left h6 hR
    rw [Finset.mem_Icc]
    omega
  set I : Finset (ℤ × ℤ) := Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1 with hI
  set rep : ℤ × ℤ → Site R R := fun κ =>
    if h : ∃ c ∈ K, (k c 0, k c 1) = κ then h.choose else c0 with hrep
  refine ⟨I.image rep, Finset.card_image_le.trans (by rw [hI]; decide), fun c hc => ?_⟩
  have hex : ∃ c' ∈ K, (k c' 0, k c' 1) = (k c 0, k c 1) := ⟨c, hc, rfl⟩
  have hr : rep (k c 0, k c 1) = hex.choose := by
    simp only [hrep]
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨heK, hke⟩ := hex.choose_spec
  refine ⟨hex.choose, Finset.mem_image.mpr ⟨(k c 0, k c 1), ?_, hr⟩, heK, fun j => ?_⟩
  · rw [hI, Finset.mem_product]
    exact ⟨hrange c 0, hrange c 1⟩
  have hkj : k hex.choose j = k c j := by
    rw [Prod.ext_iff] at hke
    fin_cases j
    · exact hke.1
    · exact hke.2
  have h1 := hmul hex.choose j
  have h2 := hmul c j
  rw [hkj] at h1
  have h3 : (δ hex.choose j).natAbs ≤ 2 * l :=
    (axis_le_siteDist _ _ j).trans (hK _ heK _ h0)
  have h4 : (δ c j).natAbs ≤ 2 * l := (axis_le_siteDist _ _ j).trans (hK _ hc _ h0)
  omega

/-! ### Intervals of a cut grid -/

theorem interval {g : Grid} (hg : g.Legal) (x : g.X) (j : Fin 2) :
    axisStart g.L g.remainder (crd (g.index x) j).val ≤ (crd x j).val ∧
      (crd x j).val < axisStart g.L g.remainder ((crd (g.index x) j).val + 1) := by
  have h := CompactGridFacts.partition_index g hg x j
  fin_cases j <;> simpa [crd] using h

theorem start_add (g : Grid) (y n : ℕ) :
    axisStart g.L g.remainder (y + n) =
      axisStart g.L g.remainder y + ∑ k ∈ Finset.range n, g.width (y + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, CompactGridFacts.start_succ, ih, Finset.sum_range_succ, add_assoc]

theorem le_width (g : Grid) (y : ℕ) : g.L ≤ g.width y := Nat.le_add_right _ _

theorem width_le (g : Grid) (y : ℕ) : g.width y ≤ g.L + 1 := by
  unfold Grid.width
  split_ifs <;> omega

theorem start_of_le (g : Grid) {y : ℕ} (h : g.remainder ≤ y) :
    axisStart g.L g.remainder y = g.L * y + g.remainder := by
  rw [axisStart, min_eq_right h]

/-- The next interval starts one width later, also across the cut. -/
theorem start_cyclic_succ {g : Grid} (hg : g.Legal) (v : ZMod g.coarse) :
    (axisStart g.L g.remainder (v + 1).val : ZMod g.fine) =
      (axisStart g.L g.remainder v.val : ZMod g.fine) + (g.width v.val : ZMod g.fine) := by
  have hv := ZMod.val_lt v
  have e : v + 1 = ((v.val + 1 : ℕ) : ZMod g.coarse) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← Nat.cast_add, ← CompactGridFacts.start_succ, e]
  rcases (Nat.succ_le_of_lt hv).lt_or_eq with h | h
  · rw [ZMod.val_natCast_of_lt h]
  · have h' : v.val + 1 = g.coarse := h
    rw [h', ZMod.natCast_self, ZMod.val_zero, CompactGridFacts.axisStart_end hg,
      ZMod.natCast_self]
    simp [axisStart]

theorem start_cyclic_add {g : Grid} (hg : g.Legal) (v : ZMod g.coarse) (n : ℕ) :
    (axisStart g.L g.remainder (v + n).val : ZMod g.fine) =
      (axisStart g.L g.remainder v.val : ZMod g.fine) +
        ((∑ k ∈ Finset.range n, g.width (v + (k : ZMod g.coarse)).val : ℕ) : ZMod g.fine) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add_one, ← add_assoc, start_cyclic_succ hg, ih, Finset.sum_range_succ,
      Nat.cast_add, add_assoc]

/-- Every block contains a fine site. -/
theorem exists_site {g : Grid} (hg : g.Legal) (Y : g.Y) : ∃ x : g.X, g.index x = Y := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hs := CompactGridFacts.start_strict (r := g.remainder) hL
  have hlt : ∀ y : ZMod g.coarse, axisStart g.L g.remainder y.val < g.fine := fun y =>
    (hs (ZMod.val_lt y)).trans_eq (CompactGridFacts.axisStart_end hg)
  have h : ∀ y : ZMod g.coarse,
      axisIndex g.L g.remainder (axisStart g.L g.remainder y.val) = y.val := fun y =>
    CompactGridFacts.axisIndex_eq hL le_rfl (hs (Nat.lt_succ_self _))
  refine ⟨((axisStart g.L g.remainder Y.1.val : ZMod g.fine),
    (axisStart g.L g.remainder Y.2.val : ZMod g.fine)), ?_⟩
  unfold Grid.index
  refine Prod.ext ?_ ?_
  · simp only [ZMod.val_natCast_of_lt (hlt Y.1), h, ZMod.natCast_zmod_val]
  · simp only [ZMod.val_natCast_of_lt (hlt Y.2), h, ZMod.natCast_zmod_val]

/-! ### Matched patches -/

theorem mem_near {R : ℕ} [NeZero R] {A : Finset (Site R R)} {s : ℕ} {y : Site R R} :
    y ∈ neighbourhood A s ↔ ∃ u ∈ A, siteDist y u ≤ s := by
  simp [neighbourhood]

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap g.index id g'.index id m)

theorem offsets (hP : P.GridOffsets) (x : {x : g.X // g.index x ∈ neighbourhood A s}) (j : Fin 2) :
    g.width (crd (g.index x.val) j).val = g'.width (crd (g'.index (P.fine x).val) j).val ∧
    if m.sign j = 1 then
      (crd x.val j).val - axisStart g.L g.remainder (crd (g.index x.val) j).val =
        (crd (P.fine x).val j).val -
          axisStart g'.L g'.remainder (crd (g'.index (P.fine x).val) j).val
    else
      ((crd x.val j).val - axisStart g.L g.remainder (crd (g.index x.val) j).val) +
        ((crd (P.fine x).val j).val -
          axisStart g'.L g'.remainder (crd (g'.index (P.fine x).val) j).val) + 1 =
        g.width (crd (g.index x.val) j).val := by
  have h := hP x j
  fin_cases j <;> simpa [crd] using h

theorem block_width (hg : g.Legal) (hP : P.GridOffsets) (Y : neighbourhood A s) (j : Fin 2) :
    g.width (crd Y.val j).val = g'.width (crd (m.equiv Y).val j).val := by
  obtain ⟨x, hx⟩ := exists_site hg Y.val
  have hm : g.index x ∈ neighbourhood A s := by rw [hx]; exact Y.2
  have h := (offsets P hP ⟨x, hm⟩ j).1
  have e : g'.index (P.fine ⟨x, hm⟩).val = (m.equiv Y).val := by
    rw [P.fine_block]
    exact congrArg (fun z => (m.equiv z).val) (Subtype.ext hx)
  rw [e] at h
  simpa only [hx] using h

end SigmaModel.GluedGraphGrowth
