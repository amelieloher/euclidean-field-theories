module

public import SigmaModel.Proofs.Stiff.GraphGrowth.Blocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Distances of common points between two grids (for `GluedGraphGrowth`, P2:L2764–2770)

For fine sites matched between a grid and a much larger one, the cyclic distance on each axis does
not decrease, and it is at most twice the distance of the linear coordinates on the smaller grid.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.GluedGraphGrowth

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap g.index id g'.index id m)

private theorem coordinate_cross (hm : m.sameGrid = false) (Y : neighbourhood A s) (j : Fin 2) :
    crd (m.equiv Y).val j = ((((crd Y.val j).val : ℤ) + m.shift j : ℤ) : ZMod g'.coarse) := by
  have h := m.coordinate Y j
  rw [hm, ite_eq_right Bool.false_ne_true, (m.cross hm).2 j, one_mul] at h
  have h' : (((crd (m.equiv Y).val j).val : ℤ) : ZMod g'.coarse) =
      ((((crd Y.val j).val : ℤ) + m.shift j : ℤ) : ZMod g'.coarse) := by
    fin_cases j <;> exact h
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at h'

private theorem cross_ordered (hg : g.Legal) (hg' : g'.Legal) (hLL : g.L = g'.L)
    (hP : P.GridOffsets) (hs : g.L ≤ s) (hm : m.sameGrid = false) (hfine : 4 * g.fine ≤ g'.fine)
    (x₁ x₂ : {x : g.X // g.index x ∈ neighbourhood A s}) (j : Fin 2)
    (hle : (crd x₁.val j).val ≤ (crd x₂.val j).val) :
    (crd x₁.val j - crd x₂.val j).valMinAbs.natAbs ≤
        (crd (P.fine x₁).val j - crd (P.fine x₂).val j).valMinAbs.natAbs ∧
      (crd (P.fine x₁).val j - crd (P.fine x₂).val j).valMinAbs.natAbs ≤
        2 * (((crd x₁.val j).val : ℤ) - (crd x₂.val j).val).natAbs := by
  have hr : g.remainder < g.L := hg.2.2.2.1
  have hL2 : 2 ≤ g.L := hg.2.1
  have hmono := (CompactGridFacts.start_strict (r := g.remainder)
    (show 0 < g.L by omega)).monotone
  obtain ⟨hlo₁, hhi₁⟩ := interval hg x₁.val j
  obtain ⟨hlo₂, hhi₂⟩ := interval hg x₂.val j
  set Y₁ : neighbourhood A s := ⟨g.index x₁.val, x₁.2⟩ with hY₁
  set Y₂ : neighbourhood A s := ⟨g.index x₂.val, x₂.2⟩ with hY₂
  set y₁ := (crd (g.index x₁.val) j).val with hy₁
  set y₂ := (crd (g.index x₂.val) j).val with hy₂
  have hy : y₁ ≤ y₂ := by
    by_contra h
    have := hmono (show y₂ + 1 ≤ y₁ by omega)
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨u, hu, hdist⟩ := mem_near.mp x₁.2
  have hmar : s + 1 ≤ (crd u j).val ∧ (crd u j).val + s + 2 ≤ g.coarse := by
    have h := m.margin u hu j (Or.inl hm)
    fin_cases j <;> exact h
  have hnear : (crd (g.index x₁.val) j - crd u j).valMinAbs.natAbs ≤ s :=
    (axis_le_siteDist _ _ j).trans hdist
  have hval := val_of_near _ _ hnear (by omega) (by omega)
  rw [← hy₁] at hval
  set v : ZMod g'.coarse := (((y₁ : ℤ) + m.shift j : ℤ) : ZMod g'.coarse) with hv
  have hv₁ : crd (m.equiv Y₁).val j = v := coordinate_cross hm Y₁ j
  have hv₂ : crd (m.equiv Y₂).val j = v + (n : ZMod g'.coarse) := by
    have h := coordinate_cross hm Y₂ j
    change crd (m.equiv Y₂).val j = (((y₂ : ℤ) + m.shift j : ℤ) : ZMod g'.coarse) at h
    rw [h, hv, hn]
    push_cast
    ring
  -- the widths of the intervals between the two blocks
  have hwidth : ∀ k ∈ Finset.range n,
      g.width (y₁ + k) ≤ g'.width (v + (k : ZMod g'.coarse)).val ∧
        g'.width (v + (k : ZMod g'.coarse)).val ≤ g.width (y₁ + k) + 1 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨?_, (width_le g' _).trans (by have := le_width g (y₁ + k); omega)⟩
    by_cases hlong : y₁ + k < g.remainder
    swap
    · have e : g.width (y₁ + k) = g.L := by
        unfold Grid.width
        rw [ite_eq_right hlong, add_zero]
      rw [e, hLL]
      exact le_width g' _
    have hy₂R : y₂ < g.coarse := ZMod.val_lt _
    have htv : ((y₁ + k : ℕ) : ZMod g.coarse).val = y₁ + k :=
      ZMod.val_natCast_of_lt (by omega)
    have hmem : setCrd (g.index x₁.val) j ((y₁ + k : ℕ) : ZMod g.coarse) ∈
        neighbourhood A s := by
      refine mem_near.mpr ⟨u, hu, (siteDist_setCrd_le _ u j _ ?_).trans hdist⟩
      refine (valMinAbs_le_of_cast (((y₁ + k : ℕ) : ℤ) - (crd u j).val) ?_).trans (by omega)
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hw := block_width P hg hP ⟨_, hmem⟩ j
    have hc := coordinate_cross hm ⟨_, hmem⟩ j
    simp only [crd_setCrd, htv] at hw hc
    have e : (((y₁ + k : ℕ) : ℤ) + m.shift j : ℤ) = ((y₁ : ℤ) + m.shift j) + k := by
      push_cast
      ring
    rw [e, Int.cast_add, Int.cast_natCast, ← hv] at hc
    rw [hw, hc]
  set S := ∑ k ∈ Finset.range n, g.width (y₁ + k) with hS
  set S' := ∑ k ∈ Finset.range n, g'.width (v + (k : ZMod g'.coarse)).val with hS'
  have hSS : S ≤ S' := Finset.sum_le_sum fun k hk => (hwidth k hk).1
  have hSS' : S' ≤ S + n := by
    refine (Finset.sum_le_sum fun k hk => (hwidth k hk).2).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hstart : axisStart g.L g.remainder y₂ = axisStart g.L g.remainder y₁ + S := by
    rw [hn, start_add]
  -- the positions of the images
  have hsign : m.sign j = 1 := (m.cross hm).2 j
  have himage : ∀ (x : {x : g.X // g.index x ∈ neighbourhood A s}) (w : ZMod g'.coarse),
      crd (m.equiv ⟨g.index x.val, x.2⟩).val j = w →
      crd (P.fine x).val j = (axisStart g'.L g'.remainder w.val : ZMod g'.fine) +
        (((crd x.val j).val : ZMod g'.fine) -
          (axisStart g.L g.remainder (crd (g.index x.val) j).val : ZMod g'.fine)) := by
    intro x w hw
    have ho := (offsets P hP x j).2
    rw [ite_eq_left hsign] at ho
    have he : g'.index (P.fine x).val = (m.equiv ⟨g.index x.val, x.2⟩).val := P.fine_block x
    have h1 := (interval hg x.val j).1
    have h2 := (interval hg' (P.fine x).val j).1
    rw [he, hw] at ho h2
    have h : (crd (P.fine x).val j).val + axisStart g.L g.remainder (crd (g.index x.val) j).val =
        axisStart g'.L g'.remainder w.val + (crd x.val j).val := by omega
    have h' := congrArg (fun z : ℕ => (z : ZMod g'.fine)) h
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h'
    rw [eq_sub_of_add_eq h']
    ring
  set D : ℤ := ((crd x₂.val j).val : ℤ) - (crd x₁.val j).val with hD
  have hdiff : crd (P.fine x₂).val j - crd (P.fine x₁).val j =
      ((D + ((S' : ℤ) - S) : ℤ) : ZMod g'.fine) := by
    rw [himage x₁ v hv₁, himage x₂ _ hv₂, start_cyclic_add hg', ← hS', ← hy₁, ← hy₂, hstart, hD]
    push_cast
    ring
  have hnD : (n : ℤ) ≤ D := by
    rcases n with _ | n
    · omega
    have h1 : axisStart g.L g.remainder y₂ = axisStart g.L g.remainder (y₁ + 1) +
        ∑ k ∈ Finset.range n, g.width (y₁ + 1 + k) := by
      rw [← start_add, hn, add_assoc, add_comm 1 n]
    have h2 : n * 2 ≤ ∑ k ∈ Finset.range n, g.width (y₁ + 1 + k) := by
      have := Finset.card_nsmul_le_sum (Finset.range n) (fun k => g.width (y₁ + 1 + k)) 2
        (fun k _ => hL2.trans (le_width g _))
      simpa only [Finset.card_range, smul_eq_mul] using this
    omega
  have hfar : (crd x₂.val j).val < g.fine := ZMod.val_lt _
  set D' : ℤ := D + ((S' : ℤ) - S) with hD'
  have hvm : ((D' : ℤ) : ZMod g'.fine).valMinAbs = D' := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  have hbig : (crd (P.fine x₁).val j - crd (P.fine x₂).val j).valMinAbs.natAbs = D'.natAbs := by
    rw [← ZMod.natAbs_valMinAbs_neg, neg_sub, hdiff, hvm]
  have hsmall : (crd x₁.val j - crd x₂.val j).valMinAbs.natAbs ≤ D.natAbs := by
    refine (valMinAbs_le_of_cast (-D) ?_).trans_eq (Int.natAbs_neg _)
    rw [hD, neg_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [hbig]
  constructor <;> omega

/-- Between two grids, matched fine sites are not closer on the larger grid, and on each axis they
are at most twice as far as their linear coordinates on the smaller one. -/
theorem cross_axis (hg : g.Legal) (hg' : g'.Legal) (hLL : g.L = g'.L) (hP : P.GridOffsets)
    (hs : g.L ≤ s) (hm : m.sameGrid = false) (hfine : 4 * g.fine ≤ g'.fine)
    (x₁ x₂ : {x : g.X // g.index x ∈ neighbourhood A s}) (j : Fin 2) :
    (crd x₁.val j - crd x₂.val j).valMinAbs.natAbs ≤
        (crd (P.fine x₁).val j - crd (P.fine x₂).val j).valMinAbs.natAbs ∧
      (crd (P.fine x₁).val j - crd (P.fine x₂).val j).valMinAbs.natAbs ≤
        2 * (((crd x₁.val j).val : ℤ) - (crd x₂.val j).val).natAbs := by
  rcases le_total (crd x₁.val j).val (crd x₂.val j).val with h | h
  · exact cross_ordered P hg hg' hLL hP hs hm hfine x₁ x₂ j h
  · have h' := cross_ordered P hg hg' hLL hP hs hm hfine x₂ x₁ j h
    have e : ∀ {N : ℕ} (a b : ZMod N),
        (a - b).valMinAbs.natAbs = (b - a).valMinAbs.natAbs := fun a b => by
      rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
    rw [e (crd x₁.val j), e (crd (P.fine x₁).val j)]
    exact ⟨h'.1, h'.2.trans_eq (by omega)⟩

end SigmaModel.GluedGraphGrowth
