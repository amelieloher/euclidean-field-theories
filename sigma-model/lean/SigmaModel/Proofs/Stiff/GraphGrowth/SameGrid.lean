module

public import SigmaModel.Proofs.Stiff.GraphGrowth.Blocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The fine isometry of a match within one grid (for `GluedGraphGrowth`, P2:L2764–2770)

On a transformed axis the margins force every matched interval past the longer intervals, so the
fine lift of the match is one reflection or translation of the whole torus.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.GluedGraphGrowth

variable {g : Grid} {A A' : Finset g.Y} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap g.index id g.index id m)

private theorem coordinate_same (hm : m.sameGrid = true) (Y : neighbourhood A s) (j : Fin 2) :
    ((crd (m.equiv Y).val j).val : ℤ) = m.sign j * (crd Y.val j).val + m.shift j := by
  have h := m.coordinate Y j
  rw [ite_eq_left hm] at h
  fin_cases j <;> exact h

/-- On a transformed axis all matched intervals, and their images, have the length `L`. -/
private theorem past_long (hg : g.Legal) (hP : P.GridOffsets) (hs : g.L ≤ s)
    (hm : m.sameGrid = true) (Y : neighbourhood A s) (j : Fin 2)
    (htr : m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
    g.remainder ≤ (crd Y.val j).val ∧ g.remainder ≤ (crd (m.equiv Y).val j).val := by
  have hr : g.remainder < g.L := hg.2.2.2.1
  obtain ⟨u, hu, hdist⟩ := mem_near.mp Y.2
  have hu0 : u ∈ neighbourhood A s := mem_near.mpr ⟨u, hu, by simp [siteDist]⟩
  have hu' : (m.equiv ⟨u, hu0⟩).val ∈ A' := (m.changed ⟨u, hu0⟩).mp hu
  have hmar : s + 1 ≤ (crd u j).val ∧ (crd u j).val + s + 2 ≤ g.coarse := by
    have h := m.margin u hu j (Or.inr htr)
    fin_cases j <;> exact h
  have htar : s + 1 ≤ (crd (m.equiv ⟨u, hu0⟩).val j).val ∧
      (crd (m.equiv ⟨u, hu0⟩).val j).val + s + 2 ≤ g.coarse := by
    have h := m.target_margin _ hu' j hm htr
    fin_cases j <;> exact h
  have hcu : ((crd (m.equiv ⟨u, hu0⟩).val j).val : ℤ) =
      m.sign j * (crd u j).val + m.shift j := coordinate_same hm ⟨u, hu0⟩ j
  have hcY := coordinate_same hm Y j
  have hnear : (crd Y.val j - crd u j).valMinAbs.natAbs ≤ s :=
    (axis_le_siteDist _ _ j).trans hdist
  have hval := val_of_near _ _ hnear (by omega) (by omega)
  -- the widths along the whole line through `u`
  have hline : ∀ t : ℕ, ((t : ℤ) - (crd u j).val).natAbs ≤ s → ∀ t' : ℕ,
      (t' : ℤ) = m.sign j * t + m.shift j → (t < g.remainder ↔ t' < g.remainder) := by
    intro t ht t' ht'
    have htR : t < g.coarse := by omega
    have htv : (t : ZMod g.coarse).val = t := ZMod.val_natCast_of_lt htR
    have hmem : setCrd u j (t : ZMod g.coarse) ∈ neighbourhood A s := by
      refine mem_near.mpr ⟨u, hu, ?_⟩
      rw [siteDist_setCrd_self]
      refine (valMinAbs_le_of_cast ((t : ℤ) - (crd u j).val) ?_).trans ht
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hw := block_width P hg hP ⟨_, hmem⟩ j
    have hc := coordinate_same hm ⟨_, hmem⟩ j
    simp only [crd_setCrd, htv] at hw hc
    have e : (crd (m.equiv ⟨_, hmem⟩).val j).val = t' := by omega
    rw [e] at hw
    unfold Grid.width at hw
    split_ifs at hw <;> omega
  have key : g.remainder ≤ (crd Y.val j).val ∧ g.remainder ≤ (crd (m.equiv Y).val j).val := by
    by_contra hcon
    have h0 : 0 < g.remainder := by omega
    rcases m.sign_ok j with h1 | h1
    · have hh : m.shift j ≠ 0 := htr.resolve_left (not_not.mpr h1)
      rw [h1, one_mul] at hcu hcY
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · have hlow : (crd (m.equiv Y).val j).val < g.remainder := by omega
        have := hline (((g.remainder : ℤ) - 1 - m.shift j).toNat) (by omega) (g.remainder - 1)
          (by rw [h1]; omega)
        omega
      · have hlow : (crd Y.val j).val < g.remainder := by omega
        have := hline (g.remainder - 1) (by omega)
          (((g.remainder : ℤ) - 1 + m.shift j).toNat) (by rw [h1]; omega)
        omega
    · rw [h1] at hcu hcY
      by_cases hlow : (crd Y.val j).val < g.remainder
      · have := hline (g.remainder - 1) (by omega)
          ((m.shift j - ((g.remainder : ℤ) - 1)).toNat) (by rw [h1]; omega)
        omega
      · have hlow' : (crd (m.equiv Y).val j).val < g.remainder := by omega
        have := hline ((m.shift j - ((g.remainder : ℤ) - 1)).toNat) (by omega)
          (g.remainder - 1) (by rw [h1]; omega)
        omega
  exact key

/-- The fine lift of the match is `x ↦ ±x + c` on each axis. -/
private theorem fine_image (hg : g.Legal) (hP : P.GridOffsets) (hs : g.L ≤ s)
    (hm : m.sameGrid = true) (j : Fin 2) :
    ∃ c : ℤ, ∀ x : {x : g.X // g.index x ∈ neighbourhood A s},
      crd (P.fine x).val j = (m.sign j : ZMod g.fine) * crd x.val j + (c : ZMod g.fine) := by
  refine ⟨if m.sign j = 1 then g.L * m.shift j
    else g.L * (m.shift j + 1) + 2 * g.remainder - 1, fun x => ?_⟩
  have key : ((crd (P.fine x).val j).val : ℤ) = m.sign j * (crd x.val j).val +
      (if m.sign j = 1 then g.L * m.shift j
        else g.L * (m.shift j + 1) + 2 * g.remainder - 1) := by
    obtain ⟨hw, ho⟩ := offsets P hP x j
    have hc := coordinate_same hm ⟨g.index x.val, x.2⟩ j
    have he : g.index (P.fine x).val = (m.equiv ⟨g.index x.val, x.2⟩).val := P.fine_block x
    rw [← he] at hc
    have h1 := (interval hg x.val j).1
    have h2 := (interval hg (P.fine x).val j).1
    have htr : (m.sign j ≠ 1 ∨ m.shift j ≠ 0) →
        g.remainder ≤ (crd (g.index x.val) j).val ∧
        g.remainder ≤ (crd (g.index (P.fine x).val) j).val := by
      intro h
      have := past_long P hg hP hs hm ⟨g.index x.val, x.2⟩ j h
      rwa [← he] at this
    generalize (crd x.val j).val = z at *
    generalize (crd (P.fine x).val j).val = z' at *
    generalize (crd (g.index x.val) j).val = y at *
    generalize (crd (g.index (P.fine x).val) j).val = y' at *
    by_cases hsg : m.sign j = 1
    · rw [ite_eq_left hsg] at ho ⊢
      rw [hsg, one_mul] at hc ⊢
      by_cases hsh : m.shift j = 0
      · obtain rfl : y' = y := by omega
        rw [hsh, mul_zero]
        omega
      · obtain ⟨hy, hy'⟩ := htr (Or.inr hsh)
        rw [start_of_le g hy] at ho h1
        rw [start_of_le g hy'] at ho h2
        have e : (g.L : ℤ) * y' = g.L * y + g.L * m.shift j := by
          rw [hc]; ring
        have e' : (z' : ℤ) - ((g.L * y' + g.remainder : ℕ) : ℤ) =
            (z : ℤ) - ((g.L * y + g.remainder : ℕ) : ℤ) := by omega
        push_cast at e'
        linarith
    · have hm1 : m.sign j = -1 := (m.sign_ok j).resolve_left hsg
      rw [ite_eq_right hsg] at ho ⊢
      rw [hm1] at hc ⊢
      obtain ⟨hy, hy'⟩ := htr (Or.inl hsg)
      have hwidth : g.width y = g.L := by
        unfold Grid.width
        rw [ite_eq_right (by omega), add_zero]
      rw [start_of_le g hy] at ho h1
      rw [start_of_le g hy'] at ho h2
      rw [hwidth] at ho
      have e : (g.L : ℤ) * y' = -(g.L * y) + g.L * m.shift j := by
        rw [hc]; ring
      have e' : ((z : ℤ) - ((g.L * y + g.remainder : ℕ) : ℤ)) +
          ((z' : ℤ) - ((g.L * y' + g.remainder : ℕ) : ℤ)) + 1 = (g.L : ℤ) := by omega
      push_cast at e'
      linarith
  have h := congrArg (fun z : ℤ => (z : ZMod g.fine)) key
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h

/-- Within one grid the matched fine sites are related by an isometry of the whole torus. -/
theorem same_isometry (hg : g.Legal) (hP : P.GridOffsets) (hs : g.L ≤ s)
    (hm : m.sameGrid = true) :
    ∃ T : g.X → g.X, (∀ x y, siteDist (T x) (T y) = siteDist x y) ∧
      ∀ x : {x : g.X // g.index x ∈ neighbourhood A s}, (P.fine x).val = T x.val := by
  choose c hc using fine_image P hg hP hs hm
  refine ⟨fun x => ((m.sign 0 : ZMod g.fine) * x.1 + (c 0 : ZMod g.fine),
    (m.sign 1 : ZMod g.fine) * x.2 + (c 1 : ZMod g.fine)), fun x y => ?_,
    fun x => Prod.ext (hc 0 x) (hc 1 x)⟩
  have h : ∀ (j : Fin 2) (a b d : ZMod g.fine),
      (((m.sign j : ZMod g.fine) * a + d) -
        ((m.sign j : ZMod g.fine) * b + d)).valMinAbs.natAbs = (a - b).valMinAbs.natAbs := by
    intro j a b d
    rcases m.sign_ok j with h | h <;> rw [h]
    · simp
    · rw [← ZMod.natAbs_valMinAbs_neg (a - b)]
      congr 2
      push_cast
      ring
  exact congrArg₂ (· + ·) (h 0 _ _ _) (h 1 _ _ _)

end SigmaModel.GluedGraphGrowth
