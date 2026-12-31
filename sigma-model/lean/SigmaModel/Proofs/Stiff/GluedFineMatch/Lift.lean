module

public import SigmaModel.Proofs.Moves.FineMatch.Squares
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lifting matches along fine paths (for `GluedFineMatch`, P2:L973–978, L2764–2770)

* `fine_apply_path`: the fine lift moves an offset by the signs of the match as soon as all sites
  on the way have their blocks away from the boundary of the patch. Compare
  `FineMatch.fine_apply_add`, which asks the fine length of the offset to fit in the block margin.
* `near_index`, `far_of_margin`, `val_offs_far`: fine distances, blocks and cuts.
-/

public section

namespace SigmaModel.GluedFineMatch

open SigmaModel.Compact SigmaModel.FineMatch

/-! ### Fine paths -/

section Path

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {S : ℕ} {m : Match A A' S}
  {P : RulePatchMap g.index id g'.index id m}

/-- The fine lift moves an offset by the signs of the match, if every offset of at most that
length leads from `x` to a site whose block is inside the patch with one step to spare. -/
theorem fine_apply_path (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {t n : ℕ}
    (ht : t + 1 ≤ S) (x : {x : g.X // g.index x ∈ neighbourhood A S})
    (hall : ∀ w : ℤ × ℤ, w.1.natAbs + w.2.natAbs ≤ n →
      g.index (x.val + offs g.fine w) ∈ neighbourhood A t)
    (v : ℤ × ℤ) (hv : v.1.natAbs + v.2.natAbs ≤ n)
    (x' : {x : g.X // g.index x ∈ neighbourhood A S}) (hx : x'.val = x.val + offs g.fine v) :
    (P.fine x').val = (P.fine x).val + offs g'.fine (turn m.sign v) := by
  induction h : v.1.natAbs + v.2.natAbs generalizing v x' with
  | zero =>
    have h0 : v = 0 := by
      apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    subst h0
    rw [offs_zero, add_zero] at hx
    rw [turn_zero, offs_zero, add_zero, Subtype.ext hx]
  | succ k ih =>
    obtain ⟨w, i, hw, hcase⟩ : ∃ (w : ℤ × ℤ) (i : Fin 2), w.1.natAbs + w.2.natAbs = k ∧
        (v = w + unit i ∨ w = v + unit i) := by
      by_cases h1 : 0 < v.1
      · exact ⟨(v.1 - 1, v.2), 0, by dsimp only; omega, Or.inl (by simp [unit])⟩
      by_cases h2 : v.1 < 0
      · exact ⟨(v.1 + 1, v.2), 0, by dsimp only; omega, Or.inr (by simp [unit, Prod.ext_iff])⟩
      by_cases h3 : 0 < v.2
      · exact ⟨(v.1, v.2 - 1), 1, by dsimp only; omega, Or.inl (by simp [unit])⟩
      · exact ⟨(v.1, v.2 + 1), 1, by dsimp only; omega, Or.inr (by simp [unit, Prod.ext_iff])⟩
    have hz : g.index (x.val + offs g.fine w) ∈ neighbourhood A t := hall w (by omega)
    let z : {x : g.X // g.index x ∈ neighbourhood A S} :=
      ⟨x.val + offs g.fine w, nbhd_mono (by omega) hz⟩
    have hPz := ih w (by omega) z rfl hw
    rcases hcase with rfl | hcase
    · have hs := fine_step hg hg' hP z x' i
        (by rw [hx, offs_add, offs_unit, ← add_assoc]) (Or.inl hz) ht
      rw [hs, hPz, turn_add, offs_add, add_assoc]
    · have hs := fine_step hg hg' hP x' z i
        (by
          change x.val + offs g.fine w = x'.val + step g.fine g.fine i
          rw [hx, hcase, offs_add, offs_unit, ← add_assoc])
        (Or.inr hz) ht
      rw [hPz, hcase, turn_add, offs_add, ← add_assoc] at hs
      exact (add_right_cancel hs).symm

end Path

/-! ### Blocks of nearby fine sites -/

/-- Fine distance at most `L k` gives block distance at most `k + 2`. -/
theorem index_dist_mul {g : Grid} (hg : g.Legal) {x y : g.X} {k : ℕ}
    (h : siteDist x y ≤ g.L * k) : siteDist (g.index x) (g.index y) ≤ k + 2 := by
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have h1 := Pred.Distance.finite_index_dist g hg x y
  have h2 : (siteDist x y : ℝ) ≤ g.L * k := by exact_mod_cast h
  have h3 : (siteDist (g.index x) (g.index y) : ℝ) - 2 ≤ k :=
    le_of_mul_le_mul_left (h1.trans h2) hL
  have h4 : (siteDist (g.index x) (g.index y) : ℝ) ≤ (k + 2 : ℕ) := by push_cast; linarith
  exact_mod_cast h4

/-- The block of a site near `y` is near the changed set when the block of `y` is. -/
theorem near_index {g : Grid} (hg : g.Legal) {A : Finset g.Y} {a k t : ℕ} {x y : g.X}
    (hy : g.index y ∈ neighbourhood A a) (h : siteDist x y ≤ g.L * k) (ht : a + (k + 2) ≤ t) :
    g.index x ∈ neighbourhood A t :=
  nbhd_mono ht (nbhd_of_dist hy (index_dist_mul hg h))

/-! ### Sites far from the cut -/

/-- The fine coordinate is at distance at least `K` from the cut. -/
@[expose] def Far (K : ℕ) {R : ℕ} (a : ZMod R) : Prop := K ≤ a.val ∧ a.val + K + 1 ≤ R

/-- A short move from a coordinate far from the cut does not wrap. -/
theorem val_add_far {R K : ℕ} [NeZero R] {a : ZMod R} (ha : Far K a) {v : ℤ}
    (hv : v.natAbs ≤ K) : (((a + (v : ZMod R)).val : ℕ) : ℤ) = a.val + v := by
  have h : a + (v : ZMod R) = (((a.val : ℤ) + v : ℤ) : ZMod R) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  obtain ⟨h1, h2⟩ := ha
  rw [h, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]

/-- If the changed blocks are `S + 1` blocks away from the cut on an axis, then the fine sites
over the blocks within `t ≤ S` of them are `L (S - t + 1)` fine sites away from it. -/
theorem far_of_margin {g : Grid} (hg : g.Legal) {A : Finset g.Y} {S t : ℕ} (ht : t ≤ S)
    (j : Fin 2)
    (hA : ∀ a ∈ A, S + 1 ≤ (![a.1.val, a.2.val] j) ∧ (![a.1.val, a.2.val] j) + S + 2 ≤ g.coarse)
    {x : g.X} (hx : g.index x ∈ neighbourhood A t) :
    Far (g.L * (S - t + 1)) (![x.1, x.2] j) := by
  obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hx
  have hm := hA a ha
  have hp := CompactMinimumComparison.partition_index g hg x j
  -- the block coordinate is far from the cut
  have key (u b : ZMod g.coarse) (h1 : S + 1 ≤ b.val) (h2 : b.val + S + 2 ≤ g.coarse)
      (h3 : (u - b).valMinAbs.natAbs ≤ t) :
      S - t + 1 ≤ u.val ∧ u.val + (S - t) + 2 ≤ g.coarse := by
    obtain ⟨d, hdef⟩ : ∃ d : ℤ, d = (u - b).valMinAbs := ⟨_, rfl⟩
    have hu : u = b + (d : ZMod g.coarse) := by
      rw [hdef, ZMod.coe_valMinAbs]
      ring
    rw [← hdef] at h3
    have hfar : Far t b := ⟨by omega, by omega⟩
    have hval := val_add_far hfar (v := d) h3
    rw [← hu] at hval
    omega
  have fine (c Y : ℕ) (hlo : axisStart g.L g.remainder Y ≤ c)
      (hhi : c < axisStart g.L g.remainder (Y + 1)) (h1 : S - t + 1 ≤ Y)
      (h2 : Y + (S - t) + 2 ≤ g.coarse) :
      g.L * (S - t + 1) ≤ c ∧ c + g.L * (S - t + 1) + 1 ≤ g.fine := by
    have hlow : g.L * (S - t + 1) ≤ axisStart g.L g.remainder Y :=
      (Nat.mul_le_mul_left _ h1).trans (Nat.le_add_right _ _)
    have hup : axisStart g.L g.remainder (Y + 1 + (S - t + 1)) ≤ g.fine :=
      (axisStart_mono _ _ (show Y + 1 + (S - t + 1) ≤ g.coarse by omega)).trans_eq
        (axisStart_coarse hg)
    have hstep : axisStart g.L g.remainder (Y + 1) + g.L * (S - t + 1) ≤
        axisStart g.L g.remainder (Y + 1 + (S - t + 1)) := by
      unfold axisStart
      rw [Nat.mul_add g.L (Y + 1)]
      have := min_le_min_right g.remainder (Nat.le_add_right (Y + 1) (S - t + 1))
      omega
    omega
  unfold siteDist at hd
  unfold Far
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, ite_true] at hm hp ⊢
    have h := key (g.index x).1 a.1 hm.1 hm.2 (by omega)
    exact fine _ _ hp.1 hp.2 h.1 h.2
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
      ite_false] at hm hp ⊢
    have h := key (g.index x).2 a.2 hm.1 hm.2 (by omega)
    exact fine _ _ hp.1 hp.2 h.1 h.2

end SigmaModel.GluedFineMatch
