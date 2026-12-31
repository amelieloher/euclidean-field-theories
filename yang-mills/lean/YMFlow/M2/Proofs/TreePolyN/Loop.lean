module

public import YMFlow.M1.Defs.Gauge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep01

/-!
# TreePolyN: the loop of a link of `ℤ⁴` as a list of signed links

Adapted from M1 `TreeGauge/Lists.lean` and `TreeGauge/StageL.lean` (read-only proofs of Statement 5.13;
copied, specialised to the centre `o = 0` of `ℤ⁴`): `loopHol U 0 z i` is the ordered product of `U f` or
`(U f)⁻¹` along `loopL z i`; the list has at most `Σ|z_α| + 1 + Σ|(z+e_i)_α|` entries, its links lie in the
box between `0` and `z` (resp. `z + e_i`). New: the two paths have no repeated link, so a link occurs at
most three times in a loop.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow

/-! ## Bounds on the entries -/

/-- Both end points of the entry lie in the box. -/
def EntBox (Z : Pt ℤ) (e : Link ℤ × Bool) : Prop := Lib.Graphs.Box Z e.1.1 ∧ Lib.Graphs.Box Z (e.1.1 + unit e.1.2)

theorem segL_spec (Z w0 : Pt ℤ) (k : Dir) (hw : ∀ a, a ≠ k → min 0 (Z a) ≤ w0 a ∧ w0 a ≤ max 0 (Z a))
    (hk : w0 k = 0) : ∀ e ∈ Lib.OneStep.segL w0 k (Z k), e.1.2 = k ∧ EntBox Z e := by
  unfold Lib.OneStep.segL
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    rintro e ⟨j, hj, rfl⟩
    refine ⟨rfl, fun a => ?_, fun a => ?_⟩ <;>
      by_cases ha : a = k <;> simp [ha, Lib.Misc.unit_apply, hk, hw a] <;> subst ha <;> omega
  · simp only [List.mem_map, List.mem_range]
    rintro e ⟨j, hj, rfl⟩
    refine ⟨rfl, fun a => ?_, fun a => ?_⟩ <;>
      by_cases ha : a = k <;> simp [ha, Lib.Misc.unit_apply, hk, hw a] <;> subst ha <;> omega

theorem pathL_spec (z : Pt ℤ) : ∀ e ∈ Lib.OneStep.pathL z, EntBox z e := by
  have key : ∀ m : Dir, ∀ e ∈ Lib.OneStep.segL (Lib.Graphs.offPt z m) m (z m), EntBox z e := by
    intro m e he
    refine (segL_spec z (Lib.Graphs.offPt z m) m (fun a ha => ?_) ?_ e he).2
    · by_cases h : (a : ℕ) < m <;> simp [Lib.Graphs.offPt, h]
    · simp [Lib.Graphs.offPt]
  intro e he
  simp only [Lib.OneStep.pathL, List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · exact key 0 e he
  · exact key 1 e he
  · exact key 2 e he
  · exact key 3 e he

theorem mem_invL {L : List (Link ℤ × Bool)} {e : Link ℤ × Bool} (h : e ∈ Lib.OneStep.invL L) :
    ∃ b ∈ L, e.1 = b.1 := by
  simp only [Lib.OneStep.invL, List.mem_map, List.mem_reverse] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, rfl⟩

theorem loopL_bound (z : Pt ℤ) (i : Dir) (B : ℤ) (hz : ∀ a, |z a| ≤ B)
    (hz' : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ B) :
    ∀ e ∈ Lib.OneStep.loopL z i, (∀ a, |e.1.1 a| ≤ B) ∧ ∀ a, |(e.1.1 + (unit e.1.2 : Pt ℤ)) a| ≤ B := by
  have key : ∀ Z : Pt ℤ, (∀ a, |Z a| ≤ B) → ∀ e : Link ℤ × Bool, EntBox Z e →
      (∀ a, |e.1.1 a| ≤ B) ∧ ∀ a, |(e.1.1 + (unit e.1.2 : Pt ℤ)) a| ≤ B := fun Z hZ e he =>
    ⟨fun a => (he.1.abs_le a).trans (hZ a), fun a => (he.2.abs_le a).trans (hZ a)⟩
  intro e he
  simp only [Lib.OneStep.loopL, List.mem_append, List.mem_singleton] at he
  rcases he with (he | rfl) | he
  · exact key z hz e (pathL_spec z e he)
  · exact ⟨hz, hz'⟩
  · obtain ⟨b, hb, h1⟩ := mem_invL he
    rw [h1]
    exact key _ hz' b (pathL_spec _ b hb)

theorem length_segL (w0 : Pt ℤ) (k : Dir) (t : ℤ) : (Lib.OneStep.segL w0 k t).length = t.natAbs := by
  unfold Lib.OneStep.segL
  split_ifs with h <;> simp <;> omega

theorem length_loopL (z : Pt ℤ) (i : Dir) :
    (Lib.OneStep.loopL z i).length = ((z 0).natAbs + (z 1).natAbs + (z 2).natAbs + (z 3).natAbs) + 1 +
      (((z + (unit i : Pt ℤ)) 0).natAbs + ((z + (unit i : Pt ℤ)) 1).natAbs +
        ((z + (unit i : Pt ℤ)) 2).natAbs + ((z + (unit i : Pt ℤ)) 3).natAbs) := by
  simp only [Lib.OneStep.loopL, Lib.OneStep.invL, Lib.OneStep.pathL, List.length_append, List.length_map, List.length_reverse,
    List.length_singleton, length_segL]

theorem length_loopL_le (z : Pt ℤ) (i : Dir) (B B' : ℕ) (hz : ∀ a, |z a| ≤ B)
    (hz1 : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ B') : (Lib.OneStep.loopL z i).length ≤ 4 * B + 1 + 4 * B' := by
  rw [length_loopL]
  have h0 := Lib.Misc.natAbs_le_of_abs_le (hz 0)
  have h1 := Lib.Misc.natAbs_le_of_abs_le (hz 1)
  have h2 := Lib.Misc.natAbs_le_of_abs_le (hz 2)
  have h3 := Lib.Misc.natAbs_le_of_abs_le (hz 3)
  have g0 := Lib.Misc.natAbs_le_of_abs_le (hz1 0)
  have g1 := Lib.Misc.natAbs_le_of_abs_le (hz1 1)
  have g2 := Lib.Misc.natAbs_le_of_abs_le (hz1 2)
  have g3 := Lib.Misc.natAbs_le_of_abs_le (hz1 3)
  omega

theorem abs_add_unit_le {z : Pt ℤ} {r : ℕ} (hz : ∀ a, |z a| ≤ r) (i a : Dir) :
    |(z + (unit i : Pt ℤ)) a| ≤ ((r + 1 : ℕ) : ℤ) := by
  calc |(z + (unit i : Pt ℤ)) a| ≤ |z a| + |(unit i : Pt ℤ) a| := abs_add_le _ _
    _ ≤ ((r + 1 : ℕ) : ℤ) := by have := hz a; have := Lib.Misc.abs_unit_le i a; push_cast; linarith

/-- The loop of a link at distance at most `r` has at most `8r + 9` links, all with both end points at
distance at most `r + 1`. -/
theorem loopL_near (z : Pt ℤ) (i : Dir) (r : ℕ) (hz : ∀ a, |z a| ≤ r) :
    (Lib.OneStep.loopL z i).length ≤ 8 * r + 9 ∧ ∀ e ∈ Lib.OneStep.loopL z i, ∀ a, |e.1.1 a| ≤ ((r + 1 : ℕ) : ℤ) := by
  have h1 := abs_add_unit_le hz i
  refine ⟨?_, fun e he => (loopL_bound z i _ (fun a => (hz a).trans (by push_cast; linarith)) h1
    e he).1⟩
  have := length_loopL_le z i r (r + 1) hz h1
  omega

/-! ## A link occurs at most three times -/

theorem sum_nodup_le {l : List (Link ℤ)} (hl : l.Nodup) (g : Link ℤ → ℝ) (hg : ∀ f, 0 ≤ g f)
    (T : Finset (Link ℤ)) (hT : ∀ f ∉ T, g f = 0) : (l.map g).sum ≤ ∑ f ∈ T, g f := by
  classical
  rw [← List.sum_toFinset g hl]
  calc ∑ f ∈ l.toFinset, g f = ∑ f ∈ l.toFinset ∩ T, g f := by
        refine (Finset.sum_subset Finset.inter_subset_left fun f hf hf' => ?_).symm
        exact hT f fun h => hf' (Finset.mem_inter.2 ⟨hf, h⟩)
    _ ≤ ∑ f ∈ T, g f :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun f _ _ => hg f

/-- A sum over the links of a loop of a function supported on `T` is at most three times the sum over
`T`. -/
theorem sum_loopL_le (z : Pt ℤ) (i : Dir) (g : Link ℤ → ℝ) (hg : ∀ f, 0 ≤ g f)
    (T : Finset (Link ℤ)) (hT : ∀ f ∉ T, g f = 0) :
    ((Lib.OneStep.loopL z i).map fun a => g a.1).sum ≤ 3 * ∑ f ∈ T, g f := by
  have hp : ∀ w : Pt ℤ, ((Lib.OneStep.pathL w).map fun a => g a.1).sum ≤ ∑ f ∈ T, g f := fun w => by
    have := sum_nodup_le (Lib.OneStep.pathL_fst_nodup w) g hg T hT
    rwa [List.map_map] at this
  have hinv : ((Lib.OneStep.invL (Lib.OneStep.pathL (z + unit i))).map fun a => g a.1).sum =
      ((Lib.OneStep.pathL (z + unit i)).map fun a => g a.1).sum := by
    simp [Lib.OneStep.invL, List.map_map, Function.comp_def, List.sum_reverse]
  have hmid : g (z, i) ≤ ∑ f ∈ T, g f := by
    by_cases h : (z, i) ∈ T
    · exact Finset.single_le_sum (fun f _ => hg f) h
    · rw [hT _ h]; exact Finset.sum_nonneg fun f _ => hg f
  simp only [Lib.OneStep.loopL, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [hinv]
  linarith [hp z, hp (z + unit i)]

end YMFlow.M2.Proofs.TreePolyN
