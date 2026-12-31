module

public import SigmaModel.Statements.Del.InsertionPath
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Stiff.GridStrip.BlockWeight

/-!
# u.del.children (P2:L4003–4009, L4408): `DelChildFaces.proof`

The child block of a coarse site contains the `L × L` square at its corner, so it has at least
`L²` sites. Unique parents are the fibres of `Grid.index`. For the displacement bound, the lifted
block with coordinate `m` starts at `L m + e m`, where the excess `e` is monotone and grows by the
remainder `r < L` over one coarse period.
-/

public section

namespace SigmaModel

open Compact CompactGridFacts Del

namespace DelChildFaces

/-- The `L × L` square at the corner of a child block lies inside the block. -/
private theorem axis_child {g : Grid} (hg : g.Legal) (y : ZMod g.coarse) {a : ℕ} (ha : a < g.L) :
    axisStart g.L g.remainder y.val + a < g.fine ∧
      (axisIndex g.L g.remainder (axisStart g.L g.remainder y.val + a) : ZMod g.coarse) = y := by
  have hL : 0 < g.L := by omega
  have hw : g.L ≤ g.width y.val := Nat.le_add_right _ _
  have hs := start_succ g y.val
  constructor
  · have hy : y.val + 1 ≤ g.coarse := ZMod.val_lt y
    have h := (start_strict (r := g.remainder) hL).monotone hy
    rw [axisStart_end hg] at h
    omega
  · rw [axisIndex_eq hL (Nat.le_add_right _ _) (by omega), ZMod.natCast_zmod_val]

private def childPoint (g : Grid) (p : g.Y) (a : ℕ × ℕ) : g.X :=
  (((axisStart g.L g.remainder p.1.val + a.1 : ℕ) : ZMod g.fine),
   ((axisStart g.L g.remainder p.2.val + a.2 : ℕ) : ZMod g.fine))

private theorem index_childPoint {g : Grid} (hg : g.Legal) (p : g.Y) {a : ℕ × ℕ}
    (h₁ : a.1 < g.L) (h₂ : a.2 < g.L) : g.index (childPoint g p a) = p := by
  have c₁ := axis_child hg p.1 h₁
  have c₂ := axis_child hg p.2 h₂
  simp only [Grid.index, childPoint, ZMod.val_natCast_of_lt c₁.1, ZMod.val_natCast_of_lt c₂.1,
    c₁.2, c₂.2]

private theorem sq_le_card_block {g : Grid} (hg : g.Legal) (p : g.Y) :
    g.L ^ 2 ≤ (g.block p).card := by
  have h := Finset.card_le_card_of_injOn (childPoint g p)
    (s := Finset.range g.L ×ˢ Finset.range g.L) (t := g.block p) ?_ ?_
  · simpa [sq] using h
  · intro a ha
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at ha
    simp only [Grid.block, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact index_childPoint hg p ha.1 ha.2
  · intro a ha b hb hab
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at ha hb
    have h₁ := congrArg (fun x : g.X => x.1.val) hab
    have h₂ := congrArg (fun x : g.X => x.2.val) hab
    simp only [childPoint, ZMod.val_natCast_of_lt (axis_child hg p.1 ha.1).1,
      ZMod.val_natCast_of_lt (axis_child hg p.1 hb.1).1] at h₁
    simp only [childPoint, ZMod.val_natCast_of_lt (axis_child hg p.2 ha.2).1,
      ZMod.val_natCast_of_lt (axis_child hg p.2 hb.2).1] at h₂
    exact Prod.ext (by omega) (by omega)

private theorem index_refineCorner {g : Grid} (hg : g.Legal) (p : g.Y) :
    g.index (refineCorner g p) = p := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  exact index_childPoint hg p (a := (0, 0)) hL hL

/-- Excess of the start of the lifted block over the regular position `L m`. -/
private noncomputable def excess (g : Grid) (m : ℤ) : ℤ := GridStrip.start g m - g.L * m

private theorem excess_mono {g : Grid} (hg : g.Legal) : Monotone (excess g) := by
  apply monotone_int_of_le_succ
  intro m
  have hw : g.L ≤ GridStrip.wd g m := Nat.le_add_right _ _
  unfold excess
  rw [GridStrip.start_add_one hg, mul_add, mul_one]
  omega

private theorem excess_period {g : Grid} (hg : g.Legal) (m : ℤ) :
    excess g (m + g.coarse) = excess g m + g.remainder := by
  have hc : (g.coarse : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne g.coarse
  have hr : (g.remainder : ℤ) = g.fine - g.L * g.coarse := by
    rw [Grid.remainder, Nat.cast_sub hg.2.2.1, Nat.cast_mul]
  have hs : GridStrip.start g (m + g.coarse) = GridStrip.start g m + g.fine := by
    simp only [GridStrip.start, Int.add_emod_right,
      Int.add_ediv_of_dvd_right (dvd_refl (g.coarse : ℤ)), Int.ediv_self hc]
    ring
  unfold excess
  rw [hs, hr]
  ring

private theorem displacement {g : Grid} (hg : g.Legal) (p x : ℤ)
    (h : |g.liftAxis x - p| ≤ g.coarse) :
    |x - GridStrip.start g p - g.L * (g.liftAxis x - p)| ≤ 3 * g.L := by
  have hx := GridStrip.liftAxis_start hg x
  have hw := GridStrip.wd_eq g (g.liftAxis x)
  have hr := hg.2.2.2.1
  rw [abs_le] at h
  have h₁ := excess_mono hg (show g.liftAxis x ≤ p + g.coarse by omega)
  have h₂ := excess_mono hg (show p ≤ g.liftAxis x + g.coarse by omega)
  rw [excess_period hg] at h₁ h₂
  have e : x - GridStrip.start g p - g.L * (g.liftAxis x - p) =
      (x - GridStrip.start g (g.liftAxis x)) + (excess g (g.liftAxis x) - excess g p) := by
    unfold excess
    ring
  rw [e, abs_le]
  omega

end DelChildFaces

theorem DelChildFaces.proof : DelChildFaces.Stmt := by
  intro g hg
  refine ⟨fun p => ⟨DelChildFaces.sq_le_card_block hg p, DelChildFaces.index_refineCorner hg p⟩,
    fun x => ⟨g.index x, ?_, fun p hp => ?_⟩, fun p x h => DelChildFaces.displacement hg p x h⟩
  · simp [Grid.block]
  · simp only [Grid.block, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp.symm

end SigmaModel
