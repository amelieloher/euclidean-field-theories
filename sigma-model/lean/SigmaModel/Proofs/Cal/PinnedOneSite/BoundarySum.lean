module

public import SigmaModel.Statements.Cal.PinnedSteps
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Stiff.HistoryInput.Geometry

/-!
# `CalPinnedBoundarySum` (P2:L4672–4691)

A block of a legal grid has at most `(L+1)²` sites, so a sum over fine sites of a function of
their block is at most `(L+1)²` times the sum over blocks. With the uniform lattice sum of the
exponential this gives the sum of the decay over all fixed sites outside a neighbourhood of `A`.
-/

public section

namespace SigmaModel.CalPinnedBoundarySum

open Compact Finset

/-- The interval of one block contains the sites with its index. -/
private theorem axis_mem {L r x y : ℕ} (hL : 0 < L) (h : axisIndex L r x = y) :
    axisStart L r y ≤ x ∧ x < axisStart L r y + (L + 1) := by
  unfold axisIndex at h
  unfold axisStart
  split_ifs at h with hx
  · have hy : y < r := by
      rw [← h]
      exact Nat.div_lt_of_lt_mul hx
    rw [min_eq_left hy.le]
    have h1 := Nat.div_add_mod x (L + 1)
    have h2 : x % (L + 1) < L + 1 := Nat.mod_lt x L.succ_pos
    rw [h, Nat.add_mul, one_mul] at h1
    omega
  · have h1 := Nat.div_add_mod (x - r) L
    have h2 := Nat.mod_lt (x - r) hL
    rw [h] at h1
    have h3 : (L + 1) * r = L * r + r := by ring
    have hy : r ≤ y := by
      rw [← h, Nat.le_div_iff_mul_le hL, Nat.mul_comm]
      omega
    rw [min_eq_right hy]
    omega

private theorem axis_lt {g : Grid} (hg : g.Legal) {x : ℕ} (hx : x < g.fine) :
    axisIndex g.L g.remainder x < g.coarse := by
  obtain ⟨_, hL, hle, _, hrc⟩ := hg
  have hr : g.fine = g.L * g.coarse + g.remainder := by
    unfold Grid.remainder
    omega
  unfold axisIndex
  split_ifs with h
  · exact (Nat.div_lt_of_lt_mul h).trans_le hrc
  · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g.L), Nat.mul_comm]
    have h3 : (g.L + 1) * g.remainder = g.L * g.remainder + g.remainder := by ring
    omega

private theorem index_val {g : Grid} (hg : g.Legal) (x : ZMod g.fine) (y : ZMod g.coarse)
    (h : (axisIndex g.L g.remainder x.val : ZMod g.coarse) = y) :
    axisIndex g.L g.remainder x.val = y.val := by
  rw [← h, ZMod.val_natCast_of_lt (axis_lt hg (ZMod.val_lt x))]

/-- A block of a legal grid has at most `(L+1)²` sites. -/
theorem card_block_le (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (g.block Y).card ≤ (g.L + 1) ^ 2 := by
  have hL : 0 < g.L := lt_of_lt_of_le two_pos hg.2.1
  have hmem : ∀ x ∈ g.block Y,
      (axisStart g.L g.remainder Y.1.val ≤ x.1.val ∧
        x.1.val < axisStart g.L g.remainder Y.1.val + (g.L + 1)) ∧
      (axisStart g.L g.remainder Y.2.val ≤ x.2.val ∧
        x.2.val < axisStart g.L g.remainder Y.2.val + (g.L + 1)) := by
    intro x hx
    have h : g.index x = Y := (mem_filter.mp hx).2
    exact ⟨axis_mem hL (index_val hg x.1 Y.1 (congrArg Prod.fst h)),
      axis_mem hL (index_val hg x.2 Y.2 (congrArg Prod.snd h))⟩
  have h := card_le_card_of_injOn (s := g.block Y)
    (t := range (g.L + 1) ×ˢ range (g.L + 1))
    (fun x => (x.1.val - axisStart g.L g.remainder Y.1.val,
      x.2.val - axisStart g.L g.remainder Y.2.val))
    (fun x hx => by
      have := hmem x hx
      rw [mem_coe, mem_product, mem_range, mem_range]
      dsimp only
      omega)
    (fun x hx x' hx' he => by
      have h1 := hmem x hx
      have h2 := hmem x' hx'
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (ZMod.val_injective _ (by omega)) (ZMod.val_injective _ (by omega)))
  rwa [card_product, card_range, ← sq] at h

/-- A sum over fine sites of a nonnegative function of the block is at most `(L+1)²` times the
sum over the blocks. -/
theorem sum_index_le (g : Grid) (hg : g.Legal) (f : g.Y → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ x : g.X, f (g.index x) ≤ ((g.L : ℝ) + 1) ^ 2 * ∑ Y, f Y := by
  rw [← sum_fiberwise_of_maps_to (g := g.index) (t := univ) (fun _ _ => mem_univ _),
    mul_sum]
  refine sum_le_sum fun Y _ => ?_
  rw [sum_congr rfl (g := fun _ => f Y) fun x hx => by rw [(mem_filter.mp hx).2],
    sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf Y)
  exact_mod_cast card_block_le g hg Y

/-- The exponential of the block distance summed over the fine sites, uniformly in the side. -/
theorem sum_exp_index_le (L : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℝ, 0 < N ∧ ∀ g : Grid, g.Legal → g.L = L → ∀ y : g.Y,
      ∑ x : g.X, Real.exp (-a * siteDist y (g.index x)) ≤ N := by
  obtain ⟨B, hB, h⟩ := CompactLocalCentres.exp_siteDist_sum ha
  refine ⟨((L : ℝ) + 1) ^ 2 * B, mul_pos (by positivity) (one_pos.trans_le hB), ?_⟩
  intro g hg hgL y
  have h1 := sum_index_le g hg (fun Y => Real.exp (-a * siteDist y Y))
    (fun _ => Real.exp_nonneg _)
  rw [hgL] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h g.coarse y) (by positivity))

end SigmaModel.CalPinnedBoundarySum

namespace SigmaModel

open Compact Stiff Cal Finset CalPinnedBoundarySum

/-- **The decay summed over the fixed sites** (P2:L4672–4691). -/
theorem CalPinnedBoundarySum.proof : CalPinnedBoundarySum.Stmt := by
  intro L c hc
  obtain ⟨N, hN, h⟩ := sum_exp_index_le L (half_pos hc)
  refine ⟨N, hN, fun g hg hgL A B radius hAB => ?_⟩
  have key : ∀ y ∈ A, ∑ z ∈ fixedSites g B, Real.exp (-c * siteDist y (g.index z)) ≤
      N * Real.exp (-(c / 2) * radius) := by
    intro y hy
    have hfar : ∀ z ∈ fixedSites g B,
        Real.exp (-c * siteDist y (g.index z)) ≤
          Real.exp (-(c / 2) * radius) * Real.exp (-(c / 2) * siteDist y (g.index z)) := by
      intro z hz
      have hzB : g.index z ∉ B := by
        simpa [fixedSites, freeSites] using hz
      have hr : (radius : ℝ) ≤ siteDist y (g.index z) := by
        have : ¬ siteDist (g.index z) y ≤ radius := fun hle =>
          hzB (hAB (mem_filter.mpr ⟨mem_univ _, y, hy, hle⟩))
        rw [CompactHistoryInput.siteDist_comm] at this
        exact_mod_cast (Nat.lt_of_not_le this).le
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hr (half_pos hc).le
      linarith
    refine (sum_le_sum hfar).trans ?_
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    refine le_trans ?_ (h g hg hgL y)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Real.exp_nonneg _
  rw [sum_comm]
  refine (sum_le_sum key).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

end SigmaModel
