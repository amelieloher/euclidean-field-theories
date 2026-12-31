module

public import SigmaModel.Defs.Compact.Grid
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# General lemmas used for `TiltPathCount` (P2:L5733–5740)

The number of sites of a block of a grid without remainder, and the bound of a sum of `p`th
powers of weights of sum one by concavity.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.TiltPathCount

/-- On a grid without remainder a block has at most `L²` sites. -/
theorem card_block_le (g : Grid) (hL : 0 < g.L) (hfine : g.fine = g.L * g.coarse) (Y : g.Y) :
    (g.block Y).card ≤ g.L^2 := by
  have hr : g.remainder = 0 := by
    rw [Grid.remainder]
    omega
  have haxis : ∀ a : ZMod g.fine, ∀ y : ZMod g.coarse,
      ((axisIndex g.L g.remainder a.val : ℕ) : ZMod g.coarse) = y → a.val / g.L = y.val := by
    intro a y h
    have h1 : axisIndex g.L g.remainder a.val = a.val / g.L := by simp [axisIndex, hr]
    have h2 : a.val / g.L < g.coarse :=
      Nat.div_lt_of_lt_mul (hfine ▸ ZMod.val_lt a)
    rw [h1] at h
    rw [← h, ZMod.val_natCast_of_lt h2]
  have hmem : ∀ x ∈ g.block Y, x.1.val / g.L = Y.1.val ∧ x.2.val / g.L = Y.2.val := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    exact ⟨haxis _ _ (congrArg Prod.fst h), haxis _ _ (congrArg Prod.snd h)⟩
  have hinj : ∀ a b : ZMod g.fine, a.val / g.L = b.val / g.L → a.val % g.L = b.val % g.L →
      a = b := by
    intro a b h1 h2
    refine ZMod.val_injective _ ?_
    rw [← Nat.div_add_mod a.val g.L, ← Nat.div_add_mod b.val g.L, h1, h2]
  have h := Finset.card_le_card_of_injOn (s := g.block Y)
    (t := Finset.range g.L ×ˢ Finset.range g.L) (fun x => (x.1.val % g.L, x.2.val % g.L))
    (fun x _ => Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hL), Finset.mem_range.mpr (Nat.mod_lt _ hL)⟩)
    (fun x hx z hz he => by
      obtain ⟨hx1, hx2⟩ := hmem x hx
      obtain ⟨hz1, hz2⟩ := hmem z hz
      obtain ⟨he1, he2⟩ := Prod.mk.inj he
      exact Prod.ext (hinj _ _ (hx1.trans hz1.symm) he1) (hinj _ _ (hx2.trans hz2.symm) he2))
  simpa [sq] using h

/-- Concavity of the power: the sum of the `p`th powers of at most `N` weights of sum one is at
most `N^(1-p)`. -/
theorem sum_rpow_le {ι : Type*} (t : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ t, 0 ≤ q i)
    (hsum : ∑ i ∈ t, q i = 1) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (N : ℝ)
    (hN : (t.card : ℝ) ≤ N) : ∑ i ∈ t, (q i)^p ≤ N^(1-p) := by
  have hne : t.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun h => ?_
    simp [h] at hsum
  have hc : (0:ℝ) < t.card := by exact_mod_cast hne.card_pos
  have h := (Real.concaveOn_rpow hp hp1).le_map_sum (t := t) (w := fun _ => (t.card : ℝ)⁻¹)
    (p := q) (fun _ _ => by positivity) (by simp [hc.ne']) hq
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at h
  rw [inv_mul_le_iff₀ hc, Real.inv_rpow hc.le] at h
  refine h.trans (le_trans (le_of_eq ?_)
    (Real.rpow_le_rpow hc.le hN (by linarith : 0 ≤ 1-p)))
  rw [Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]

end SigmaModel.TiltPathCount
