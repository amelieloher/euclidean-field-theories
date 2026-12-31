module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Counting disjoint placements of the exterior labels

For GPPS Lemmas 3.42–3.44, use labeled exterior bond copies. The count at a
block is a falling factorial. Excluding coincidences between the two colours
amounts to choosing one injection that avoids both lists of source marks.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.GPPS.Switch

section Placement

variable {X I : Type} [Fintype X] [DecidableEq X]

/-- An injective assignment of one colour of exterior endpoints outside a
prescribed set of source marks. -/
public abbrev Placement (I : Type) (S : Finset X) := I ↪ (Sᶜ : Finset X)

/-- Count the independently permitted placements of one colour. -/
public theorem card_placement [Fintype I] (S : Finset X) :
    Nat.card (Placement I S) = (Fintype.card X - S.card).descFactorial (Fintype.card I) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp

end Placement

private theorem descFactorial_normalized (a k : ℕ) :
    Tendsto (fun N : ℕ => (((N - a).descFactorial k : ℕ) : ℝ) / (N : ℝ) ^ k)
      atTop (𝓝 1) := by
  have ht (i : ℕ) : Tendsto (fun N : ℕ => 1 - ((a + i : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (C := ((a + i : ℕ) : ℝ)))
  have hp := tendsto_finsetProd (Finset.range k) (fun i _ => ht i)
  simp only [Finset.prod_const_one] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (a + k), eventually_gt_atTop 0] with N hN hN₀
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN₀.ne'
  have hpow : (N : ℝ) ^ k = ∏ _i ∈ Finset.range k, (N : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Nat.sub_sub, Nat.cast_sub (by omega : a + i ≤ N)]
  field_simp

/-- The collision-free proportion tends to one for any fixed endpoint and
source counts. Each count is on the block before multiplication across sites. -/
public theorem disjoint_placement_ratio (a b s t : ℕ) :
    Tendsto (fun N : ℕ => (((N - (a + b)).descFactorial (s + t) : ℕ) : ℝ) /
      ((((N - a).descFactorial s : ℕ) : ℝ) * (((N - b).descFactorial t : ℕ) : ℝ)))
      atTop (𝓝 1) := by
  have hp := (descFactorial_normalized (a + b) (s + t)).div
    ((descFactorial_normalized a s).mul (descFactorial_normalized b t))
    (by norm_num : (1 : ℝ) * 1 ≠ 0)
  simp only [mul_one, div_one] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only [Pi.div_apply]
  rw [pow_add, div_mul_div_comm, div_div_div_cancel_right₀ (mul_ne_zero
    (pow_ne_zero _ hn) (pow_ne_zero _ hn))]

end Phi44.Proofs.GPPS.Switch
