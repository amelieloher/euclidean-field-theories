module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Counting lattice points for the moment estimates in Lemma 8.11
(Steps 2 and 4 of the proof). -/

namespace KPZ.BoundedInputProof

/-- Integer points in a coordinate cube of radius `R`. -/
@[expose] public noncomputable def latticeCube (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌈R⌉) ⌈R⌉

public theorem mem_latticeCube {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} {k : ι → ℤ} (h : ∀ j, |(k j : ℝ)| ≤ R) :
    k ∈ latticeCube ι R := by
  rw [latticeCube, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have hR := Int.le_ceil R
  have hj := abs_le.mp (h j)
  constructor
  · have H : ((-⌈R⌉ : ℤ) : ℝ) ≤ k j := by rw [Int.cast_neg]; linarith only [hR, hj.1]
    exact_mod_cast H
  · exact_mod_cast hj.2.trans hR

public theorem latticeCube_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} (hR : 1 ≤ R) :
    ((latticeCube ι R).card : ℝ) ≤ (5 * R) ^ Fintype.card ι := by
  rw [latticeCube, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [Int.card_Icc]
  have hceil := Int.ceil_lt_add_one R
  have he : 0 ≤ ⌈R⌉ + 1 - -⌈R⌉ := by
    have hc : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg (zero_le_one.trans hR)
    omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg he, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg]
  linarith only [hR, hceil]

end KPZ.BoundedInputProof
