module

public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc21

/-!
# Schur kernels as bounded operators on `ℓ²` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {ι κ : Type}

/-! ## Exchange of a pairing -/

/-! ## The operator -/

section Op

variable (X : ι → ι → ℝ) {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') (hX : Lib.Misc.RowB X S)
  (hX' : Lib.Misc.RowB (Lib.Misc.ktr X) S')

theorem kop_apply (x : Lib.Misc.L2 ι) (i : ι) : Lib.Misc.kop X hS hS' hX hX' x i = Lib.Misc.kact X x i := rfl

theorem kop_single [DecidableEq ι] (j i : ι) : Lib.Misc.kop X hS hS' hX hX' (lp.single 2 j 1) i = X i j := by
  rw [kop_apply, Lib.Misc.kact, tsum_eq_single j]
  · simp
  · intro j' hj'
    rw [lp.single_apply_ne _ _ _ hj', mul_zero]

theorem partial_apply [DecidableEq ι] (x : Lib.Misc.L2 ι) (s : Finset ι) (j : ι) :
    (∑ i ∈ s, lp.single 2 i (x i) : Lib.Misc.L2 ι) j = if j ∈ s then x j else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  exact Finset.sum_ite_eq s j _

/-- Coercivity extends from the finitely supported vectors to `ℓ²`. -/
theorem kop_coercive [DecidableEq ι] {c : ℝ}
    (h : ∀ (s : Finset ι) (a : ι → ℝ), c * ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * X i j * a j)
    (x : Lib.Misc.L2 ι) : c * ‖x‖ ^ 2 ≤ inner ℝ x (Lib.Misc.kop X hS hS' hX hX' x) := by
  set Y := Lib.Misc.kop X hS hS' hX hX'
  have ht : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, lp.single 2 i (x i)) Filter.atTop
      (nhds x) := (lp.hasSum_single (by norm_num) x)
  have hcont : Continuous fun z : Lib.Misc.L2 ι => inner ℝ z (Y z) - c * ‖z‖ ^ 2 := by fun_prop
  have hlim := (hcont.tendsto x).comp ht
  refine sub_nonneg.1 (ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_))
  simp only [Function.comp_apply]
  set z : Lib.Misc.L2 ι := ∑ i ∈ s, lp.single 2 i (x i)
  have hz : ∀ j, z j = if j ∈ s then x j else 0 := partial_apply x s
  have hn : ‖z‖ ^ 2 = ∑ i ∈ s, x i ^ 2 := by
    rw [Lib.Misc.L2.norm_sq, tsum_eq_sum (s := s) fun j hj => by rw [hz, if_neg hj]; ring]
    exact Finset.sum_congr rfl fun j hj => by rw [hz, if_pos hj]
  have hk : ∀ i, Lib.Misc.kact X z i = ∑ j ∈ s, X i j * x j := by
    intro i
    rw [Lib.Misc.kact, tsum_eq_sum (s := s) fun j hj => by rw [hz, if_neg hj, mul_zero]]
    exact Finset.sum_congr rfl fun j hj => by rw [hz, if_pos hj]
  have hi : inner ℝ z (Y z) = ∑ i ∈ s, ∑ j ∈ s, x i * X i j * x j := by
    rw [Lib.Misc.inner_kop, tsum_eq_sum (s := s) fun i hi => by rw [hz, if_neg hi, zero_mul]]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hz, if_pos hi, hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hi, hn, sub_nonneg]
  exact h s x

end Op

end YMFlow.M1.Fluctuation
