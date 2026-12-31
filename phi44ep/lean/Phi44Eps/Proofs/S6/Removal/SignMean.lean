module

public import Phi44Eps.Defs.S6.Signs
public import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Means of functions of signs

`signMean J F` is the mean of a function `F` of the sign vector for the signs with the couplings `J`, written as a quotient of finite sums. It is linear in `F`.
`signTwoPoint J u v` is the mean of the product of two signs; it is nonnegative for a ferromagnet, one for `u = v`, and zero for `u ≠ v` if no coupling joins `u` to
another site.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.SetRemoval

open Signs
open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- The mean of `F(σ)` for the signs with the couplings `J`. -/
@[expose] noncomputable def signMean (J : Matrix V V ℝ) (F : (V → ℤˣ) → ℝ) : ℝ := (∑ s, signWeight 1 J 0 s * F s) / ∑ s : V → ℤˣ, signWeight 1 J 0 s

theorem signTwoPoint_eq_mean (J : Matrix V V ℝ) (u v : V) : signTwoPoint J u v = signMean J fun s => signField 1 s u * signField 1 s v :=
  ferroExpect_top 1 J 0 fun φ => φ u * φ v

theorem signMean_add (J : Matrix V V ℝ) (F F' : (V → ℤˣ) → ℝ) : signMean J (fun s => F s + F' s) = signMean J F + signMean J F' := by
  simp only [signMean, mul_add, sum_add_distrib, add_div]

theorem signMean_sub (J : Matrix V V ℝ) (F F' : (V → ℤˣ) → ℝ) : signMean J (fun s => F s - F' s) = signMean J F - signMean J F' := by
  simp only [signMean, mul_sub, sum_sub_distrib, sub_div]

theorem signMean_const_mul (J : Matrix V V ℝ) (c : ℝ) (F : (V → ℤˣ) → ℝ) : signMean J (fun s => c * F s) = c * signMean J F := by
  simp only [signMean, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

theorem signMean_sum (J : Matrix V V ℝ) {ι : Type*} (t : Finset ι) (F : ι → (V → ℤˣ) → ℝ) :
    signMean J (fun s => ∑ i ∈ t, F i s) = ∑ i ∈ t, signMean J (F i) := by
  simp only [signMean, mul_sum, ← sum_div]
  rw [sum_comm]

theorem signMean_one (J : Matrix V V ℝ) : signMean J (fun _ => 1) = 1 := by
  simp only [signMean, mul_one]
  exact div_self (sum_signWeight_pos 1 J 0).ne'

theorem signMean_nonneg (J : Matrix V V ℝ) {F : (V → ℤˣ) → ℝ} (h : ∀ s, 0 ≤ F s) : 0 ≤ signMean J F :=
  div_nonneg (sum_nonneg fun s _ => mul_nonneg (signWeight_pos 1 J 0 s).le (h s)) (sum_signWeight_pos 1 J 0).le

/-- Every sign vector has a positive probability. -/
theorem eq_zero_of_signMean_nonpos {F : (V → ℤˣ) → ℝ} (h : ∀ s, 0 ≤ F s) (h0 : signMean J F ≤ 0) (s : V → ℤˣ) : F s = 0 := by
  have hZ := sum_signWeight_pos 1 J 0
  have hn (s : V → ℤˣ) : 0 ≤ signWeight 1 J 0 s * F s := mul_nonneg (signWeight_pos 1 J 0 s).le (h s)
  have h1 : ∑ s, signWeight 1 J 0 s * F s = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun s _ => hn s)
    rwa [signMean, div_le_iff₀ hZ, zero_mul] at h0
  have h2 := (sum_eq_zero_iff_of_nonneg fun s _ => hn s).1 h1 s (mem_univ s)
  exact (mul_eq_zero.1 h2).resolve_left (signWeight_pos 1 J 0 s).ne'

theorem signTwoPoint_self (J : Matrix V V ℝ) (v : V) : signTwoPoint J v v = 1 := by
  rw [signTwoPoint_eq_mean]
  simp only [signField_mul_self zero_le_one, signMean_one]

theorem signTwoPoint_nonneg (hJ : IsFerromagnetic J) (u v : V) : 0 ≤ signTwoPoint J u v := by
  rw [signTwoPoint_eq hJ.1]
  refine div_nonneg (tsum_nonneg fun k => ?_) (currentPartition_pos hJ.1).le
  split_ifs
  · exact weight_nonneg hJ k
  · exact le_rfl

theorem signTwoPoint_le_one (J : Matrix V V ℝ) (u v : V) : signTwoPoint J u v ≤ 1 := by
  have h := signMean_nonneg J fun s => sq_nonneg (signField 1 s u - signField 1 s v)
  have e (s : V → ℤˣ) : (signField 1 s u - signField 1 s v) ^ 2 = 2 * 1 - 2 * (signField 1 s u * signField 1 s v) := by
    linear_combination signField_mul_self zero_le_one s u + signField_mul_self zero_le_one s v
  simp only [e] at h
  rw [signMean_sub, signMean_const_mul, signMean_const_mul, signMean_one, ← signTwoPoint_eq_mean] at h
  linarith

/-- A site without couplings to other sites is not correlated with them. -/
theorem signTwoPoint_isolated (hJ : J.IsSymm) {u v : V} (huv : u ≠ v) (h : ∀ w, w ≠ u → J u w = 0) : signTwoPoint J u v = 0 := by
  rw [signTwoPoint_eq hJ, currentSum, tsum_congr (g := fun _ => 0) fun k => ?_, tsum_zero, zero_div]
  split_ifs with hk
  · have hu : u ∈ k.sources := by
      rw [hk, oddSites_pair huv]
      exact mem_insert_self u _
    have hodd : Odd (k.degree u) := (mem_filter.1 hu).2
    have hne : k.degree u ≠ 0 := by
      rintro h0
      rw [h0] at hodd
      exact absurd hodd (by decide)
    obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero hne
    have hmem : u ∈ e.1 := by
      by_contra hm
      exact he (ite_eq_right hm)
    rw [ite_eq_left hmem] at he
    refine prod_eq_zero (mem_univ e) ?_
    obtain ⟨e, hd⟩ := e
    obtain ⟨w, rfl⟩ := hmem
    have hw : w ≠ u := fun hw => hd (Sym2.mk_isDiag_iff.2 hw.symm)
    rw [bondCoupling_mk hJ, h w hw, zero_pow he, zero_div]
  · rfl

end Phi44Eps.Proofs.SetRemoval
