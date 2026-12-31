module

public import SigmaModel.Defs.Spins
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential

/-!
# Exponential sums over a torus, uniform in the periods

General lemmas used for `CompactBondWeightSum` (P2:L1671–1675): one period of
`exp (-rate * |a|)` sums to at most `4 / rate`, and the weights `exp (-rate * dist (x, y))` of
all sites of a square torus sum to at most `(4 / rate) ^ 2`.
-/

public section

namespace SigmaModel

namespace CompactBondWeightSum

/-- One period of a centred exponential weight. -/
theorem sum_exp_valMinAbs_le {R : ℕ} [NeZero R] {rate : ℝ} (h0 : 0 < rate) (h1 : rate < 1) :
    (∑ a : ZMod R, Real.exp (-rate * a.valMinAbs.natAbs)) ≤ 4 / rate := by
  set z := Real.exp (-rate) with hz
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z < 1 := by
    rw [hz, Real.exp_lt_one_iff]
    linarith
  have hgap : rate / 2 ≤ 1 - z := by
    have h2 : z * (1 + rate) ≤ 1 := by
      calc z * (1 + rate) ≤ z * Real.exp rate := by
            refine mul_le_mul_of_nonneg_left ?_ hz0
            linarith [Real.add_one_le_exp rate]
        _ = 1 := by rw [hz, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hpow : ∀ k : ℕ, Real.exp (-rate * k) = z ^ k := fun k => by
    rw [hz, ← Real.exp_nat_mul, mul_comm]
  have hval : (∑ a : ZMod R, z ^ a.val) ≤ 1 / (1 - z) := by
    have hsum : (∑ a : ZMod R, z ^ a.val) = ∑ k ∈ Finset.range R, z ^ k := by
      cases R with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ n => exact Fin.sum_univ_eq_sum_range (fun k => z ^ k) (n + 1)
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := R) hz0 hz1
    rw [← Finset.range_eq_Ico, pow_zero] at h
    exact hsum.le.trans h
  have hneg : (∑ a : ZMod R, z ^ (-a).val) = ∑ a : ZMod R, z ^ a.val :=
    Equiv.sum_comp (Equiv.neg (ZMod R)) fun a => z ^ a.val
  have hle : ∀ a : ZMod R,
      Real.exp (-rate * a.valMinAbs.natAbs) ≤ z ^ a.val + z ^ (-a).val := by
    intro a
    have h : a.valMinAbs.natAbs = a.val ∨ a.valMinAbs.natAbs = (-a).val := by
      have hlt := a.val_lt
      rw [ZMod.valMinAbs_def_pos]
      split_ifs with h
      · exact Or.inl (Int.natAbs_natCast _)
      · have ha : a ≠ 0 := by
          rintro rfl
          simp at h
        rw [ZMod.neg_val, ite_eq_right ha]
        exact Or.inr (by omega)
    rw [hpow]
    rcases h with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (pow_nonneg hz0 _)
    · exact le_add_of_nonneg_left (pow_nonneg hz0 _)
  calc (∑ a : ZMod R, Real.exp (-rate * a.valMinAbs.natAbs))
      ≤ ∑ a : ZMod R, (z ^ a.val + z ^ (-a).val) := Finset.sum_le_sum fun a _ => hle a
    _ ≤ 1 / (1 - z) + 1 / (1 - z) := by
        rw [Finset.sum_add_distrib, hneg]
        exact add_le_add hval hval
    _ ≤ 1 / (rate / 2) + 1 / (rate / 2) := by
        have := one_div_le_one_div_of_le (half_pos h0) hgap
        linarith
    _ = 4 / rate := by ring

/-- The exponential weights of all sites of a torus around one site. -/
theorem sum_exp_siteDist_le {R : ℕ} [NeZero R] {rate : ℝ} (h0 : 0 < rate) (h1 : rate < 1)
    (x : Site R R) :
    (∑ y : Site R R, Real.exp (-rate * siteDist x y)) ≤ (4 / rate) ^ 2 := by
  have hshift : ∀ c : ZMod R, (∑ a : ZMod R, Real.exp (-rate * (c - a).valMinAbs.natAbs)) =
      ∑ a : ZMod R, Real.exp (-rate * a.valMinAbs.natAbs) := fun c =>
    Equiv.sum_comp (Equiv.subLeft c) fun a => Real.exp (-rate * a.valMinAbs.natAbs)
  have hsplit : (∑ y : Site R R, Real.exp (-rate * siteDist x y)) =
      (∑ a : ZMod R, Real.exp (-rate * (x.1 - a).valMinAbs.natAbs)) *
        ∑ b : ZMod R, Real.exp (-rate * (x.2 - b).valMinAbs.natAbs) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.exp_add, siteDist]
    push_cast
    ring_nf
  rw [hsplit, hshift, hshift, sq]
  have h := sum_exp_valMinAbs_le (R := R) h0 h1
  have hn : 0 ≤ ∑ a : ZMod R, Real.exp (-rate * a.valMinAbs.natAbs) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  exact mul_le_mul h h hn (hn.trans h)

end CompactBondWeightSum

end SigmaModel
