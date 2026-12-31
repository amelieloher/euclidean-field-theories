module

public import Phi44Eps.Defs.S6.Colourings
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Families of currents and colourings of their sum

Paper, line 1254: "If we write `k` in all possible ways as the sum of four currents with given sources, then the products of their weights add up to `J^k/k!` times the
number of colourings of `k` for which the edges of the four colours have these sources."

* `card_fibres`: the number of maps `Fin n → κ` with prescribed sizes of the fibres is a multinomial coefficient.
* `weight_mul_sum`: at a fixed current `k`, the sum over the colourings of `k` is a sum over the families of currents with the sum `k`.
* `hasSum_colourings`: a sum over all families of currents, sorted by their sum.
-/

public section

open Finset
open scoped Nat

namespace Phi44Eps.Proofs.SignsLower

private theorem card_fibres_succ {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) (m : κ → ℕ) :
    #{a : Fin (n + 1) → κ | ∀ s, #{i | a i = s} = m s} =
      ∑ r, #{a : Fin n → κ | ∀ s, (if r = s then 1 else 0) + #{i | a i = s} = m s} := by
  simp only [card_filter (fun a : Fin (n + 1) → κ => _), card_filter (fun a : Fin n → κ => _)]
  rw [← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  congr 1
  refine propext (forall_congr' fun s => ?_)
  rw [Fin.card_filter_univ_succ]
  by_cases h : r = s <;> simp [Fin.consEquiv, h, add_comm]

/-- The number of maps with prescribed sizes of the fibres. -/
theorem card_fibres {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) (m : κ → ℕ) (h : ∑ r, m r = n) :
    #{a : Fin n → κ | ∀ s, #{i | a i = s} = m s} * ∏ r, (m r)! = n ! := by
  induction n generalizing m with
  | zero =>
    have h0 (r : κ) : m r = 0 := (sum_eq_zero_iff.1 h) r (mem_univ r)
    simp [h0]
  | succ n ih =>
    have key (r : κ) : #{a : Fin n → κ | ∀ s, (if r = s then 1 else 0) + #{i | a i = s} = m s} * ∏ s, (m s)! = m r * n ! := by
      obtain h0 | hpos := Nat.eq_zero_or_pos (m r)
      · rw [h0, zero_mul, filter_eq_empty_iff.2, card_empty, zero_mul]
        intro a _ ha
        have := ha r
        rw [ite_eq_left rfl, h0] at this
        omega
      · have hsum : ∑ s, Function.update m r (m r - 1) s = n := by
          rw [sum_update_of_mem (mem_univ r)]
          rw [← add_sum_erase _ _ (mem_univ r), ← sdiff_singleton_eq_erase] at h
          omega
        have hset : ({a : Fin n → κ | ∀ s, (if r = s then 1 else 0) + #{i | a i = s} = m s} : Finset (Fin n → κ)) =
            ({a : Fin n → κ | ∀ s, #{i | a i = s} = Function.update m r (m r - 1) s} : Finset (Fin n → κ)) := by
          refine filter_congr fun a _ => forall_congr' fun s => ?_
          obtain rfl | hs := eq_or_ne r s
          · rw [ite_eq_left rfl, Function.update_self]
            omega
          · rw [ite_eq_right hs, Function.update_of_ne hs.symm, zero_add]
        have hprod : ∏ s, (m s)! = m r * ∏ s, (Function.update m r (m r - 1) s)! := by
          rw [← mul_prod_erase _ _ (mem_univ r), ← mul_prod_erase univ (fun s => (Function.update m r (m r - 1) s)!) (mem_univ r),
            Function.update_self, ← mul_assoc, Nat.mul_factorial_pred hpos.ne']
          congr 1
          exact prod_congr rfl fun s hs => by rw [Function.update_of_ne (ne_of_mem_erase hs)]
        rw [hset, hprod, mul_left_comm, ih _ hsum]
    rw [card_fibres_succ, sum_mul, sum_congr rfl fun r _ => key r, ← sum_mul, h, Nat.factorial_succ]

variable {V : Type} [Fintype V] [DecidableEq V] {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem card_current (k : Current V) (q : κ → Current V) :
    #{c : Colouring k κ | c.current = q} = ∏ e, #{a : Fin (k e) → κ | ∀ s, #{i | a i = s} = q s e} := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, Colouring.current]
  exact forall_comm

/-- The product of the weights of a family of currents is the weight of the sum times a number of colourings. -/
private theorem prod_weight (J : Matrix V V ℝ) (q : κ → Current V) (k : Current V) (h : ∑ r, q r = k) :
    ∏ r, (q r).weight J = k.weight J * #{c : Colouring k κ | c.current = q} := by
  rw [card_current, Nat.cast_prod]
  simp only [Current.weight]
  rw [prod_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have he : ∑ r, q r e = k e := by rw [← h, Finset.sum_apply]
  have hc := card_fibres (k e) (fun r => q r e) he
  rw [prod_div_distrib, prod_pow_eq_pow_sum, he, ← hc, Nat.cast_mul, Nat.cast_prod]
  have h₁ : ∏ r, ((q r e)! : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun r _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₂ : (#{a : Fin (k e) → κ | ∀ s, #{i | a i = s} = q s e} : ℝ) ≠ 0 := by
    intro h0
    rw [Nat.cast_eq_zero.1 h0, zero_mul] at hc
    exact Nat.factorial_ne_zero _ hc.symm
  field_simp

/-- The families of currents with the sum `k`, at a fixed current `k`. -/
theorem weight_mul_sum (J : Matrix V V ℝ) (k : Current V) (F : (κ → Current V) → ℝ) :
    HasSum (fun q : κ → Current V => if ∑ r, q r = k then (∏ r, (q r).weight J) * F q else 0)
      (k.weight J * ∑ c : Colouring k κ, F c.current) := by
  classical
  have hcur (c : Colouring k κ) : ∑ r, c.current r = k := funext fun e => by rw [Finset.sum_apply, c.sum_current]
  have h : ∑ q ∈ univ.image (fun c : Colouring k κ => c.current), (if ∑ r, q r = k then (∏ r, (q r).weight J) * F q else 0) =
      k.weight J * ∑ c : Colouring k κ, F c.current := by
    rw [← sum_fiberwise_of_maps_to (g := fun c : Colouring k κ => c.current) (t := univ.image fun c : Colouring k κ => c.current)
      fun c _ => mem_image_of_mem _ (mem_univ c), mul_sum]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨c, _, rfl⟩ := mem_image.1 hq
    rw [ite_eq_left (hcur c), prod_weight J _ k (hcur c), sum_congr rfl fun c' hc' => by rw [(mem_filter.1 hc').2], sum_const,
      nsmul_eq_mul, mul_assoc]
  rw [← h]
  refine hasSum_sum_of_ne_finset_zero fun q hq => ?_
  split_ifs with hk
  · have h0 : ({c : Colouring k κ | c.current = q} : Finset (Colouring k κ)) = ∅ :=
      filter_eq_empty_iff.2 fun c _ hc => hq (mem_image.2 ⟨c, mem_univ c, hc⟩)
    rw [prod_weight J q k hk, h0, card_empty, Nat.cast_zero, mul_zero, zero_mul]
  · rfl

/-- **A sum over all families of currents, sorted by their sum.** -/
theorem hasSum_colourings (J : Matrix V V ℝ) (F : (κ → Current V) → ℝ) {x : ℝ}
    (h : HasSum (fun q : κ → Current V => (∏ r, (q r).weight J) * F q) x) :
    HasSum (fun k : Current V => k.weight J * ∑ c : Colouring k κ, F c.current) x := by
  have h' := h.tsum_fiberwise fun q => ∑ r, q r
  refine h'.congr_fun fun k => ?_
  rw [← (weight_mul_sum J k F).tsum_eq,
    _root_.tsum_subtype ((fun q : κ → Current V => ∑ r, q r) ⁻¹' {k}) fun q => (∏ r, (q r).weight J) * F q]
  refine tsum_congr fun q => ?_
  by_cases hq : ∑ r, q r = k
  · rw [ite_eq_left hq, Set.indicator_of_mem (show q ∈ (fun q : κ → Current V => ∑ r, q r) ⁻¹' {k} from hq)]
  · rw [ite_eq_right hq, Set.indicator_of_notMem (show q ∉ (fun q : κ → Current V => ∑ r, q r) ⁻¹' {k} from hq)]

end Phi44Eps.Proofs.SignsLower
