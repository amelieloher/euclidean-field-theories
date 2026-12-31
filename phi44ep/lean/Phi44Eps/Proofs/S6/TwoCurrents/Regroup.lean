module

public import Phi44Eps.Defs.S6.Currents
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Pairs of currents, sorted by their sum

The pairs `(k,k')` with `k + k' = m` are the pairs `(k, m - k)` with `k ≤ m`, a finite set.
-/

public section

open Finset

namespace Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem add_sub_current {k m : Current V} (h : k ≤ m) : k + (m - k) = m := funext fun e => Nat.add_sub_of_le (h e)

omit [Fintype V] [DecidableEq V] in
private theorem add_sub_current_left (k k' : Current V) : k + k' - k = k' := funext fun _ => Nat.add_sub_cancel_left _ _

private theorem bijective_pairs : Function.Bijective fun q : (Σ m : Current V, Iic m) => (q.2.1, q.1 - q.2.1) := by
  constructor
  · rintro ⟨m, k, hk⟩ ⟨m', k', hk'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    change k = k' at h₁
    change m - k = m' - k' at h₂
    subst h₁
    have hm : m = m' := by rw [← add_sub_current (mem_Iic.1 hk), h₂, add_sub_current (mem_Iic.1 hk')]
    subst hm
    rfl
  · rintro ⟨k, k'⟩
    exact ⟨⟨k + k', k, mem_Iic.2 fun _ => Nat.le_add_right _ _⟩, Prod.ext rfl (add_sub_current_left k k')⟩

/-- Pairs of currents, sorted by their sum. -/
private noncomputable def sumEquiv (V : Type) [Fintype V] [DecidableEq V] : (Σ m : Current V, Iic m) ≃ Current V × Current V :=
  Equiv.ofBijective _ bijective_pairs

/-- A convergent sum over pairs of currents is the sum over `m` of the finite sums over the pairs with the sum `m`. -/
theorem tsum_pairs_eq {f : Current V × Current V → ℝ} (hf : Summable f) : ∑' p, f p = ∑' m : Current V, ∑ k ∈ Iic m, f (k, m - k) := by
  have hf' : Summable fun q => f (sumEquiv V q) := (sumEquiv V).summable_iff.2 hf
  have h₁ : ∑' p, f p = ∑' q, f (sumEquiv V q) := ((sumEquiv V).tsum_eq f).symm
  rw [h₁, hf'.tsum_sigma]
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  exact sum_coe_sort (Iic m) fun k => f (k, m - k)

end Phi44Eps.Proofs.TwoCurrents
