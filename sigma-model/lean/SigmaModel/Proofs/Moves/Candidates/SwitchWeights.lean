module

public import SigmaModel.Statements.Moves.LocalTests
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# `CompactSwitchWeights` (P2:L1694–1700)

The ordinary multiplier `∏ x, v x` and the high-mass multipliers `1 - v x` add up to at least one,
by induction on the finite product; hence one of them is at least `1/(1+|I|)`.
-/

public section

namespace SigmaModel

/-- Weierstrass' product inequality in the form of P2:L1698. -/
theorem CompactSwitchWeights.one_le_prod_add_sum {I : Type*} (s : Finset I) (v : I → ℝ)
    (hv : ∀ x ∈ s, 0 ≤ v x ∧ v x ≤ 1) :
    1 ≤ (∏ x ∈ s, v x) + ∑ x ∈ s, (1 - v x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ x ∈ s, 0 ≤ v x ∧ v x ≤ 1 := fun x hx => hv x (Finset.mem_insert_of_mem hx)
    have hva := hv a (Finset.mem_insert_self a s)
    have hS : 0 ≤ ∑ x ∈ s, (1 - v x) :=
      Finset.sum_nonneg fun x hx => sub_nonneg.2 (hs x hx).2
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := mul_le_mul_of_nonneg_left (ih hs) hva.1
    have h2 := mul_le_of_le_one_left hS hva.2
    linarith

/-- The ordinary multiplier and the activated high-mass multipliers cover every running input.
P2:L1698–1700. -/
theorem CompactSwitchWeights.proof : CompactSwitchWeights.Stmt := by
  intro I _ v hv
  have hsum := CompactSwitchWeights.one_le_prod_add_sum Finset.univ v fun x _ => hv x
  refine ⟨hsum, ?_⟩
  by_contra h
  rw [not_or, not_exists] at h
  obtain ⟨hprod, hone⟩ := h
  set c : ℝ := 1 / (1 + Fintype.card I) with hc
  have hle : ∑ x, (1 - v x) ≤ Fintype.card I * c := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun x => 1 - v x) c
      fun x _ => (not_le.1 (hone x)).le
    simpa using this
  have htot : c + Fintype.card I * c = 1 := by
    have hpos : (0 : ℝ) < 1 + Fintype.card I := by positivity
    rw [hc]
    field_simp
  have hlt := not_le.1 hprod
  linarith

end SigmaModel
