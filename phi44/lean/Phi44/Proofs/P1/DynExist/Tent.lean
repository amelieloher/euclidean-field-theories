module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The tent partition of unity on `ℝ^d`

`tent u = max 0 (1 - |u|)`, and the weights `a ↦ ∏ₖ tent (uₖ - aₖ)` for `a ∈ ℤ^d` sum to `1` at every `u ∈ ℝ^d`; each is
supported in the cube of side `2` around `a`.
-/

@[expose] public section

open scoped ENNReal

namespace Phi44.Proofs.DynExist

/-- The tent function `max 0 (1 - |u|)`. -/
noncomputable def tent (u : ℝ) : ℝ := max 0 (1 - |u|)

theorem tent_nonneg (u : ℝ) : 0 ≤ tent u := le_max_left _ _

theorem tent_le_one (u : ℝ) : tent u ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg u])

theorem continuous_tent : Continuous tent := by
  unfold tent; fun_prop

theorem abs_lt_one_of_tent_ne_zero {u : ℝ} (h : tent u ≠ 0) : |u| < 1 := by
  by_contra hc
  apply h
  unfold tent
  exact le_antisymm (max_le le_rfl (by linarith [not_lt.mp hc])) (le_max_left _ _)

private theorem tent_floor (u : ℝ) : tent (u - ⌊u⌋) = 1 - (u - ⌊u⌋) := by
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  have : u - ⌊u⌋ = Int.fract u := rfl
  unfold tent
  rw [this, abs_of_nonneg h0]
  exact max_eq_right (by linarith)

private theorem tent_floor_add_one (u : ℝ) : tent (u - (⌊u⌋ + 1 : ℤ)) = u - ⌊u⌋ := by
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  have : u - ((⌊u⌋ + 1 : ℤ) : ℝ) = Int.fract u - 1 := by push_cast; unfold Int.fract; ring
  unfold tent
  rw [this, abs_of_nonpos (by linarith)]
  have : Int.fract u = u - ⌊u⌋ := rfl
  rw [max_eq_right (by linarith)]
  linarith

/-- The tents `n ↦ tent (u - n)` form a partition of unity of `ℝ`. -/
theorem tsum_tent (u : ℝ) : ∑' n : ℤ, ENNReal.ofReal (tent (u - n)) = 1 := by
  have hsupp : ∀ n ∉ ({⌊u⌋, ⌊u⌋ + 1} : Finset ℤ), ENNReal.ofReal (tent (u - n)) = 0 := by
    intro n hn
    by_contra hne
    have h1 : tent (u - n) ≠ 0 := fun h => hne (by simp [h])
    have h2 := abs_lt_one_of_tent_ne_zero h1
    rw [abs_lt] at h2
    have h3 := Int.floor_le u
    have h4 := Int.lt_floor_add_one u
    apply hn
    have a1 : (n : ℝ) < u + 1 := by linarith [h2.1]
    have a2 : u - 1 < n := by linarith [h2.2]
    have b1 : n ≤ ⌊u⌋ + 1 := by
      have : (n : ℝ) < ⌊u⌋ + 2 := by linarith
      have : n < ⌊u⌋ + 2 := by exact_mod_cast this
      omega
    have b2 : ⌊u⌋ ≤ n := by
      have : ((⌊u⌋ : ℤ) : ℝ) - 1 < n := by linarith
      have : ⌊u⌋ - 1 < n := by exact_mod_cast this
      omega
    rcases b1.eq_or_lt with h | h
    · simp [h]
    · have : n = ⌊u⌋ := by omega
      simp [this]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega), tent_floor, tent_floor_add_one,
    ← ENNReal.ofReal_add (by linarith [Int.lt_floor_add_one u]) (by linarith [Int.floor_le u])]
  simp

/-- The product tents `a ↦ ∏ₖ tent (uₖ - aₖ)` form a partition of unity of `ℝ^d`. -/
theorem tsum_tent_pi : ∀ (d : ℕ) (u : Fin d → ℝ),
    ∑' a : Fin d → ℤ, ∏ k, ENNReal.ofReal (tent (u k - a k)) = 1 := by
  intro d
  induction d with
  | zero => intro u; simp
  | succ n ih =>
    intro u
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [show (∑' a : ℤ, ENNReal.ofReal (tent (u 0 - a)) * ∑' b : Fin n → ℤ,
          ∏ i : Fin n, ENNReal.ofReal (tent (u i.succ - b i))) = 1 by
      simp_rw [ih (fun i => u i.succ), mul_one]; exact tsum_tent (u 0)]

end Phi44.Proofs.DynExist
