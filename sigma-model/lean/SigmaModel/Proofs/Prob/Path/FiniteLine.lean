module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite line distance bound for P2:L4596, L6209. -/

public section

namespace SigmaModel.ProbPath

/-- A bound on consecutive distances gives a bound proportional to index displacement. -/
theorem fin_dist_le_of_succ {E : Type*} [PseudoMetricSpace E] {a : ℕ}
    (f : Fin (a+1) → E) {d : ℝ}
    (h : ∀ i j, i.val + 1 = j.val → dist (f i) (f j) ≤ d)
    (i j : Fin (a+1)) : dist (f i) (f j) ≤ d * |(i.val : ℝ) - j.val| := by
  let g (k : ℕ) := f ⟨min k a, by omega⟩
  have hg (k : Fin (a+1)) : g k.val = f k := by
    have he : (⟨min k.val a, by omega⟩ : Fin (a+1)) = k :=
      Fin.ext (min_eq_left (by omega))
    exact congrArg f he
  have H (i j : Fin (a+1)) (hij : i.val ≤ j.val) :
      dist (f i) (f j) ≤ d * ((j.val : ℝ) - i.val) := by
    rw [← hg i, ← hg j]
    calc
      _ ≤ ∑ k ∈ Finset.Ico i.val j.val, dist (g k) (g (k+1)) :=
        dist_le_Ico_sum_dist g hij
      _ ≤ ∑ _k ∈ Finset.Ico i.val j.val, d := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        apply h
        dsimp [g]
        omega
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hij]
        ring
  by_cases hij : i.val ≤ j.val
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]
    simpa only [neg_sub] using H i j hij
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (le_of_not_ge hij)))]
    exact H j i (by omega)

end SigmaModel.ProbPath
