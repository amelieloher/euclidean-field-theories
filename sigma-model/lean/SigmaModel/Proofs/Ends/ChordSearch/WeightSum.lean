module

public import SigmaModel.Statements.Ends.Power
import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum

/-!
# `CompactBondWeightSum` (P2:L1671–1675)

The sum over all bonds of the weights `exp (-rate * dist (x, e))` is at most a constant times
`rate⁻²`, uniformly in the period. A bond is weighted by the nearer of its two ends, so its
weight is at most the sum of the weights of the ends; then the sums over the sites of
`TorusExpSum` apply. The constant is 64.
-/

public section

open SigmaModel.Compact

namespace SigmaModel

namespace CompactBondWeightSum

/-- The exponential weights of all bonds of a torus around one site. -/
theorem sum_exp_bondDistance_le {R : ℕ} [NeZero R] {rate : ℝ} (h0 : 0 < rate) (h1 : rate < 1)
    (x : Site R R) :
    (∑ e : Bond R, Real.exp (-rate * bondDistance x e)) ≤ 64 * rate⁻¹ ^ 2 := by
  have hbond : ∀ e : Bond R, Real.exp (-rate * bondDistance x e) ≤
      Real.exp (-rate * siteDist x e.1) + Real.exp (-rate * siteDist x (e.1 + step R R e.2)) := by
    intro e
    change _ ≤ _ + Real.exp (-rate * siteDist x e.tip)
    unfold bondDistance
    rcases min_choice (siteDist x e.1) (siteDist x e.tip) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hdir : ∀ i : Fin 2, (∑ y : Site R R, (Real.exp (-rate * siteDist x y) +
      Real.exp (-rate * siteDist x (y + step R R i)))) ≤ (4 / rate) ^ 2 + (4 / rate) ^ 2 := by
    intro i
    have htip : (∑ y : Site R R, Real.exp (-rate * siteDist x (y + step R R i))) =
        ∑ y : Site R R, Real.exp (-rate * siteDist x y) :=
      Equiv.sum_comp (Equiv.addRight (step R R i)) fun y => Real.exp (-rate * siteDist x y)
    rw [Finset.sum_add_distrib, htip]
    exact add_le_add (sum_exp_siteDist_le h0 h1 x) (sum_exp_siteDist_le h0 h1 x)
  refine (Finset.sum_le_sum fun e _ => hbond e).trans ?_
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
  refine (add_le_add (hdir 0) (hdir 1)).trans_eq ?_
  ring

end CompactBondWeightSum

/-- P2:L1671–1675. The weights of all bonds sum to at most `64 * rate⁻²`, on every torus. -/
theorem CompactBondWeightSum.proof : CompactBondWeightSum.Stmt :=
  ⟨64, by norm_num, fun _ _ _ _ h0 h1 x => CompactBondWeightSum.sum_exp_bondDistance_le h0 h1 x⟩

end SigmaModel
