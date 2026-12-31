module

public import SigmaModel.Proofs.Exp.FarPrediction.FullRows

/-! Finite region readout of a short gradient row, with the same plane kernel (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open FarPrediction ObsFold Classical

/-- A row action is unchanged when its nonzero summands are all in the finite
readout and the fields agree on the two sites of those gradient bonds. -/
theorem regional_row_at {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (c₀ : ℝ) (K : EdgeOf G → EdgeOf G → ℝ) (hK : AbsBound K)
    (v : G → Amb n) (q : Config G n) (S : Finset (EdgeOf G)) (r : RowOf G)
    (hv : ∀ x, ‖v x‖ ≤ 1)
    (hr : v (T.tip r.2) - v r.2.1 = T.diff q r.2)
    (hread : ∀ e, K r.2 e ≠ 0 → e ∈ S ∧ v (T.tip e) - v e.1 = T.diff q e) :
    act (rowKer T.step c₀ K) v r =
      if r.1 = 0 then √c₀ • T.diff q r.2 else
        ∑ e ∈ S, K r.2 e • T.diff q e := by
  classical
  rw [act_row T c₀ hK v hv]
  by_cases h : r.1 = 0
  · simp [h,hr]
  · simp only [h, ite_false, act]
    rw [tsum_eq_sum (s := S)]
    · apply Finset.sum_congr rfl
      intro e _
      by_cases he : K r.2 e = 0
      · simp [he]
      · rw [(hread e he).2]
    · intro e he
      have hz : K r.2 e = 0 := by
        by_contra h
        exact he (hread e h).1
      simp [hz]

/-- Equality of two vector fields on the nonzero entries of a row suffices for equality
of its actual finite readout. -/
theorem regional_kernel_at {A J : Type} {n : ℕ} (K : A → J → ℝ) (a : A)
    (S : Finset J) (v w : J → Amb n)
    (h : ∀ j, K a j ≠ 0 → j ∈ S ∧ v j = w j) :
    act K v a = ∑ j ∈ S, K a j • w j := by
  classical
  unfold act
  rw [tsum_eq_sum (s := S)]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : K a j = 0
    · simp [hj]
    · rw [(h j hj).2]
  · intro j hj
    have hz : K a j = 0 := by
      by_contra hn
      exact hj (h j hn).1
    simp [hz]

end SigmaModel.LowExpansionAux
