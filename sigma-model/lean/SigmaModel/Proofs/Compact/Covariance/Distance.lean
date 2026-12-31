module

public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Uniform exponential sums on square tori, for P2:L1029–1032 and L1049. -/

public section

namespace SigmaModel.CompactCovarianceAux

/-- The exponential graph-distance mass is bounded uniformly in the torus side. -/
theorem expMass {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-c * (siteDist x y : ℝ)) ≤ M := by
  obtain ⟨M, hM, hb⟩ := Tools.sum_exp_dist hc
  refine ⟨M, hM, fun R _ x => ?_⟩
  let T := Periods.square R R
  refine (Finset.sum_le_sum (fun y _ => ?_)).trans (hb T x)
  apply Real.exp_le_exp.mpr
  have hd := Tools.dist_le_graphDist T x y
  rw [SquareTorus.graphDist_eq] at hd
  exact mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hc.le)

/-- First moments of exponentially decaying rows on square tori. -/
theorem expMoment {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-c * (siteDist x y : ℝ)) * siteDist x y ≤ M := by
  obtain ⟨M, hM, hb⟩ := expMass (half_pos hc)
  refine ⟨(2 / c) * M, by positivity, fun R _ x => ?_⟩
  calc
    _ ≤ ∑ y : Site R R, (2 / c) * Real.exp (-(c / 2) * siteDist x y) := by
      apply Finset.sum_le_sum
      intro y _
      let d : ℝ := siteDist x y
      have hd : 0 ≤ d := Nat.cast_nonneg _
      have hh : d ≤ (2 / c) * Real.exp (c / 2 * d) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith [Real.add_one_le_exp (c / 2 * d)]
      change Real.exp (-c * d) * d ≤ _
      calc
        _ ≤ Real.exp (-c * d) * ((2 / c) * Real.exp (c / 2 * d)) :=
          mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
        _ = _ := by
          rw [← mul_assoc, mul_comm (Real.exp (-c * d)), mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hb R x) (by positivity)

end SigmaModel.CompactCovarianceAux
