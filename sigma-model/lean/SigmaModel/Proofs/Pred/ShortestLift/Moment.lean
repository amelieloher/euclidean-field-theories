module

public import SigmaModel.Statements.Pred.Lift
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Pred.ShortestLift.Bounds

/-! CutShortestLiftMoment, uniform weighted absolute sums, P2:L2355–2360,
L2995–3013. -/

public section

open scoped ENNReal

namespace SigmaModel.Pred.ShortestLift

theorem entry_bound {R : ℕ} (B rate : ℝ) (hB : 0 ≤ B)
    (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : ∀ x y, |D x y| ≤ B * Real.exp (-rate * siteDist x y)) (x y : Lattice) :
    |shortestLift R D x y| ≤ B * Real.exp (-rate * stepNorm (x - y)) := by
  let T := Periods.square R R
  have hd : siteDist 0 (T.proj (y - x)) = siteDist (T.proj x) (T.proj y) := by
    rw [map_sub]
    simp [siteDist, neg_sub]
  unfold shortestLift
  dsimp only
  split
  · rename_i he
    have hn : stepNorm (x - y) = stepNorm (y - x) := by
      rw [← ObsLoads.stepNorm_neg (y - x), neg_sub]
    rw [hn, he, hd, abs_div]
    have hc₀ : (0 : ℝ) ≤ shortestCount R (T.proj (y - x)) := Nat.cast_nonneg _
    rw [abs_of_nonneg hc₀]
    by_cases h : shortestCount R (T.proj (y - x)) = 0
    · change |D (T.proj x) (T.proj y)| / (shortestCount R (T.proj (y - x)) : ℝ) ≤ _
      rw [h, Nat.cast_zero, div_zero]
      positivity
    · have hc : (1 : ℝ) ≤ shortestCount R (T.proj (y - x)) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact (div_le_self (abs_nonneg _) hc).trans (hD _ _)
  · simp
    positivity

end SigmaModel.Pred.ShortestLift

namespace SigmaModel

open SigmaModel.Pred SigmaModel.Pred.ShortestLift

theorem CutShortestLiftMoment.proof : CutShortestLiftMoment.Stmt := by
  intro h rate hh hhr
  let a := rate - h
  have ha : 0 < a := sub_pos.mpr hhr
  let w (z : Lattice) := (1 + (stepNorm z : ℝ)) ^ 2 * Real.exp (-a * stepNorm z)
  have hs : Summable w := summable_stepNorm_poly_exp ha
  have hw (z : Lattice) : 0 < w z := by dsimp [w]; positivity
  let C := ∑' z, w z
  have hC : 0 < C := hs.tsum_pos (fun z => (hw z).le) 0 (hw 0)
  refine ⟨C, hC, ?_⟩
  intro R _ _ B D hB hD
  have he := entry_bound B rate hB D hD
  have hm (x : Lattice) : Summable (fun y => |shortestLift R D x y| *
        (1 + (stepNorm (x-y) : ℝ))^2 * Real.exp (h * stepNorm (x-y))) ∧
      (∑' y, |shortestLift R D x y| *
        (1 + (stepNorm (x-y) : ℝ))^2 * Real.exp (h * stepNorm (x-y))) ≤ C * B := by
    let e := Equiv.subLeft x
    have hd (y : Lattice) : |shortestLift R D x y| *
        (1 + (stepNorm (x-y) : ℝ))^2 * Real.exp (h * stepNorm (x-y)) ≤ B * w (x-y) := by
      calc
        _ ≤ B * Real.exp (-rate * stepNorm (x-y)) *
            (1 + (stepNorm (x-y) : ℝ))^2 * Real.exp (h * stepNorm (x-y)) := by
              gcongr
              exact he x y
        _ = _ := by
          dsimp [w, a]
          rw [show -(rate - h) * (stepNorm (x - y) : ℝ) =
            -rate * stepNorm (x-y) + h * stepNorm (x-y) by ring, Real.exp_add]
          ring
    have hsum : Summable (fun y => B * w (x-y)) := e.summable_iff.mpr (hs.mul_left B)
    have hdom := hsum.of_nonneg_of_le (fun y => by positivity) hd
    refine ⟨hdom, (hdom.tsum_le_tsum hd hsum).trans_eq ?_⟩
    change (∑' y, (fun z => B * w z) (e y)) = C * B
    calc
      _ = ∑' z, B * w z := e.tsum_eq (fun z => B * w z)
      _ = C * B := by rw [tsum_mul_left, mul_comm]
  refine ⟨he, hm, ?_⟩
  obtain ⟨hsm, hsum⟩ := hm 0
  simp only [zero_sub, ObsLoads.stepNorm_neg] at hsm hsum
  have hd (y : Lattice) : |shortestLift R D 0 y| * Real.exp (h * stepNorm y) ≤
      |shortestLift R D 0 y| * (1 + (stepNorm y : ℝ)) ^ 2 * Real.exp (h * stepNorm y) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hs' := hsm.of_nonneg_of_le (fun _ => by positivity) hd
  exact stripNorm_le_weighted_sum hs' ((hs'.tsum_le_tsum hd hsm).trans hsum)

end SigmaModel

