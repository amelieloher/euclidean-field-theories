module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry

/-!
# Edge averages of bounded velocity fields, P2:L4945–4947
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Grad Finset

/-- Exponentially weighted edge variation is uniformly bounded by the amplitude
of a bounded field on the periodic lattice. -/
theorem exists_edgeAverage_le_of_norm_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] {E : Type*} [NormedAddCommGroup E]
      (U : ℝ), 0 ≤ U → ∀ v : Site R R → E, (∀ z, ‖v z‖ ≤ U) → ∀ x,
        edgeAverage α v x ≤ C * U := by
  obtain ⟨B₁, hB₁, h₁⟩ := CompactLocalCentres.exp_siteDist_sum (a := 1) one_pos
  obtain ⟨Bα, hBα, hmass⟩ := CompactLocalCentres.exp_siteDist_sum hα
  let c := Real.sqrt (Real.exp 1 * B₁)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) (by linarith))
  refine ⟨2 * Bα * c, by positivity, fun R _ E _ U hU v hv x => ?_⟩
  have hvar (y : Site R R) : edgeVariation v y ≤ c * (2*U) := by
    have hle (z : Site R R) : (if siteDist y z = 1 then ‖v z - v y‖^2 else 0) ≤
        Real.exp 1 * (2*U)^2 * Real.exp (-1*siteDist y z) := by
      split_ifs with h
      · rw [h, mul_right_comm, ← Real.exp_add]
        norm_num
        have hdiff := (norm_sub_le (v z) (v y)).trans (show ‖v z‖ + ‖v y‖ ≤ 2*U by
          linarith [hv y, hv z])
        exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      · positivity
    have hsum := sum_le_sum (fun z (_ : z ∈ univ) => hle z)
    rw [← mul_sum, mul_right_comm] at hsum
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₁ R y) (Real.exp_nonneg 1)) (sq_nonneg (2*U))
    apply (Real.sqrt_le_sqrt (hsum.trans hmul)).trans_eq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  calc edgeAverage α v x ≤ ∑ y, Real.exp (-α * siteDist x y) * (c*(2*U)) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hvar y) (Real.exp_nonneg _)
    _ ≤ Bα * (c*(2*U)) := by rw [← sum_mul]; gcongr; exact hmass R x
    _ = _ := by ring

end SigmaModel.CalCancelContraction
