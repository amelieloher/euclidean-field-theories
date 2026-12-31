module

public import SigmaModel.Proofs.Tools.CommonChart.Jets
public import SigmaModel.Statements.Lift.Expansion

/-!
The common box of L4022 contains the charts and is the closure of its
interior. Bounds are uniform in the inverse order.
-/

public section

open Set
namespace SigmaModel.LiftVelocity

open LiftFlat LiftFlatScore LiftFlatProof

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem box_eq (u : ℕ) :
    D.commonBox u =
      Metric.closedBall 0 (Real.log D.strength ^ 45) ×ˢ
        Metric.closedBall 0 (Real.log D.strength ^ u) := by
  ext p
  simp [LiftStepData.commonBox, Metric.mem_closedBall, dist_zero_right, Real.rpow_natCast]

theorem box_norm (hs : 1 ≤ Real.log D.strength) {p : D.CommonCoords}
    (hp : p ∈ D.commonBox 55) : ‖p‖ ≤ Real.log D.strength ^ 55 := by
  rw [show D.commonBox 55 = D.commonBox (55 : ℕ) from rfl, box_eq] at hp
  have h₁ : ‖p.1‖ ≤ Real.log D.strength ^ 45 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
  have h₂ : ‖p.2‖ ≤ Real.log D.strength ^ 55 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
  exact max_le (h₁.trans (pow_le_pow_right₀ hs (by omega))) h₂

theorem box_geometry (hs : 1 ≤ Real.log D.strength) :
    IsClosed (D.commonBox 55) ∧ Convex ℝ (D.commonBox 55) ∧
      (interior (D.commonBox 55)).Nonempty := by
  rw [show D.commonBox 55 = D.commonBox (55 : ℕ) from rfl, box_eq]
  refine ⟨Metric.isClosed_closedBall.prod Metric.isClosed_closedBall, (convex_closedBall _ _).prod
    (convex_closedBall _ _), ?_⟩
  refine ⟨0, ?_⟩
  rw [interior_prod_eq]
  exact ⟨interior_mono Metric.ball_subset_closedBall
    (mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds _ (by positivity))),
    interior_mono Metric.ball_subset_closedBall
    (mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds _ (by positivity)))⟩

/-- Thresholds sufficient for all local physical coordinate multipliers. -/
theorem velocity_threshold (n : ℕ) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
      1 ≤ Real.log b ∧ 0 < spinNoise b ∧ spinNoise b ≤ 1 ∧
      spinNoise b * n * Real.log b ^ 55 ≤ 1 / 2 ∧
      (n : ℝ) * Real.log b ^ 55 ≤ Real.log b ^ 60 := by
  obtain ⟨b₀, hb₀, h⟩ := box_threshold (n ^ 2)
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  obtain ⟨hs, hgeom, hscale⟩ := h b hb
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at hgeom
  have hb' : 1 < b := (Real.one_lt_exp_iff.mpr zero_lt_one).trans
    (hb₀.trans_le hb)
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  have hg1 : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb'.le)
  have hm : (n : ℝ) * Real.log b ^ 55 ≤ n * Real.log b ^ 58 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) (Nat.cast_nonneg _)
  have hm' : (n : ℝ) * Real.log b ^ 55 ≤ Real.log b ^ 60 := by
    linarith [show 0 ≤ Real.log b ^ 60 by positivity]
  refine ⟨hs, hg, hg1, ?_, hm'⟩
  have hh := mul_le_mul_of_nonneg_left hm' hg.le
  linarith

end SigmaModel.LiftVelocity


