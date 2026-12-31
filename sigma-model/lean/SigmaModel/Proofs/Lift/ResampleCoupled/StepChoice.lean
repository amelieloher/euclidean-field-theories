module

public import SigmaModel.Proofs.Lift.ResampleCoupled.MergeHistory
public import SigmaModel.Proofs.Lift.ResampleSteps.Rotation
public import SigmaModel.Proofs.Lift.ResampleSteps.Maximal

/-! Choices of the actual rotation and maximal block couplings, L3830–L3842. -/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.ResampleCoupled

/-- For sufficiently large sides, the rotation coupling contracts by one half. -/
theorem rotation_steps (n : ℕ) (hn : 3 ≤ n) (A : ℕ → ℝ) :
    ∃ L₀ : ℕ, ∀ G : StepGrid, L₀ ≤ G.side → G.IsRegular A →
      ∀ b : ℝ, 0 < b → Nonempty (RotateStep n G b) := by
  obtain ⟨C,hC,hrot⟩ := LiftResampleRotationStep.proof n hn A
  refine ⟨max 1 ⌈2*C⌉₊, fun G hL hG b hb => ?_⟩
  have hside : 1 ≤ G.side := (le_max_left _ _).trans hL
  have hC' : 2*C ≤ (G.side : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 1 ⌈2*C⌉₊).trans hL)
  have hp : 0 < (G.side : ℝ) := by exact_mod_cast (by omega : 0 < G.side)
  have hhalf : C / (G.side : ℝ)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    have hh : 1 ≤ (G.side : ℝ) := by exact_mod_cast hside
    nlinarith
  obtain ⟨κ,hκ,h⟩ := hrot G b hG hb
  let K : BlockCoupling n G b :=
    ⟨κ,hκ,fun q q' => (h q q').1,fun q q' => (h q q').2.1,fun q => (h q q).2.2.1 rfl⟩
  refine ⟨⟨K, ?_⟩⟩
  intro q q' d hd hch hc hq hq'
  filter_upwards [(h q q').2.2.2 d hd hch hc hq hq'] with z hz
  exact hz.trans (mul_le_mul_of_nonneg_right hhalf hd)

/-- The maximal step is available uniformly at its given side and stiffness. -/
theorem maximal_steps (n : ℕ) (hn : 3 ≤ n) (A : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ G : StepGrid, G.IsRegular A →
      ∀ b : ℝ, 1 ≤ b → Nonempty (MergeStep n G b (C * Real.sqrt b / G.side^2)) := by
  obtain ⟨C,hC,hmax⟩ := LiftResampleMaximalStep.proof n hn A
  refine ⟨C,hC,fun G hG b hb => ?_⟩
  obtain ⟨κ,hκ,h⟩ := hmax G b hG hb
  let K : BlockCoupling n G b :=
    ⟨κ,hκ,fun q q' => (h q q').1,fun q q' => (h q q').2.1,fun q => (h q q).2.2.1 rfl⟩
  exact ⟨⟨K,fun q q' => (h q q').2.2.2⟩⟩

end SigmaModel.ResampleCoupled
