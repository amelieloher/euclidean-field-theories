module

public import SigmaModel.Proofs.Step.WindowTail.PlaneJets

/-! Global polynomial jet envelopes for the Gaussian tail, LowWindowRetainedBound,
L2028–L2034. Adapted from this project's Step/WindowTail/PlaneJets.lean. -/

public section

namespace SigmaModel.WindowRetained

open Tools StepEvaluation Classical

/-- Noisy evaluation legs have a global polynomial jet bound in the strength and
in the supremum of the ambient noise field. -/
theorem noisy_leg_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData), 1 ≤ X.b → ∀ (Y : Lattice) (V : Config Lattice n)
      (Z : Lattice → Amb n) (R : ℝ), 0 ≤ R → (∀ x, ‖Z x‖ ≤ R) →
      ∀ a, JetAt 8 1 (fun v => X.legs Y v Z a) V (C * X.b * (1 + R)) := by
  obtain ⟨D, hD, hspin⟩ := spin_jet_bound n 8
  let U : ℝ := 2 ^ 8 * (((8 : ℝ) + 1) ^ 8) ^ 2
  let C := D + U ^ 2 * D ^ 3
  have hU : 1 ≤ U := by dsimp [U]; norm_num
  have hC : 1 ≤ C := hD.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, ?_⟩
  intro X hb Y V Z R hR hZ a
  have hy := hspin Lattice V Y 1 zero_le_one le_rfl
  have hCD : D ≤ C * X.b :=
    (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) hb)
  have hscale : C * X.b ≤ C * X.b * (1 + R) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  cases a with
  | pole => exact jetAt_mono hy (hCD.trans hscale)
  | noise x =>
    apply jetAt_mono (jetAt_const (G := Lattice) (r := 8) (u := 1) (V := V) (Z x))
    exact (hZ x).trans (by
      calc
        R ≤ 1 + R := by linarith
        _ ≤ C * X.b * (1 + R) :=
          le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC hb))
  | out z =>
    by_cases hz : z ∈ Periods.plane.ball X.M' Y
    · have hz' := hspin Lattice V z 1 zero_le_one le_rfl
      have hi := jetAt_inner hy hz'
      have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Amb n →L[ℝ] Amb n)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_lsmul_le
      have ht := jetAt_sub hz' (jetAt_bilinear _ hL hi hy)
      have hj := jetAt_smul ht X.eps⁻¹
      simp only [StepData.legs, legValue, hz, ite_true, tang]
      apply jetAt_mono hj
      rw [show X.eps⁻¹ = √X.b by simp [StepData.eps], abs_of_nonneg (Real.sqrt_nonneg _)]
      change √X.b * (D + U * (U * D * D) * D) ≤ C * X.b * (1 + R)
      calc
        _ ≤ X.b * (D + U * (U * D * D) * D) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hb)) (by positivity)
        _ = C * X.b := by dsimp [C]; ring
        _ ≤ _ := hscale
    · simp only [StepData.legs, legValue, hz, ite_false]
      exact jetAt_mono (jetAt_const (r := 8) (u := 1) (V := V) (0 : Amb n))
        (by simp; positivity)

end SigmaModel.WindowRetained
