module

public import SigmaModel.Proofs.Spin.Contraction.Potential
public import SigmaModel.Proofs.Spin.Contraction.FixedPolePrediction
public import SigmaModel.Proofs.Spin.Auxiliary.Potential
public import SigmaModel.Proofs.Spin.Contraction.ScoreDifferential

/-!
# Score bounds in the realized prediction

L3456. The reduced potential is of squared-noise order, and so is
its derivative along the translated chart coordinates, up to the
polynomial row weights.
-/

public section

namespace SigmaModel.SpinContraction

/-- The uniform potential bound gives exactly the two ingredients required in
the translated derivative formula. -/
theorem realized_score_jet (hIso : Isometry.Stmt)
    {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (A : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ K₁ : ℝ) (d : ℕ),
        0 < C_L → 0 < A₀ → 0 < K₁ →
        ∃ (B b₀ : ℝ) (h : ℕ), 0 < B ∧ 1 < b₀ ∧
        ∀ (b : ℝ), b₀ ≤ b →
        ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
          SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
          ∀ (e : Sph n) (w : FixedPoleOut L (spinRadius 1 b) n), ‖w‖ ≤ K₁ * D.σ ^ 12 →
          let W := D.reducedPotential (ordinaryGrid φ L) e
          ∀ z : Src L (spinRadius 1 b) n,
            |W (z, w)| + ‖fderiv ℝ W (z, w)‖ ≤ B * spinNoise b ^ 2 * D.σ ^ h := by
  obtain ⟨L₀, hL₀, H⟩ := realized_potential_bound hIso SpinAuxPotentialBound.proof hn hφ A F c C hc
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL σpoly C_L A₀ K₁ d hCL hA hK
  obtain ⟨B, b₀, h, hB, hb₀, hBound⟩ := H L hL σpoly C_L A₀ K₁ d hCL hA hK
  refine ⟨2 * B, b₀, h, by positivity, hb₀, ?_⟩
  intro b hb D O hD e w hw W z
  have h₀ := hBound b hb D O hD e w hw z 0 (by decide)
  have h₁ := hBound b hb D O hD e w hw z 1 (by decide)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  change |W (z, w)| + ‖fderiv ℝ W (z, w)‖ ≤ _
  exact (add_le_add h₀ h₁).trans_eq (by ring)

end SigmaModel.SpinContraction
