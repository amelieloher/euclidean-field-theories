module

public import SigmaModel.Proofs.Step.LowKernels.JetComparison
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! LowKernelConnected: replace all kernels inside the connected coefficient sums
before reducing to the exact orders (paper L2050–L2066). -/

public section

namespace SigmaModel.LowKernelEstimates

private theorem evaluation_uniform (hE : StepEvaluation.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X => ∀ Y : Lattice, ∀ V : Config Lattice n,
      (∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X.M' Y),
        ‖Periods.plane.diff V e‖ < 4 * X.u') →
      (∀ j < 6, ((X.shortIn n).lowCoef j Y).HasEvalJets (fun V' => X.legs Y V' 0) 8 V) ∧
      ((X.formalIn n).second Y).HasEvalJets (fun V' => X.legs Y V' 0) 8 V ∧
      ((X.formalIn n).fourth Y).HasEvalJets (fun V' => X.legs Y V' 0) 8 V := by
  exact Uniformly.mono (by omega) (hE n Cl hn hCl)
    (fun _ _ _ _ _ h Y V hV => (h Y V hV).2)

end SigmaModel.LowKernelEstimates

namespace SigmaModel

open LowKernelEstimates Tools in
theorem LowKernelConnected.proof_of (hLarge : LargeStep.Stmt)
    (hBounds : FormalBounds.Stmt) : LowKernelConnected.Stmt := by
  intro hR hO hE n Cl hn hCl
  have hC := uniform_coefficients Prediction.proof hR hO hBounds n Cl hn hCl
  have hEval := evaluation_uniform hE n Cl hn hCl
  have h := Uniformly.and (by omega : 2 ≤ n) hC hEval
    (fun _ _ _ _ _ _ _ hK hk h => h.mono hK hk) (fun _ _ _ _ _ _ _ _ _ h => h)
  obtain ⟨C, hC, hJet⟩ := jet_comparison n
  apply Uniformly.step hLarge hn h (fun _ => 48003) (fun _ => 0)
    (fun _ K => max 1024 K) (fun _ _ => C) (fun _ _ _ => hC)
  intro m K X hK hLarge h Y
  refine ⟨h.1.orders Y, h.2 Y, ?_⟩
  simpa only [pow_zero, mul_one] using hJet X K (max 1 (max 1024 K)) hK
    ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) hLarge h.1 Y

end SigmaModel

