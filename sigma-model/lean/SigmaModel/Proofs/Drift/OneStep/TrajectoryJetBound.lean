module

public import SigmaModel.Proofs.Drift.OneStep.FirstHessianData

/-!
# Qualitative convergence of trajectory time coefficients

L2430–L2440. The localized time series has finite norm, so
the folding jet bound can be used at each input. Its constants
are used only to pass to the limit.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

theorem trajectory_jet_bound (hFold : DriftMapFoldingJets.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
        ∀ (κ : ℕ → Lattice → ℝ) (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
          (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
          (∀ i, IsForm F (κ i)) → IsDriftMapTrajectory φ L κ a T M α ζ →
          (∀ i, IsDriftJetLocal h (T i)) →
          ∀ i, ∃ E c : ℝ, 0 < E ∧ 0 < c ∧ DriftMapJetBound φ L (T i) (M i) E c := by
  obtain ⟨h₀,hh₀,_,fold⟩ := hFold d hd φ hφ F
  refine ⟨h₀,hh₀,fun h hh hr => ?_⟩
  obtain ⟨L₀,_,fold⟩ := fold h hh hr
  refine ⟨L₀,fun L _ hL hDy κ a T M α ζ hForm hTraj hLoc i => ?_⟩
  let N := driftSeriesNorm h (T i) ⟨0,0,0⟩
  let U := N.toReal+1
  have hU : 0 < U := by dsimp [U]; positivity
  have hN : N ≤ ENNReal.ofReal U := by
    exact (ENNReal.ofReal_toReal (seriesNorm_finite_of_local hh (hLoc i))).ge.trans
      (ENNReal.ofReal_le_ofReal (by dsimp [U,N]; linarith))
  obtain ⟨E,c,hE,hc,fold⟩ := fold L hL hDy U hU
  exact ⟨E,c,hE,hc,fold (κ i) (T i) (M i) (hForm i) (hTraj i).2.2.2.2.2.2.2.2
    (hTraj i).2.1 (hLoc i) hN (hTraj i).2.2.2.2.2.1⟩

end SigmaModel.DriftMapOneStepBounds
