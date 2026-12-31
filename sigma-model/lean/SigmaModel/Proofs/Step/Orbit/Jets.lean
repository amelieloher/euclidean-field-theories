module

public import SigmaModel.Proofs.Step.Orbit.HighFixed
public import SigmaModel.Statements.Step.OrbitJetsAssembly
public import SigmaModel.Proofs.Obs.Valid.LargeScales
public import SigmaModel.Proofs.Step.Orbit.LowParts

/-! Assembly of the two high derivative orders and the low estimate (L1842–L1869). -/

public section

namespace SigmaModel

private theorem highOrbit (hFar : FarPrediction.Stmt) (hMargins : Margins.Stmt)
    (hLarge : LargeStep.Stmt) : MovedOrbitJets.At false := by
  intro n Cl hn hCl
  obtain ⟨C₇, hC₇, H₇⟩ := Orbit.high_fixed 7 (by decide) hFar hMargins hLarge n Cl hn hCl
  obtain ⟨C₈, hC₈, H₈⟩ := Orbit.high_fixed 8 (by decide) hFar hMargins hLarge n Cl hn hCl
  have H := Uniformly.and (by omega : 2 ≤ n) H₇ H₈
    (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine ⟨max C₇ C₈, lt_max_of_lt_left hC₇, Uniformly.mono (by omega) H ?_⟩
  intro _ _ X₀ _ _ h hu 𝕜 _ r hr x Q E f N hf hload htest
  dsimp only
  intro j hj hj₄ V hV A hA
  have hN : 0 ≤ N := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu (fun _ => V (X₀.g.index x))
      (by intro b _; simp [Periods.diff, hu]))
  rcases hr with rfl | rfl
  · exact (h.1 hu 𝕜 7 (Or.inl rfl) x Q E f N hf hload htest rfl j hj hj₄ V hV A hA).trans
      (by gcongr; exact le_max_left _ _)
  · exact (h.2 hu 𝕜 8 (Or.inr rfl) x Q E f N hf hload htest rfl j hj hj₄ V hV A hA).trans
      (by gcongr; exact le_max_right _ _)

theorem MovedOrbitJets.proof_of (hLow : MovedOrbitLowParts.Stmt) : MovedOrbitJets.Stmt := by
  have hScales := LargeScales.proof
  have hLarge := LargeStep.proof_of hScales
  have hFar := FarPrediction.proof_of Prediction.proof hLarge
  have hCentre := CentreChords.proof_of Prediction.proof hFar hLarge
  have hMargins := Margins.proof_of hScales hCentre
  intro low
  cases low
  · exact highOrbit hFar hMargins hLarge
  · exact movedOrbitLow hLow

theorem MovedOrbitJets.proof : MovedOrbitJets.Stmt :=
  MovedOrbitJets.proof_of MovedOrbitLowParts.proof

end SigmaModel


