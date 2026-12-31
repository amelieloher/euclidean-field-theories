module

public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Statements.Exp.Bulk

/-! Raw tuple and cover transport (l.step.restore/periods, L1752, L2097–L2114, V3). -/

@[expose] public section


namespace SigmaModel


/-- Step's bulk-pair domain supplies the folded-input hypotheses of OutputAgrees.
TorusSelectionGeometry and TorusSelectionIntegral handle the primitive transport.
OutputAgrees handles both the tuple and the signed-cover sums. -/
theorem rawAgreement (h : OutputAgrees.Stmt) (cover : Bool) : RawAgreement.At cover := by
  intro n Cl hn hCl
  have hn2 : 2 ≤ n := by omega
  refine Uniformly.mono hn2 (ForDiskSteps.forBulk hn2 (h n Cl hn hCl)) ?_
  intro _ K X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
  have hp := StepData.isOver_plane hO.admits hO.scale
  have hf : X.IsFolded (X₀.onPlane D) w := by
    refine ⟨hO.data.symm, ⟨rfl, rfl⟩, hO.long, ?_⟩
    rw [show X.g = X₀.g from congrArg StepData.g hO.data]
    exact hO.agrees
  have ha := (H 𝕜 G G' D X r δ κ w hO _ w hp.regular hf).1
  cases cover
  · exact fun P E hs he q => ⟨(ha P E hs he q).1, rfl⟩
  · exact fun P E hs he q => ⟨fun _ _ => rfl, (ha P E hs he q).2⟩

/-- Exp's disk covariance takes the symmetries of the bulk input directly. -/
theorem rawCovariance (h : OutputSymmetry.Stmt) : RawCovariance.Stmt := by
  intro n Cl hn hCl
  refine Uniformly.mono (by omega) (h n Cl hn hCl) ?_
  intro _ _ X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
  have hp := StepData.isOver_plane hO.admits hO.scale
  have hb := hO.admits.regular
  have hf := (H 𝕜 (X₀.onPlane D) r δ κ rfl hp.regular rfl rfl
    ⟨hb.translate, hb.square⟩).1
  exact ⟨hf.translate, hf.square⟩

end SigmaModel
