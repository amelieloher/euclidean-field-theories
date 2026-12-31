module

public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Exp.HolomorphicJets.DiskSeries
public import SigmaModel.Proofs.Exp.HolomorphicJets.ValueIntegral

/-!
# HolomorphicJetOutput (L6982, L7030–L7037)

At fixed geometry the selection integrals are holomorphic in the complex input
families. The absolute rotation jet bounds are uniform on the disk and allow
termwise differentiation and locally uniform convergence for every fixed selector.
-/

public section

namespace SigmaModel

open HolomorphicJets

theorem HolomorphicJetOutput.proof_of (hLarge : LargeStep.Stmt)
    (hMatrix : MatrixWalkConvergence.Stmt) (hLocal : SelectionsLocal.Stmt)
    (hSelection : SelectionBound.Stmt) : HolomorphicJetOutput.Stmt := by
  intro n Cl hn hCl
  have hSample := sampleDomain_uniform hMatrix hLarge n Cl hn hCl
  have hTuple := tupleDomain_uniform hLocal hSelection hLarge n Cl hn hCl
  have h := ForDiskSteps.and (by omega : 2 ≤ n) hSample hTuple
    (by intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h; exact h)
    (by intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h; exact h)
  refine Uniformly.mono (by omega : 2 ≤ n) h ?_
  intro m K X₀ _ _ h G G' _ _ T T' F k U r δ κ X hu hreg hf hk
  let D : DiskParams n G G' := ⟨X₀,T,T',F,k⟩
  let hD : D.Admitted U r K δ κ := ⟨hu,hreg,hf,hk⟩
  have hdom (z : ℂ) (hz : z ∈ U) := h ℂ G G' (X z) r δ κ rfl (hreg z hz)
  have hw (C : Finset (StepLabel G G')) (V : Config G' n) :
      DifferentiableOn ℂ (fun z => (X z).selections.weight C V) U := by
    by_cases hne : U.Nonempty
    · obtain ⟨z₀,hz₀⟩ := hne
      exact D.weight_holo hD (fun z hz => (hdom z hz).1) (by omega) hz₀ C V
    · intro z hz
      exact (hne ⟨z,hz⟩).elim
  exact disk_series X₀ T T' F k U r hu (fun z hz => (hdom z hz).2) hw

end SigmaModel
