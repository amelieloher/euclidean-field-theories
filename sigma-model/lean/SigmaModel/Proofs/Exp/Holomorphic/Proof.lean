module

public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Exp.Holomorphic.Domain
public import SigmaModel.Proofs.Exp.Holomorphic.LogUniform
public import SigmaModel.Proofs.Exp.Holomorphic.Transport

/-! HolomorphicOutput (L6974–L6982, L7030–L7037).
The independent Gaussian and fixed-spin laws stay fixed on the disk; the absolute
tuple and cover estimates then give holomorphic limits at every output key. -/

public section

namespace SigmaModel

open HolomorphicOutputAux Bg.Polymer

theorem HolomorphicOutput.proof_of (hLarge : LargeStep.Stmt)
    (hMatrix : MatrixWalkConvergence.Stmt) (hLocal : SelectionsLocal.Stmt)
    (hSelection : SelectionBound.Stmt) : HolomorphicOutput.Stmt := by
  intro n Cl hn hCl
  have hD := factorDomain_uniform hMatrix hLarge n Cl hn hCl
  have hL := logDomain_uniform hLarge hLocal hSelection n Cl hn hCl
  have h := hD.and (by omega : 2 ≤ n) hL
    (by intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h; exact h)
    (by intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h; exact h)
  refine h.mono (by omega : 2 ≤ n) ?_
  intro m K X₀ _ _ h G G' _ _ T T' F k U r δ κ X hu hreg hf hk o P E V
  let D : InputDisk n G G' := ⟨X₀, T, T', F, k, U, r, K, δ, κ⟩
  let hD : D.IsRegular := ⟨hu, hreg, hf, hk⟩
  exact D.output_holomorphic hD (fun z hz => h ℂ G G' (X z) r δ κ rfl (hreg z hz))
    o P E V

end SigmaModel
