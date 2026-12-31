module

public import SigmaModel.Proofs.Exp.Holomorphic.Factors

/-! Fixed selection geometry in the input parameter (L6974–L6977, L7030). -/

public section

namespace SigmaModel.HolomorphicOutputAux

variable {n : ℕ} {G G' Λ : Type} [AddCommGroup G] [AddCommGroup G']

/-- Vary just the selection weights while retaining the geometry. -/
@[expose] def vary (S : Selections ℂ n G' Λ) (w : ℂ → Finset Λ → Config G' n → ℂ)
    (z : ℂ) : Selections ℂ n G' Λ := { S with weight := w z }

namespace InputDisk

variable (D : InputDisk n G G')

/-- The validity test is unchanged at a different input. -/
theorem valid_iff (z : ℂ) (C : Finset (StepLabel G G')) :
    (D.step z).ValidSel C ↔ (D.step 0).ValidSel C := by
  constructor <;> intro h <;>
    exact ⟨h.declared, h.old, h.disjoint, h.assigned, h.power⟩

/-- At each parameter only the weight function of the selection list changes. -/
theorem vary_eq (z : ℂ) :
    vary (D.step 0).selections (fun t => (D.step t).selections.weight) z =
      (D.step z).selections := by
  unfold vary StepOn.selections
  congr 1
  funext C
  exact propext (D.valid_iff z C).symm

end InputDisk
end SigmaModel.HolomorphicOutputAux
