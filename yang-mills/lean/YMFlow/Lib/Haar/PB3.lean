module

public import YMFlow.Paper.Defs.HS

/-!
# YMFlow.Lib.Haar.PB3

Library subject `Haar`: shared declarations,
copied here unchanged except for their names. Sources:

- `YMFlow/Paper/Tests/ProbePDEFR3.lean` (`PDEFR3Probe.isSmooth_iff_isSmoothT`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open MeasureTheory YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The smooth functions of `HS` are the Core's `IsCk ⊤ F univ` (`IsSmoothT`) on a torus. -/
theorem isSmooth_iff_isSmoothT (F : Field (Torus L) (SU N) → ℝ) : HS.IsSmooth F ↔ IsSmoothT F := by
  classical
  let E₀ : (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) ≃ₗ[ℝ] (Link (Torus L) → Lie N) :=
    { toFun := fun a e => a ⟨e, Finset.mem_univ e⟩
      invFun := fun A a => A a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := E₀.toContinuousLinearEquiv
  unfold HS.IsSmooth IsSmoothT IsCk
  refine forall_congr' fun U => ?_
  have hchart : chart F Finset.univ U = (fun a => F (HS.expMul a U)) ∘ E := by
    funext a
    show F (expMul (extendZero Finset.univ a) U) = F (HS.expMul (fun e => a ⟨e, Finset.mem_univ e⟩) U)
    congr 1
    funext e
    simp [expMul, HS.expMul, extendZero]
  have h := E.contDiffAt_comp_iff (f := fun a => F (HS.expMul a U)) (x := 0)
    (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  rw [map_zero] at h
  rw [hchart]
  exact h.symm

end YMFlow.Lib.Haar
