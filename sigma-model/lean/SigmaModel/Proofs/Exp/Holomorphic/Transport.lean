module

public import SigmaModel.Proofs.Exp.Holomorphic.Output
public import SigmaModel.Proofs.Exp.Holomorphic.Integral

/-! Transport of fixed-geometry holomorphy to the literal output at L7030. -/

public section

namespace SigmaModel.HolomorphicOutputAux

open Bg.Polymer

private theorem lowOut_vary {n : ℕ} {G Λ : Type} [AddCommGroup G]
    (S : Selections ℂ n G Λ) (w : ℂ → Finset Λ → Config G n → ℂ)
    (z : ℂ) (T : Periods G) (u : ℝ) (o : G) (P : Finset G)
    (E : Finset (EdgeOf G)) (V : Config G n) :
    (vary S w z).lowOut T u o P E V =
      (vary S w z).smoothPart T u (fun c => S.tupleOrder c < 6) o P E V := by
  rfl

namespace InputDisk

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (D : InputDisk n G G')

private theorem log_vary
    (hlog : ∀ z ∈ D.U, LogDomain (D.step z).selections D.T' D.data.u') :
    ∀ z ∈ D.U, LogDomain
      (vary (D.step 0).selections (fun t => (D.step t).selections.weight) z)
      D.T' D.data.u' := by
  intro z hz
  rw [D.vary_eq z]
  exact hlog z hz

variable (hw : ∀ C V, DifferentiableOn ℂ (fun z => (D.step z).selections.weight C V) D.U)
variable (hU : IsOpen D.U)
variable (hlog : ∀ z ∈ D.U, LogDomain (D.step z).selections D.T' D.data.u')

include hw hU hlog in
private theorem smooth_holomorphic (o : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (D.step z).smoothOut o P E V) D.U := by
  let S := (D.step 0).selections
  let w := fun z => (D.step z).selections.weight
  have h := SelectionFamily.smoothPart_holomorphic S w D.T' D.data.u' D.U
    hw hU (D.log_vary hlog) (fun _ => True) o P E V
  apply h.congr
  intro z _
  exact (congrArg (fun R : Selections ℂ n G' (StepLabel G G') =>
    R.smoothOut D.T' D.data.u' o P E V) (D.vary_eq z)).symm

include hw hU hlog in
private theorem low_holomorphic (o : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (D.step z).lowOut o P E V) D.U := by
  let S := (D.step 0).selections
  let w := fun z => (D.step z).selections.weight
  have h := SelectionFamily.smoothPart_holomorphic S w D.T' D.data.u' D.U
    hw hU (D.log_vary hlog) (fun c => S.tupleOrder c < 6) o P E V
  apply h.congr
  intro z _
  calc
    (D.step z).lowOut o P E V = (vary S w z).lowOut D.T' D.data.u' o P E V :=
      (congrArg (fun R : Selections ℂ n G' (StepLabel G G') =>
        R.lowOut D.T' D.data.u' o P E V) (D.vary_eq z)).symm
    _ = _ := lowOut_vary S w z D.T' D.data.u' o P E V

include hw hU hlog in
private theorem cover_at_holomorphic (P : Finset G') (E : Finset (EdgeOf G'))
    (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (D.step z).coverOut P E V) D.U := by
  let S := (D.step 0).selections
  let w := fun z => (D.step z).selections.weight
  have h := SelectionFamily.cover_holomorphic S w D.T' D.data.u' D.U
    hw hU (D.log_vary hlog) P E V
  apply h.congr
  intro z _
  exact (congrArg (fun R : Selections ℂ n G' (StepLabel G G') =>
    R.coverOut D.T' D.data.u' P E V) (D.vary_eq z)).symm

/-- The three literal output families are holomorphic at a regular disk step. -/
theorem output_holomorphic (h : D.IsRegular)
    (hdom : ∀ z ∈ D.U, (0 < D.data.u ∧ FactorDomain (D.step z)) ∧
      LogDomain (D.step z).selections D.T' D.data.u')
    (o : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n) :
    DifferentiableOn ℂ (fun z => (D.step z).smoothOut o P E V) D.U ∧
    DifferentiableOn ℂ (fun z => (D.step z).lowOut o P E V) D.U ∧
    DifferentiableOn ℂ (fun z => (D.step z).coverOut P E V) D.U := by
  by_cases hne : D.U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hw := D.weight_holomorphic h (hdom z₀ hz₀).1.1 z₀ hz₀
      (fun z hz => (hdom z hz).1.2)
    have hl : ∀ z ∈ D.U, LogDomain (D.step z).selections D.T' D.data.u' :=
      fun z hz => (hdom z hz).2
    exact ⟨D.smooth_holomorphic hw h.openSet hl o P E V,
      D.low_holomorphic hw h.openSet hl o P E V,
      D.cover_at_holomorphic hw h.openSet hl P E V⟩
  · refine ⟨?_, ?_, ?_⟩ <;> intro z hz <;> exact (hne ⟨z, hz⟩).elim

end InputDisk
end SigmaModel.HolomorphicOutputAux
