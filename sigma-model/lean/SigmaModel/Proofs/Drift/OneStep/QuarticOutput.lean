module

public import SigmaModel.Proofs.Drift.OneStep.QuarticFold
public import SigmaModel.Proofs.Drift.OneStep.PlaneLimit
import SigmaModel.Proofs.Drift.OneStep.JetInputs

/-!
# Leading quartic output on a square

L2381–L2385. The order-zero matching identifies the leading quartic
with the plane limit of the first correction on squares.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

/-- The first quartic correction on two compatible ordinary squares. -/
@[expose] noncomputable def squareQuartic {d : ℕ} (φ : ℝ → ℝ) (L s : ℕ) [NeZero L]
    (κ : Lattice → ℝ) (F : DriftTensor d Lattice 4) : DriftTensor d (Site (s + 3) (s + 3)) 4 :=
  let V := Periods.square (L * (s + 3)) (L * (s + 3))
  let U := Periods.square (s + 3) (s + 3)
  let Q := driftAverageMatrix (ordinaryGrid φ L) V U
  (driftFiniteCorrections Q ((quarticInput κ F).fold V) 4).1

/-- The next leading quartic is the entrywise limit of the first correction
computed with the current leading Hessian and quartic. -/
theorem leading_quartic_limit {d L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {κ : ℕ → Lattice → ℝ} {a : ℕ → PolyCoef} {T : ℕ → DriftSeries d Lattice}
    {M : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (hTraj : IsDriftMapTrajectory φ L κ a T M α ζ) (i : ℕ)
    (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) :
    Tendsto (fun s : ℕ => squareQuartic φ L s (κ i) ((T i).F 0)
      (fun j => (squarePeriods s).proj (I j)) w) atTop (𝓝 ((T (i + 1)).F 0 I w)) := by
  have hLim := leading_higher_correction_limit hTraj i 4 (.inl rfl) I w
  simp only [eval_zero_coefficients, DriftTensors.entry] at hLim
  apply hLim.congr'
  filter_upwards with s
  simp only [ite_true, squareQuartic, (hTraj i).2.1, quarticInput, DriftTensors.fold, squarePeriods]
  rw [firstCorrection_forget_sextic, firstCorrection_forget_sextic _
    { K := _, F := _, G := driftFoldTensor _ 0 }]

end SigmaModel.DriftMapOneStepBounds
