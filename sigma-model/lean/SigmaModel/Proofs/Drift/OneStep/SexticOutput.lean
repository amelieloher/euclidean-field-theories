module

public import SigmaModel.Proofs.Drift.OneStep.SexticFold
public import SigmaModel.Proofs.Drift.OneStep.PlaneLimit
import SigmaModel.Proofs.Drift.OneStep.JetInputs

/-!
# Leading sextic output on a square

L2392–L2396. The matched sextic at order zero is the entrywise plane limit
of the second Gaussian correction.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

/-- The second sextic correction on two compatible ordinary squares. -/
@[expose] noncomputable def squareSextic {d : ℕ} (φ : ℝ → ℝ) (L s : ℕ) [NeZero L]
    (κ : Lattice → ℝ) (F : DriftTensor d Lattice 4) (G : DriftTensor d Lattice 6) :
    DriftTensor d (Site (s + 3) (s + 3)) 6 :=
  let V := Periods.square (L * (s + 3)) (L * (s + 3))
  let U := Periods.square (s + 3) (s + 3)
  let Q := driftAverageMatrix (ordinaryGrid φ L) V U
  (driftFiniteCorrections Q ((sexticInput κ F G).fold V) 6).2

/-- The next sextic is the limit of the second correction at the leading input. -/
theorem leading_sextic_limit {d L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {κ : ℕ → Lattice → ℝ} {a : ℕ → PolyCoef} {T : ℕ → DriftSeries d Lattice}
    {M : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (hTraj : IsDriftMapTrajectory φ L κ a T M α ζ) (i : ℕ)
    (I : Fin 6 → Lattice) (w : Fin 6 → Amb d) :
    Tendsto (fun s : ℕ => squareSextic φ L s (κ i) ((T i).F 0) (T i).G
      (fun j => (squarePeriods s).proj (I j)) w) atTop (𝓝 ((T (i + 1)).G I w)) := by
  have hLim := leading_higher_correction_limit hTraj i 6 (.inr rfl) I w
  simp only [eval_zero_coefficients, DriftTensors.entry] at hLim
  apply hLim.congr'
  filter_upwards with s
  simp [(hTraj i).2.1, sexticInput, squareSextic, DriftTensors.fold, squarePeriods]

end SigmaModel.DriftMapOneStepBounds
