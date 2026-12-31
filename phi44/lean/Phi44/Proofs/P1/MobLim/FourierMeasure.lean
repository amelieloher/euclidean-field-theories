module

public import Phi44.Proofs.P1.MobLim.Fourier
import all Phi44.Proofs.P1.MobLim.Fourier

/-!
# Haar normalization of the lattice Fourier transform
-/

open MeasureTheory UnitAddTorus

namespace Phi44.Proofs.MobLim

/-- In Fourier coordinates the Haar measure is the probability volume on
the unit-period torus. -/
public theorem fourierHaar_eq_volume {d : Type*} [Fintype d] :
    fourierHaar d = (volume : Measure (UnitAddTorus d)) := by
  unfold fourierHaar lpMeasure
  change Measure.pi (fun _ : d => AddCircle.haarAddCircle (T := 1)) =
    Measure.pi (fun _ : d => (volume : Measure (AddCircle (1 : ℝ))))
  congr 1
  funext i
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

end Phi44.Proofs.MobLim
