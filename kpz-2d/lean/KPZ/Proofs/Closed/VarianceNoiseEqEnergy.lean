module

public import KPZ.Statements.Sec06.MeasurementEnergies
import KPZ.Proofs.Closed.PartEnergy
import KPZ.Proofs.Sec06.VarianceEnergy

/-!
# The energy formulas for variance and noise

The variance and noise measurements (2.8) and (2.9) are averages of the energies from (2.5).
-/

public section

/-- The energy formulas for variance and noise. -/
theorem KPZ.varianceNoiseEqEnergy : KPZ.VarianceNoiseEqEnergy.Stmt :=
  KPZ.varianceNoiseEqEnergy_of KPZ.partEnergy

end
