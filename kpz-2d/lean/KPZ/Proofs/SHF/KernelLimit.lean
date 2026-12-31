module

public import KPZ.Statements.SHF.KernelLimit
import KPZ.Proofs.SHF.KernelLimit.Bounds
import KPZ.Proofs.SHF.Units

/-!
# Lemma 2.3 of the SHF paper: assembly

Lemma 2.3(a) (`KernelLimit.partBounds.Stmt`), from its proof given the change of unit
(`kernelLimit_partBounds_of`) and Lemma 2.1 (`units_partMass`).
-/

namespace KPZ.SHF

/-- **Lemma 2.3(a)** (`l.limit`, `paper-shf/sections/02-setting.tex:147–151`). -/
public theorem kernelLimit_partBounds : KernelLimit.partBounds.Stmt :=
  kernelLimit_partBounds_of units_partMass

end KPZ.SHF
