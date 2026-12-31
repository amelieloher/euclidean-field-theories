module

public import KPZ.Statements.SHF.Transfer
import KPZ.Proofs.SHF.Transfer
import KPZ.Proofs.SHF.KernelLimit.Moments
import KPZ.Proofs.SHF.KernelLimit.Functions
import KPZ.Proofs.SHF.LimitProps.Mean

/-!
# Proposition 2.4 of the SHF paper, unconditionally

Source: `paper-shf/sections/02-setting.tex:176-213` (Proposition 2.4 `p.transfer`).

`KPZ.SHF.transfer_partSequence_of` and `KPZ.SHF.transfer_partBounds_of` take Lemma 2.3(c), (d)
(`KernelLimit.partFunctions.Stmt`, `KernelLimit.partMoments.Stmt`), which are
`KPZ.SHF.kernelLimit_partFunctions_of` and `KPZ.SHF.kernelLimit_partMoments_of` given the mean of
the limit points (T4) (`KPZ.SHF.limitMean : LimitMean.Stmt`).
-/

namespace KPZ.SHF

/-- **Proposition 2.4(i)** (`p.transfer`, `paper-shf/sections/02-setting.tex:183-189`). -/
public theorem transfer_partSequence : Transfer.partSequence.Stmt :=
  transfer_partSequence_of (kernelLimit_partMoments_of limitMean)

/-- **Proposition 2.4(ii)-(vi)** (`p.transfer`, `paper-shf/sections/02-setting.tex:185-197`). -/
public theorem transfer_partBounds : Transfer.partBounds.Stmt :=
  transfer_partBounds_of (kernelLimit_partFunctions_of limitMean)
    (kernelLimit_partMoments_of limitMean)

end KPZ.SHF
