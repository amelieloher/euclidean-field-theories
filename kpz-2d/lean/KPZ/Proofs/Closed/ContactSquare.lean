module

public import KPZ.Statements.Sec05.Comparison
import KPZ.Proofs.Closed.KernelCloseFactors
import KPZ.Proofs.Foundations.FeynmanKacRegularity
import KPZ.Proofs.Sec05.ContactSquare
import KPZ.Proofs.Sec05.Contacts

/-!
# `KPZ.contactSquare`

The conditional proof `KPZ.contactSquare_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.ContactSquare.Stmt`, without hypotheses. -/
theorem KPZ.contactSquare : KPZ.ContactSquare.Stmt :=
  KPZ.contactSquare_of
    KPZ.kernelCloseFactors
    KPZ.twoContacts
    KPZ.Foundations.feynmanKacRegularity

end
