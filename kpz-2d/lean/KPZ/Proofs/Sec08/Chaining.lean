module

public import KPZ.Statements.Sec09b.Resampling
public import KPZ.Proofs.Sec08.Resampling
import KPZ.Proofs.Sec08.Chaining.Main

/-!
# Lemma 8.8 (and, through the import, Lemma 8.9)

The proof is in `KPZ.Proofs.Sec08.Chaining.Main`
(a level bound from `max_k X^{p'} ≤ ∑_k X^{p'}`, then Minkowski's inequality for the geometric
series); `KPZ.resampling` is proved in `KPZ.Proofs.Sec08.Resampling` and imported here, so both
are reachable from this file.
-/

/-- **Lemma 8.8** (Chaining). -/
public theorem KPZ.chaining : KPZ.Chaining.Stmt := KPZ.Chaining.chaining_main
