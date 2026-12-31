module

public import KPZ.Proofs.SHF.PolymerExists
public import KPZ.Proofs.SHF.Polymer.MassPos.Limit

/-!
# The polymer of a limit point exists given an approximating sequence

Source: `paper-shf/sections/07-polymer.tex:5-17`, `07-polymer.tex:47-64` (Theorem E(a): existence
and uniqueness of the continuum polymer).

* `KPZ.SHF.limitMassPos : PolymerConstruct.LimitMassPos` (`MassPos/Limit.lean`): at reference
  limit points every limit in probability of `N^{*,ς}(1)` as `ς → 0⁺` is almost surely positive
  (`07-polymer.tex:17`);
* `KPZ.SHF.polymerExists_of_approx'`: `PolymerExists.Stmt` from `RefApprox` alone (the existence
  of approximating sequences at reference limit points, Steps 1-3 of the proof of Theorem E(a)).
  `RefApprox` is a hypothesis defined in `PolymerExists.lean`, not a statement of the paper; it
  follows from `PolymerExists.Stmt` (constant sequence), so this is a faithful reduction.
-/

public section

namespace KPZ.SHF

open PolymerConstruct

/-- **The polymer of a limit point exists and is unique** (`PolymerExists.Stmt`), given
approximating sequences at reference limit points (`RefApprox`). -/
theorem polymerExists_of_approx' (hAP : RefApprox) : PolymerExists.Stmt :=
  polymerExists_of_pos_approx limitMassPos hAP

end KPZ.SHF
