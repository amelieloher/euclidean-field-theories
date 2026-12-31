module

public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Proofs.TreeGauge.StageL

/-!
# Statement 5.13 (TreeGauge): covariance of the tree gauge, (e.treegauge), and the loops of the links

The proof is in the helper modules `YMFlow.M1.Proofs.TreeGauge.*`: `Cov` (gauge covariance of path products),
`Lists` (the loop of a link as a list of signed links), `Move` and `Bound` (a link is moved towards the tree by one
plaquette: (e.treegauge)), `Su` (the facts of Statement 2.8 used, for every `N`), `Torus` (links of a cube of a torus),
`StageZT`, `StageL` (the five parts of the statement).
-/

public section

namespace YMFlow.M1.TreeGauge

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.TreeGauge.Stmt N :=
  fun _ hSU => ⟨zStmt hSU, tStmt hSU, transferStmt, loopStmt, loopTStmt⟩

end YMFlow.M1.TreeGauge
