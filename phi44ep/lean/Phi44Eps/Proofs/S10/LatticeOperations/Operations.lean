module

public import Phi44Eps.Statements.S10.LatticeOperations
import Phi44Eps.Proofs.S10.LatticeOperations.Contact
import Phi44Eps.Proofs.S10.LatticeOperations.Join
import Phi44Eps.Proofs.S10.LatticeOperations.Jump
import Phi44Eps.Proofs.S10.LatticeOperations.Trees

/-!
# The operations of the flow as operations on measures

Paper `paper/phi44eps.tex`, lines 1801–1815 and 1856–1872: the statement `LatticeOperations.Stmt`, from the five operations in the other files of this folder.
-/

namespace Phi44Eps.Proofs

open LatticeOps

/-- **The operations of the flow as operations on measures** (lines 1801–1815 and 1856–1872). -/
public theorem latticeOperations : Phi44Eps.LatticeOperations.Stmt := fun R hR =>
  ⟨fun _ w q i hw hq => jump_operation R w q i hw hq, fun _ w hw => contact_operation hR w hw,
    fun _ _ _ B h h' w w' _ _ hw hw' => join_operation R B h h' w w' hw hw', fun _ q hq => star_operation R q hq, fun _ B q₀ q hq₀ hq => pair_operation R B q₀ q hq₀ hq⟩

end Phi44Eps.Proofs
