module

public import SigmaModel.Statements.Cal.Support
public import SigmaModel.Statements.Cal.Sampling

/-!
# CalOutputSupport from CalSamplingLaw, P2:L4567, L5310–5312
The all-seed clause of the sampling law passes every terminal test strictly; its spin energy
plays no part, so it is taken zero.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

theorem CalOutputSupport.proof_of (law : CalSamplingLaw.Stmt) : CalOutputSupport.Stmt := by
  intro r hr s hs D E hE i ω
  have hC := hE.1
  have hn : 3 ≤ s.n := by rw [hC.1]; exact hr.1
  unfold Rules.Valid at hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, hmesh, _⟩ := hr
  have hK : 2 ≤ s.mesh := by rw [hC.2.2.1]; exact hmesh
  have hleg : 3 ≤ s.sideAt true i.val / s.mesh := by
    rw [hC.2.2.1]; exact hC.2.2.2.2.2.1 true i.val (by omega)
  have : NeZero (s.sideAt true i.val) := s.levelNeZero hs true i
  have : NeZero (s.sideAt true i.val / s.mesh) := ⟨by omega⟩
  obtain ⟨cK, hcK, hS⟩ := hE.2.2.1
  have h := law s.n hn s.mesh (s.sideAt true i.val) hK hleg r.a₂ r.cut ha.le cK hcK
    E.samplers hS (fun _ => 0) measurable_const ⟨0, by simp⟩
  exact subset_closure (h.2.2.2.2.1 ω).2.1

end SigmaModel
