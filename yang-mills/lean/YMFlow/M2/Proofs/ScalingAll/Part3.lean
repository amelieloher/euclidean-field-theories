module

public import YMFlow.M2.Proofs.ScalingAll.Core3
public import YMFlow.M2.Proofs.ScalingAll.JFam

/-!
# l.scaling (iii) for `m ≤ ∞`

`core3` for the families `jm` of `JFam`, with the uniform decay of the single steps and LiftAll.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

theorem part3 {N : ℕ} {ε : ℝ} {K : Construction N ε} (hL : YMFlow.M2.LiftAll.Stmt N ε K)
    (hKm : YMFlow.M2.KmAll.Stmt N ε K) (hFl : YMFlow.Fluctuation.Stmt N ε K) :
    YMFlow.M2.ScalingAll.PartIII N K.params := by
  intro l hl ν hν
  obtain ⟨cL, CL, hcL, hCL, hB⟩ := lift_body hL
  obtain ⟨c0, C0, hc0, hC0, hJU⟩ := single_decay hKm hFl
  obtain ⟨c, ν', C, hc, hν', hC, h⟩ := core3 (N := N) K.params K.three_le_b (Js K.params)
    (jm K.params) (jm_zero K.params) (jm_succ K.params) hc0 hC0 hcL hCL hJU
    (fun i j => ⟨_, _, hB i j⟩) l hl ν hν
  refine ⟨c, ν', C, hc, hν', hC, fun j J hJ F => ?_⟩
  obtain ⟨i, rfl⟩ := mem_JFam_iff.1 hJ
  exact ⟨fun hF => (h i j F).1 hF, (h i j F).2⟩

end YMFlow.M2.Proofs.ScalingAll
