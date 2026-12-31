module

public import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
public import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
public import Mathlib.Tactic.FieldSimp

/-!
# Two-radius comparison for the trace, L5119–L5122

The residual at the smaller radius supplies a trial at the larger radius
using the constant-speed adjoint. The comparison is valid for arbitrary
square-integrable forms.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.CostTraceLow

open FormCalc Bg

/-- The graph minimum at a larger speed is bounded by the retained norm at
the smaller speed and the rescaled smaller-speed cost. -/
theorem radius_comparison {ι : Type} [Fintype ι] {n p : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (U : FormSp ℝ ν p) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    let P := minPair (extGraph ℝ ν (fun _ => r) p) U
    let Q := minPair (extGraph ℝ ν (fun _ => h) p) U
    ‖Q‖ ^ 2 ≤ ‖P.fst‖ ^ 2 + (r / h) ^ 2 * ‖P‖ ^ 2 := by
  dsimp only
  let G := extGraph ℝ ν (fun _ => r) p
  let G' := extGraph ℝ ν (fun _ => h) p
  let P := minPair G U
  let Q := minPair G' U
  have hP := (MinPairResidual.proof ℝ _ _ G U).1
  have hQ := (MinPairResidual.proof ℝ _ _ G' U)
  have hadj : GraphAdjoint G' ((r / h) • P.snd) (U - P.fst) := by
    have hbase := (Penalty.constSpeed_adjoint_iff r hr.ne' P.snd (U - P.fst)).1 hP.adj
    apply (Penalty.constSpeed_adjoint_iff h hh.ne' _ _).2
    rw [smul_smul]
    have he : h * (r / h) = r := by field_simp
    change GraphAdjoint (extGraph ℝ ν (fun _ => 1) p) ((h * (r / h)) • P.snd)
      (U - P.fst)
    rwa [he]
  have htrial : HilbertResidual.cost G' 1 U ≤
      ‖P.fst‖ ^ 2 + ‖(r / h) • P.snd‖ ^ 2 := by
    unfold HilbertResidual.cost
    refine csInf_le ⟨0, ?_⟩ ⟨_, _, hadj, ?_⟩
    · rintro _ ⟨T, Z, _, rfl⟩
      positivity
    · simp [sub_sub_cancel]
  change ‖Q‖ ^ 2 ≤ _
  rw [hQ.2.2.1] 
  refine htrial.trans ?_
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hh.le), mul_pow]
  gcongr
  exact WithLp.norm_snd_le _ P

end SigmaModel.CostTraceLow
