module

public import SigmaModel.Statements.Cal.ScalarSteps

/-!
# CalEndBondBound, P2:L4998–5010

The trivial chord bound at the last level, in units of the spin noise.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

noncomputable section

theorem CalEndBondBound.proof : CalEndBondBound.Stmt := by
  intro r hr H hH
  have hCL : 0 < r.CL := by
    unfold Rules.Valid at hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hr
    exact h
  refine ⟨fun _ => 2*Real.sqrt (H+r.CL), fun p _ => by positivity, ?_⟩
  intro s hs D hsH E hE ν hν
  refine ⟨hν, fun p hp => ?_⟩
  have hc := hE.1.2.2.2.2.2.2.2.2.2.1
  have hb := hc.2.2.2.2.2
  have hb0 : 0 < D.b s.J := hc.1.2.2.1 s.J le_rfl
  have _i1 := hν.1
  have _i2 : IsMarkovKernel (E.givenV (Fin.last s.J)) := hE.2.2.2.1.2.2.2.2.2.2.1 _
  have : IsProbabilityMeasure (E.restart (Fin.last s.J) ν) := by
    unfold Reference.restart; infer_instance
  have h2 : bondLp true (Fin.last s.J) hs (E.restart (Fin.last s.J) ν) p ≤ 2 := by
    unfold bondLp
    refine Real.iSup_le (fun e => ?_) (by norm_num)
    unfold euclidLp
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    refine (eLpNorm_le_of_ae_bound (C := 2)
      (by unfold chord Run.v; fun_prop) (Filter.Eventually.of_forall fun z => ?_)).trans ?_
    · unfold chord
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ∀ x : Sph s.n, ‖(x : Amb s.n)‖ = 1 := fun x => by
        simp
      rw [h1, h1]; norm_num
    · simp
  refine h2.trans ?_
  change 2 ≤ 2*Real.sqrt (H+r.CL)*spinNoise (D.b s.J)
  unfold spinNoise
  have h3 : Real.sqrt (D.b s.J) ≤ Real.sqrt (H+r.CL) :=
    Real.sqrt_le_sqrt (by rw [← hsH]; exact hb)
  have h4 : 0 < Real.sqrt (D.b s.J) := Real.sqrt_pos.mpr hb0
  rw [← div_eq_mul_inv, le_div_iff₀ h4]
  linarith

end
end SigmaModel
