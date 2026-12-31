module

public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import SigmaModel.Statements.Bg.Gauss.JetNorm

/-! # Continuity of parameterwise jets on their common smooth domain (L7085–L7092).
Adapted from `SigmaModel/Proofs/Step/OrbitDomination/AffineDomination.lean`
in the same repository. -/

public section

namespace SigmaModel.WeightLaw

open Bg

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Joint smoothness at every parameter point gives continuity of the partial derivative
at a fixed point of the differentiated coordinate. -/
theorem continuousOn_partial_derivative (r j : ℕ) (hj : j ≤ r)
    (F : E × V → W) (x : E) (S : Set V)
    (hF : ∀ v ∈ S, ContDiffAt ℝ r F (x,v)) :
    ContinuousOn (fun v => iteratedFDeriv ℝ j (fun z => F (z,v)) x) S := by
  let L := ContinuousLinearMap.inl ℝ E V
  let B := ContinuousMultilinearMap.compContinuousLinearMapL (F := W) (fun _ : Fin j => L)
  have hEq (v : V) (hv : v ∈ S) :
      iteratedFDeriv ℝ j (fun z => F (z,v)) x = B (iteratedFDeriv ℝ j F (x,v)) := by
    let g := fun p : E × V => F ((0,v)+p)
    have hg : ContDiffAt ℝ j g (L x) :=
      (show ContDiffAt ℝ j F ((0,v)+L x) from by
        simpa [L] using (hF v hv).of_le (by exact_mod_cast hj)).comp
          _ (contDiffAt_const.add contDiffAt_id)
    have hh := ObsJets.iterated_linear_precomp L (x := x) (j := j) (f := g) hg
    simpa [B,L,g,Function.comp_def,iteratedFDeriv_comp_add_left] using hh
  have hc (v : V) (hv : v ∈ S) :
      ContinuousAt (fun v => B (iteratedFDeriv ℝ j F (x,v))) v :=
    B.continuous.continuousAt.comp
      (((hF v hv).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).comp
        (continuous_const.prodMk continuous_id).continuousAt)
  have hcont : ContinuousOn (fun v => B (iteratedFDeriv ℝ j F (x,v))) S :=
    fun v hv => (hc v hv).continuousWithinAt
  exact hcont.congr (fun v hv => hEq v hv)

/-- The factorially weighted partial-jet norm is continuous on a common smooth domain. -/
theorem continuousOn_partial_jetNorm (r : ℕ) (F : E × V → W) (x : E) (S : Set V)
    (hF : ∀ v ∈ S, ContDiffAt ℝ r F (x,v)) :
    ContinuousOn (fun v => jetNorm r (fun z => F (z,v)) x) S := by
  unfold jetNorm jetNormOver
  apply continuousOn_finsetSum
  intro j hj
  exact continuousOn_const.mul (continuousOn_partial_derivative r j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) F x S hF).norm

end SigmaModel.WeightLaw
