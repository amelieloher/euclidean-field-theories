module

public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Statements.Step.JetAssembly

/-! Real isometric scalar extension of tested spin jets, L2064–L2092. -/

public section

namespace SigmaModel.Periods

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u A : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {f : Config G n → ℝ}

/-- An isometric real scalar extension preserves a tested jet bound. -/
theorem SmoothLe.ofReal (h : T.SmoothLe r u o E f A) :
    T.SmoothLe r u o E (fun q => (f q : 𝕜)) A := by
  obtain ⟨hs, a, ha, hj⟩ := h
  refine ⟨?_, a, ha, ?_⟩
  · intro q hq m Z
    exact ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).contDiff.contDiffAt).comp 0 (hs q hq m Z)
  · intro m hm q hq Z hZ
    have hdiff := (hs q hq m Z).of_le (show (m : WithTop ℕ∞) ≤ r by exact_mod_cast hm)
    change ‖iteratedFDeriv ℝ m
      ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) ∘ fun z => f (rotateSpins Z z q)) 0 _‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hdiff le_rfl]
    change ‖((iteratedFDeriv ℝ m (fun z => f (rotateSpins Z z q)) 0
      (fun j => Pi.single j 1) : ℝ) : 𝕜)‖ ≤ a m
    rw [RCLike.norm_ofReal]
    exact hj m hm q hq Z hZ

end SigmaModel.Periods
