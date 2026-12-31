module

public import SigmaModel.Statements.Stiff.ClockSteps

/-!
# u.clk.reference-ratio, the fixed point, P2:L3011–3012
The intermediate value theorem on the interval of trial ratios.
-/

@[expose] public section

namespace SigmaModel

theorem ReferenceFixedPoint.proof : ReferenceFixedPoint.Stmt := by
  intro f hf hm
  let g : ℝ → ℝ := fun x => f x - x
  have hg : ContinuousOn g (Set.Icc (1/2 : ℝ) 2) := hf.sub continuous_id.continuousOn
  have hl : 0 ≤ g (1/2) := by
    have h := (hm (1/2) (by constructor <;> norm_num)).1
    dsimp [g]
    linarith
  have hu : g 2 ≤ 0 := by
    have h := (hm 2 (by constructor <;> norm_num)).2
    dsimp [g]
    linarith
  have hmid : (0 : ℝ) ∈ Set.Icc (g 2) (g (1/2)) := ⟨hu, hl⟩
  have hex := (intermediate_value_Icc' (show (1/2 : ℝ) ≤ 2 by norm_num) hg) hmid
  obtain ⟨θ, hθ, hzero⟩ := hex
  exact ⟨θ, hθ, sub_eq_zero.mp hzero⟩

end SigmaModel
