module

public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Pred.Distance.StripAverages

/-! CutGridDistance, P2:L2440–2457, P2:L2897 and P2:L3253–3256. -/

public section

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Distance

theorem CutGridDistance.proof : CutGridDistance.Stmt := by
  constructor
  · intro g hg
    exact ⟨finite_index_dist g hg, fun x y => (liftIndex_bounds g hg x y).1,
      fun x y => (liftIndex_bounds g hg x y).2, cutDistance_lower g hg⟩
  · intro α hα
    let Cn := 8 * Real.exp α * (∑' k : ℕ, Real.exp (-(α/2) * k))
    let Cb := 4 * Real.exp α
    have hCn : 0 ≤ Cn := by
      exact mul_nonneg (by positivity) (tsum_nonneg fun _ => Real.exp_nonneg _)
    have hCb : 0 ≤ Cb := by positivity
    refine ⟨Cn+Cb+64, by positivity, ?_⟩
    intro g hg Y
    refine ⟨(narrow_average hα g hg Y).trans ?_,
      (broad_average hα g hg Y).trans ?_, (sqrt_average g hg Y).trans ?_⟩
    · change Cn * g.L * Real.exp (-α * cutDistance Y) ≤ _
      gcongr
      linarith
    · change Cb * (g.L : ℝ)^2 * Real.exp (-α * cutDistance Y) ≤ _
      gcongr
      linarith
    · gcongr
      linarith

end SigmaModel
