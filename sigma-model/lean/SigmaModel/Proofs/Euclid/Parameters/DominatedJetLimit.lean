module

public import SigmaModel.Proofs.Euclid.Parameters.IntegralJets

/-! # Dominated convergence of derivatives (P2:L2516, L2564, L2697–2700). -/

public section

open MeasureTheory Filter Set

namespace SigmaModel

theorem EuclidDominatedJetLimit.proof : EuclidDominatedJetLimit.Stmt := by
  intro ι κ _ _ _ _ d r U F G hU hF hG DF DG hm hb θ hθ J hJ
  dsimp [DF, DG] at hm hb
  dsimp
  obtain ⟨ε, hε, hball, hbound⟩ := hb θ hθ
  have hθb : θ ∈ Metric.ball θ ε := Metric.mem_ball_self hε
  have hFn (n : ℕ) := EuclidParameters.integral_coordinate_jets (μ := volume) (F n)
    Metric.isOpen_ball (fun z => (hF n z).mono hball)
    (fun x hx L hL => ((hm x (hball hx) L hL).1 n).aestronglyMeasurable)
    (fun L hL => by
      obtain ⟨A, hAi, hA⟩ := hbound L hL
      exact ⟨A, hAi, fun z x hx => (hA z x hx).1 n⟩)
  have hGn := EuclidParameters.integral_coordinate_jets (μ := volume) G
    Metric.isOpen_ball (fun z => (hG z).mono hball)
    (fun x hx L hL => (hm x (hball hx) L hL).2.1.aestronglyMeasurable)
    (fun L hL => by
      obtain ⟨A, hAi, hA⟩ := hbound L hL
      exact ⟨A, hAi, fun z x hx => (hA z x hx).2⟩)
  have hf n := (hFn n).2 θ hθb J hJ
  have hg := hGn.2 θ hθb J hJ
  refine ⟨fun n => (hf n).1, hg.1, fun n => (hf n).2, hg.2, ?_⟩
  simp_rw [(fun n => (hf n).2), hg.2]
  obtain ⟨A, hAi, hA⟩ := hbound J hJ
  exact tendsto_integral_of_dominated_convergence A
    (fun n => ((hm θ hθ J hJ).1 n).aestronglyMeasurable) hAi
    (fun n => Filter.Eventually.of_forall fun z => (hA z θ hθb).1 n) (hm θ hθ J hJ).2.2

end SigmaModel

