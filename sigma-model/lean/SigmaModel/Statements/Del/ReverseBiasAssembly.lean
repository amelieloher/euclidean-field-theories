module

public import SigmaModel.Statements.Del.ReverseBias

/-!
# p.del.reverse, assembly of the two biases (P2:L3810–3846)
The decomposition and the two estimates give DelReverseBias.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory

theorem delReverseBias_of (dec : DelReverseDecomposition.Stmt)
    (his : DelReverseHistoryBias.Stmt) (res : DelReverseResidualBias.Stmt) :
    DelReverseBias.Stmt := by
  intro L hL tests ht c B a csp M' power Cc ac Ch ch vh Cmove cDrop cPath αHist Ctail ctail
    atail M Ader j s₀ Pmove hc hB ha hcsp hac hch hvh hCm hcD hcP hα hCt hct hat
  obtain ⟨u₁, c₁, hu₁, hc₁, dec⟩ := dec L hL tests ht c B a csp M' power Cc ac Ch ch vh Cmove
    cDrop cPath αHist Ctail ctail atail M Ader j s₀ Pmove hc hB ha hcsp hac hch hvh hCm hcD hcP
    hα hCt hct hat
  obtain ⟨u₂, c₂, hu₂, hc₂, his⟩ := his L hL tests ht c B a csp M' power Cc ac Ch ch vh Cmove
    cDrop cPath αHist Ctail ctail atail M Ader j s₀ Pmove hc hB ha hcsp hac hch hvh hCm hcD hcP
    hα hCt hct hat
  obtain ⟨u₃, c₃, hu₃, hc₃, res⟩ := res L hL tests ht c B a csp M' power Cc ac Ch ch vh Cmove
    cDrop cPath αHist Ctail ctail atail M Ader j s₀ Pmove hc hB ha hcsp hac hch hvh hCm hcD hcP
    hα hCt hct hat
  refine ⟨min u₁ (min u₂ u₃), min c₁ (min c₂ c₃), lt_min hu₁ (lt_min hu₂ hu₃),
    lt_min hc₁ (lt_min hc₂ hc₃), ?_⟩
  intro u cDel hu huu hcd hcdc χ eps v heps heps1 hv radius
  obtain ⟨hu1, hu23⟩ := le_min_iff.mp huu
  obtain ⟨hu2, hu3⟩ := le_min_iff.mp hu23
  obtain ⟨hc1, hc23⟩ := le_min_iff.mp hcdc
  obtain ⟨hc2, hc3⟩ := le_min_iff.mp hc23
  obtain ⟨C₁, H₁, _, hH₁, dec⟩ := dec u cDel hu hu1 hcd hc1 χ eps v heps heps1 hv radius
  obtain ⟨C₂, H₂, hC₂, _, his⟩ := his u cDel hu hu2 hcd hc2 χ eps v heps heps1 hv radius
  obtain ⟨C₃, H₃, hC₃, _, res⟩ := res u cDel hu hu3 hcd hc3 χ eps v heps heps1 hv radius
  refine ⟨2*(C₂+C₃), max H₁ (max H₂ H₃), by positivity, hH₁.trans (le_max_left _ _), ?_⟩
  intro g hg _ D p θ alloc h1 h2 hH h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Sstar h14 h15
    o A P₀ F h16 h17 h18 h19 h20 V V' h21 h22 h23 T a₀ h24 ψ₀ ψ₁ Z₀ Z₁ h25 h26 f h27 h28 h29
  have HH₁ : H₁ ≤ D.b := (le_max_left _ _).trans hH
  have HH₂ : H₂ ≤ D.b := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have HH₃ : H₃ ≤ D.b := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have e := dec g hg D p θ alloc h1 h2 HH₁ h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Sstar h14
    h15 o A P₀ F h16 h17 h18 h19 h20 V V' h21 h22 h23 T a₀ h24 h25 h26 f h27 h28 h29
  have x := his g hg D p θ alloc h1 h2 HH₂ h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Sstar h14
    h15 o A P₀ F h16 h17 h18 h19 h20 V V' h21 h22 h23 T a₀ h24 h25 h26 f h27 h28 h29
  have y := res g hg D p θ alloc h1 h2 HH₃ h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Sstar h14
    h15 o A P₀ F h16 h17 h18 h19 h20 V V' h21 h22 h23 T a₀ h24 h25 h26 f h27 h28 h29
  have key : ∀ (z a b : ℂ) (E X : ℝ), z = a + b → ‖a‖^2 ≤ C₂*E*X → ‖b‖^2 ≤ C₃*E*X →
      ‖z‖^2 ≤ 2*(C₂+C₃)*E*X := by
    intro z a b E X hz ha hb
    have h := norm_add_le a b
    rw [← hz] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg z) h 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  exact ⟨key _ _ _ _ _ e.1 x.1 y.1, key _ _ _ _ _ e.2 x.2 y.2⟩

end SigmaModel
