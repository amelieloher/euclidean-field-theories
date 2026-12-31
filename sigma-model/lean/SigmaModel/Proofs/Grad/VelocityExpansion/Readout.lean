module

public import SigmaModel.Proofs.Grad.VelocityExpansion.ChartMoments
public import SigmaModel.Proofs.Grad.VelocityExpansion.VelocityMoments
public import SigmaModel.Proofs.Grad.VelocityExpansion.Prediction

/-!
# Regular law readouts for GradVelocityExpansion
P2:L3357–3370. Apply the chart estimates to the coordinate and the weak response at a site.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open Bg Grad Compact Stiff GradVelocityPositiveForms

noncomputable section

variable {g : Grid} {d : ℕ}

abbrev law (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) :=
  euclidLaw D.b (D.W V E)

abbrev coord (x : g.X) (z : EuclidCoords g.X d) := euclidSite z x

abbrev ambientCoord (E : Frame d g.X) (x : g.X) (z : EuclidCoords g.X d) :=
  E x (coord x z)

abbrev coefficient (D : ConditionalData g d) (x y : g.X) :=
  D.b⁻¹ * g.C D.φ D.incoming.K x y

abbrev responsePart (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (r : EuclidCoords g.X d → EuclidCoords g.X d) (x : g.X) (z : EuclidCoords g.X d) :=
  fderiv ℝ (fun z' => D.q V E z' x) z (r z)

private def siteCLM (x : g.X) : EuclidCoords g.X d →L[ℝ] Amb d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))

/-- The moments supplied by local Taylor control and the response bounds. -/
structure ReadoutInput (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (w : g.Y → Amb (d+1)) (r : EuclidCoords g.X d → EuclidCoords g.X d)
    (α H : ℝ) (x : g.X) : Prop where
  frame : FrameBounds D α H V w x
  coordLp : MomentBound (law D V E) 16 (coord x)
    (H * min (localScale D α V x) (D.tests.τ^3))
  coordMean : ‖∫ z, coord x z ∂law D V E‖ ≤ H*localScale D α V x^3
  responseLp : MomentBound (law D V E) 4 (fun z => coord x (r z))
    (H*localScale D α V x*gradU D α V w x)
  responseMean : ‖∫ z, coord x (r z) ∂law D V E‖ ≤ H*localScale D α V x^2*gradU D α V w x

/-- A joint majorant for the chart and derivative errors. -/
def readoutConstant (H : ℝ) : ℝ :=
  1+H+(1+2*32^3)*H^4+H^2+(2*H+(H+1)*32^2*H^2)*H

theorem readoutConstant_ge (H : ℝ) (hH : 1 ≤ H) : 1 ≤ readoutConstant H := by
  unfold readoutConstant
  have h : 0 ≤ H+(1+2*32^3)*H^4+H^2+(2*H+(H+1)*32^2*H^2)*H := by positivity
  linarith only [h]

theorem readout_of_moments {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    [IsProbabilityMeasure (law D V E)] {w : g.Y → Amb (d+1)}
    {r : EuclidCoords g.X d → EuclidCoords g.X d} {α H : ℝ} {x : g.X}
    (hH : 1 ≤ H) (ht : 0 < D.tests.τ) (ht1 : D.tests.τ ≤ 1)
    (hE : Stiff.IsFrame (D.pred V) E)
    (hT : frameVelocity D V w x (D.pred V x) = dotT D V w x)
    (hl : 0 ≤ localScale D α V x) (hl1 : localScale D α V x ≤ 1)
    (hU : 0 ≤ gradU D α V w x)
    (K : ℝ) (hK : 0 ≤ K) (hKH : K ≤ H)
    (hchart : ∀ (T : Amb (d+1)), ‖T‖ = 1 → ∀ e : Amb d →ₗᵢ[ℝ] Amb (d+1),
      ContDiff ℝ 1 (fun z => spinAt T e (cutCoord D.trunc D.tests.τ z)) ∧
      ∀ z a,
        ‖fderiv ℝ (fun z => spinAt T e (cutCoord D.trunc D.tests.τ z)) z a‖ ≤ K*‖a‖ ∧
        ‖fderiv ℝ (fun z => spinAt T e (cutCoord D.trunc D.tests.τ z)) z a - e a‖ ≤
          (2*‖z‖+(K+1)*(32/D.tests.τ)^2*‖z‖^2)*‖a‖)
    (h : ReadoutInput D V E w r α H x) :
    VelocityInputs (law D V E) (coord x) (ambientCoord E x) (fun z => D.q V E z x)
      (responsePart D V E r x) (D.pred V x) (w (g.index x)) (frameVelocity D V w x)
      (generator V w (g.index x)) (localScale D α V x) (gradU D α V w x)
      (readoutConstant H) := by
  set l := localScale D α V x
  set U := gradU D α V w x
  let T := D.pred V x
  let m := H*min l (D.tests.τ^3)
  let C := readoutConstant H
  have hH0 : 0 ≤ H := by linarith
  have hml : m ≤ H*l := mul_le_mul_of_nonneg_left (min_le_left _ _) hH0
  have hmτ : m ≤ H*D.tests.τ^3 := mul_le_mul_of_nonneg_left (min_le_right _ _) hH0
  obtain ⟨hT1, ⟨e, he⟩, -⟩ := hE x
  obtain ⟨hs, hd⟩ := hchart T hT1 e
  obtain ⟨hlin, hquad⟩ := spin_chart_moments D.trunc ht ht1 hH hl hl1 hT1 e
    h.coordLp hml hmτ
  have hq : (fun z => D.q V E z x) = (fun z => spinAt T e (cutCoord D.trunc D.tests.τ z)) ∘
      siteCLM x := by
    funext z
    change spinAt T (E x) (cutCoord D.trunc D.tests.τ (coord x z)) = _
    rw [he]
    rfl
  have hf : responsePart D V E r x = fun z =>
      fderiv ℝ (fun y => spinAt T e (cutCoord D.trunc D.tests.τ y))
        (coord x z) (coord x (r z)) := by
    funext z
    unfold responsePart
    rw [hq, fderiv_comp z (hs.differentiable (by norm_num) _)
      (siteCLM x).differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  obtain ⟨hd₁, hd₂⟩ := derivative_chart_moments D.trunc hK ht ht1 hH0 e h.coordLp
    h.responseLp hml hmτ hs hd
  rw [← hf] at hd₁ hd₂
  have hC₁ : H ≤ C := by
    dsimp [C, readoutConstant]
    have : 0 ≤ (1+2*32^3)*H^4+H^2+(2*H+(H+1)*32^2*H^2)*H := by positivity
    linarith only [this]
  have hC₂ : (1+2*32^3)*H^4 ≤ C := by
    dsimp [C, readoutConstant]
    have : 0 ≤ 1+H+H^2+(2*H+(H+1)*32^2*H^2)*H := by positivity
    linarith only [this]
  have hC₃ : K*H ≤ C := by
    have h := mul_le_mul_of_nonneg_right hKH hH0
    dsimp [C, readoutConstant]
    have : 0 ≤ 1+H+(1+2*32^3)*H^4+(2*H+(H+1)*32^2*H^2)*H := by positivity
    nlinarith only [h, this]
  have hC₄ : H+(2*H+(K+1)*32^2*H^2)*H ≤ C := by
    have h := mul_le_mul_of_nonneg_right hKH (show 0 ≤ 32^2*H^2*H by positivity)
    dsimp [C, readoutConstant]
    nlinarith only [h, show 0 ≤ 1+(1+2*32^3)*H^4+H^2 by positivity]
  have hZ := (h.coordLp.lower (p := 4) (by norm_num)).dominated
    (e.continuous.comp_aestronglyMeasurable h.coordLp.mem.aestronglyMeasurable)
    (fun z => (e.norm_map (coord x z)).le)
  have hmean := derivative_mean e (h.responseLp.lower (p := 2) (by norm_num)).mem
    (hd₁.lower (p := 2) (by norm_num)).mem h.responseMean hd₂
  have hmeanZ : ‖∫ z, ambientCoord E x z ∂law D V E‖ ≤ C*l^3 := by
    simp only [ambientCoord, he, e.integral_comp_comm, e.norm_map]
    exact h.coordMean.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  refine ⟨(h.coordLp.lower (p := 2) (by norm_num)).mem, ?_, ?_, ?_, hmeanZ, ?_, ?_, ?_, ?_, ?_⟩
  · change MomentBound _ 4 (fun z => D.q V E z x-T-E x (coord x z)) _
    refine (hlin.mono (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))).congr
      (ae_of_all _ fun z => ?_)
    change D.q V E z x-T-E x (coord x z) = _
    rw [congrFun hq z, he]
    rfl
  · change MomentBound _ 2 (fun z => D.q V E z x-((1-‖coord x z‖^2/2) • T+E x (coord x z))) _
    refine (hquad.mono (mul_le_mul_of_nonneg_right hC₂ (pow_nonneg hl _))).congr
      (ae_of_all _ fun z => ?_)
    change D.q V E z x-((1-‖coord x z‖^2/2) • T+E x (coord x z)) = _
    rw [congrFun hq z, he]
    rfl
  · change MomentBound _ 4 (fun z => E x (coord x z)) _
    rw [he]
    exact hZ.mono (hml.trans (mul_le_mul_of_nonneg_right hC₁ hl))
  · refine hd₁.mono ?_
    calc _ = (K*H)*(l*U) := by ring
         _ ≤ C*(l*U) := mul_le_mul_of_nonneg_right hC₃ (mul_nonneg hl hU)
         _ = _ := by ring
  · refine hmean.trans ?_
    calc _ = (H+(2*H+(K+1)*32^2*H^2)*H)*(l^2*U) := by ring
         _ ≤ C*(l^2*U) := mul_le_mul_of_nonneg_right hC₄ (mul_nonneg (sq_nonneg _) hU)
         _ = _ := by ring
  · exact h.frame.frame.trans (mul_le_mul_of_nonneg_right hC₁ hU)
  · simpa only [generator, Tools.spin_norm, mul_one] using
      LocFreeMoment.spinGenerator_norm (V (g.index x) : Amb (d+1)) (w (g.index x))
  · rw [hT]
    exact h.frame.dot.trans (mul_le_mul_of_nonneg_right hC₁ hU)

end
end SigmaModel.GradVelocityExpansion


