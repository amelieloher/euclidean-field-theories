module

public import SigmaModel.Proofs.Exp.WeightLaw.SelectionOuter
public import SigmaModel.Proofs.Exp.WeightLaw.DrawIntegral
public import SigmaModel.Proofs.Exp.IntegralBase.Directions

/-! Integrating and summing the common-law estimates at the selection (L7087–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase MeasureTheory Filter ExpComponents ExpRegion

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [NeZero n] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The outer integration and draw sum at a bounded common test. -/
theorem selection_from_inner (X : StepData) (O' : StepOps Lattice Lattice)
    (S' : StepGeometry) (a' : PolyCoef) (T : Periods G) (T' : Periods G')
    (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G)
    (C : Finset (StepLabel G G')) (M N τ D : ℝ) (hN : 0 ≤ N) (hD : 1 ≤ D) :
    let Y : StepOn 𝕜 n G G' := ⟨X,T,T',F,Kf⟩
    let Y' : StepOn 𝕜 n G G' := ⟨{X with O := O',S := S',poly := a'},T,T',F,Kf⟩
    let B := Y.selections.support C
    let m := StepOn.patternOf C
    let choices := Y.drawn B m → Option Y.g.block
    let f := fun (σ : choices) => lawRead Y Y B C (Y.choice B m σ)
    let g := fun (σ : choices) => lawRead Y Y' B C (Y.choice B m σ)
    TestPackage Y C M → ReadScales X → ReadScales Y'.toStepData → T.IsCoarse X.g T' →
    0 < X.u' → (X.g.side:ℝ)*(X.S.rStar*Real.log (2/X.u')) ≤ X.M/8 →
    (Y'.g.side:ℝ)*(Y'.S.rStar*Real.log (2/Y'.u')) ≤ Y'.M/8 →
    ∀ δ κ, Y.F.IsRegular T 8 X.M X.u 32 δ → Y.K.IsRegular T X.M X.u 32 κ →
    (∀ o ∈ B, ∀ x ∈ B, (1+(T'.graphDist x o:ℝ))^8 ≤ D) →
    (8*(Fintype.card choices)*N*D^7 ≤ τ) →
    (∀ V, Y.GoodOutput C V → ∀ σ η, ‖f σ η V-g σ η V‖ ≤ N) →
    ((∀ l ∈ C, l.outs = ∅) → ∀ V, Y.GoodOutput C V → ∀ σ η,
      JetAt 8 Y.u' (fun W => f σ η W-g σ η W) V N) →
    SelectionDifferenceLe Y C (Y.selections.weight C) (Y.weightWith Y' C) τ := by
  intro Y Y' B m choices f g hTest hRead hRead' hc hu hm hm' δ κ hF hK hDist hτ hvalue hJet
  have hcard : 0 ≤ (Fintype.card choices:ℝ) := by positivity
  have hD' : 1 ≤ D^7 := one_le_pow₀ hD
  have hτ' : (Fintype.card choices:ℝ)*N ≤ τ := by
    calc
      _ ≤ 8*(Fintype.card choices)*N*D^7 := by
        nlinarith [mul_nonneg hcard hN,mul_le_mul_of_nonneg_left hD'
          (show 0 ≤ 8*(Fintype.card choices:ℝ)*N by positivity)]
      _ ≤ τ := hτ
  have : IsProbabilityMeasure (sphUnif n) :=
    isProbabilityMeasure_sphUnif (Nat.pos_of_ne_zero (NeZero.ne n))
  have : IsProbabilityMeasure (productUnif (Y.fixed B m) n) := by
    unfold productUnif
    infer_instance
  have hInt (V : Config G' n) (hV : Y.GoodOutput C V) (σ : choices) :
      Integrable (fun η => f σ η V) (productUnif (Y.fixed B m) n) ∧
      Integrable (fun η => g σ η V) (productUnif (Y.fixed B m) n) :=
    ⟨lawRead_integrable Y Y C M hTest B rfl _ (choice_mem Y C σ) V hV,
      lawRead_integrable Y Y' C M hTest B rfl _ (choice_mem Y C σ) V hV⟩
  have hW (V : Config G' n) :
      Y.weightWith Y' C V = if Y.GoodOutput C V then
        ∑ σ : choices, ∫ η, g σ η V ∂productUnif (Y.fixed B m) n else 0 :=
    common_weightWith X O' S' a' T T' F Kf C V
  have hv (V : Config G' n) : ‖Y.selections.weight C V-Y.weightWith Y' C V‖ ≤ τ := by
    rw [hW]
    change ‖Y.weightIn B C V - _‖ ≤ τ
    unfold StepOn.weightIn
    by_cases hV : Y.GoodOutput C V
    · rw [ite_eq_left hV,ite_eq_left hV]
      change ‖(∑ σ : choices, ∫ η, f σ η V ∂productUnif (Y.fixed B m) n) -
        ∑ σ : choices, ∫ η, g σ η V ∂productUnif (Y.fixed B m) n‖ ≤ τ
      exact (draw_integral_difference (productUnif (Y.fixed B m) n)
        (fun σ η => f σ η V) (fun σ η => g σ η V)
        (fun σ => (hInt V hV σ).1) (fun σ => (hInt V hV σ).2) (hvalue V hV)).trans hτ'
    · rw [ite_eq_right hV,ite_eq_right hV,sub_self,norm_zero]
      exact (mul_nonneg hcard hN).trans hτ'
  refine ⟨fun hn o ho => ?_,hv⟩
  have hlocal : DependsOn (fun V => Y.selections.weight C V-Y.weightWith Y' C V) (B : Set G') := by
    intro V W hVW
    have hX : OutputContext Y C V W := ⟨hRead,hc,hu,hm,fun x hx => hVW x hx⟩
    have hY : OutputContext Y' C V W := ⟨hRead',hc,hu,hm',fun x hx => hVW x hx⟩
    change Y.selections.weight C V-Y.weightWith Y' C V =
      Y.selections.weight C W-Y.weightWith Y' C W
    rw [hX.weight_eq hF hK,mixed_output_eq Y O' S' a' C V W hX hF hK hY]
  have hJ (V : Config G' n) (hV : ∀ e ∈ Y.selections.graph T' C, ‖T'.diff V e‖ < 4*X.u') :
      JetAt 7 X.u' (fun W => Y.selections.weight C W-Y.weightWith Y' C W) V
        (Fintype.card choices*N) := by
    have hg := Y.goodOutput_of_shortGraph hV
    have hG := good_germ Y C V hg
    apply selection_jet_difference 7 X O' S' a' T T' F Kf C V N hG
    intro σ
    exact lawRead_outer_jet Y O' S' a' C M N hTest hRead.grid hc hu hN _
      (choice_mem Y C σ) V hg (fun W hW η => hJet hn W hW σ η)
  refine ⟨fun V hV j A => (hJ V hV).1 j A,?_⟩
  obtain ⟨c,hc',hb⟩ := anchored_bound T' X.u' o B (Y.selections.graph T' C)
    (fun V => Y.selections.weight C V-Y.weightWith Y' C V)
    (Fintype.card choices*N) D hu.le (mul_nonneg hcard hN) hD hlocal (hDist o ho) hJ
  exact ⟨c,hc'.trans (by simpa [mul_assoc] using hτ),hb⟩

end SigmaModel.WeightLaw

