module

public import SigmaModel.Proofs.Exp.WeightFactor.PairFactors
public import SigmaModel.Proofs.Exp.WeightFactor.MixedLocal
import SigmaModel.Proofs.Exp.IntegralBase.IntegrandMeas
import SigmaModel.Proofs.Exp.IntegralBase.PowerUniform

/-! # Localized tests for the actual pair on any unmarked-output selection (L7087–L7092). -/

public section

namespace SigmaModel.WeightFactor.PairFactors

open Classical IntegralBase
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {p : PairParameters n G G'} {C : Finset (StepLabel G G')} {D Dw : ℝ}
    (b : PairFactors p C D Dw 𝕜)

theorem inputLocalX (choice : G' → Option Lattice)
    (hc : ∀ y k, choice y = some k → k ∈ b.X.g.block) (V : Config G' n) :
    DependsOn (b.X.integrand p.region C V choice)
      ((readSites b.X p.region C ∪ b.X.fixed p.region p.marks : Finset G) : Set G) := by
  rw [b.marks]
  exact integrand_input_local b.X b.boundsX.grid b.boundsX.coarse b.boundsX.avg b.boundsX.size
    b.boundsX.radius b.boundsX.angle b.boundsX.mask b.boundsX.sym b.boundsX.smooth
    b.boundsX.cover p.region C b.supportX choice hc V

theorem inputLocalY (choice : G' → Option Lattice)
    (hc : ∀ y k, choice y = some k → k ∈ b.Y.g.block) (V : Config G' n) :
    DependsOn (b.Y.integrand p.region C V choice)
      ((readSites b.Y p.region C ∪ b.Y.fixed p.region p.marks : Finset G) : Set G) := by
  rw [b.marks]
  exact integrand_input_local b.Y b.boundsY.grid b.boundsY.coarse b.boundsY.avg b.boundsY.size
    b.boundsY.radius b.boundsY.angle b.boundsY.mask b.boundsY.sym b.boundsY.smooth
    b.boundsY.cover p.region C b.supportY choice hc V

/-- The original local-test proof applies to any selection without output marks. -/
theorem localTests_of_bounds (X : StepOn 𝕜 n G G') (h : FactorBounds X D)
    (base : Config G' n) (choice : G' → Option Lattice) {a b' : ℝ}
    (hab : a < b') (hb : 0 < b') (hb' : b' < (4*X.u')^2) (hu' : 0 < X.u')
    (hu'' : X.u' ≤ 2) (hnom : ¬hasOutput (StepOn.patternOf C))
    (hc : ∀ y k, choice y = some k → k ∈ X.g.block)
    (hm : ∀ V q, (∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4*X.u') →
      JetAt 8 X.u' (fun W => X.marked ⟨X.selections.support C,StepOn.patternOf C,W,q⟩
        (fixedAct X C) choice) V 1) :
    LocalTests X C base choice a b' 8 := by
  obtain ⟨C₀,hC₀,hpow⟩ := power_part_uniform
  have hmark : ∀ V q, (∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4*X.u') →
      JetAt 8 X.u' (fun W => X.marked ⟨X.selections.support C,StepOn.patternOf C,W,q⟩
        (fixedAct X C) choice) V (markedAmplitude X C 0) := by
    simpa only [markedAmplitude,div_zero,zero_mul,Real.exp_zero] using hm
  have hloc : ∀ V, DependsOn (X.integrand (X.selections.support C) C V choice)
      ((readSites X (X.selections.support C) C ∪
        X.fixed (X.selections.support C) (StepOn.patternOf C) : Finset G) : Set G) :=
    fun V => integrand_input_local X h.grid h.coarse h.avg h.size h.radius h.angle h.mask h.sym
      h.smooth h.cover (X.selections.support C) C
      (fun l hl => Finset.subset_biUnion_of_mem _ hl) choice hc V
  refine ⟨localIntegrand_output_local X C base choice a b',
    localIntegrand_measurable X C base choice a b' hab h.angle h.Kc h.W
      h.smooth h.cover (X.parent base),
    localIntegrand_input_local X C base choice a b' hloc,
    localIntegrand_small X C base choice a b' h.angle h.Kc h.grid h.coarse,?_,?_⟩
  · exact localPull_smooth_any X C base choice a b' hnom h.grid h.coarse h.avg
      h.size h.radius h.angle h.mask h.sym h.smooth h.cover h.cut h.kind h.Kc le_rfl hc
      hmark hab hb hb' hu'
  · exact localPull_uniform_any X C base choice a b' hnom h.grid h.coarse h.avg
      h.size h.radius h.angle h.mask h.sym h.smooth h.cover h.cut h.kind h.Kc h.W le_rfl hc
      hmark hC₀ (hpow 8 le_rfl) h.one h.Nnonneg h.Nbound hab hb hb' hu' hu''

theorem mixedTests (h : p.Angles) (base : Config G' n) (choice : G' → Option Lattice)
    {a b' : ℝ} (hab : a < b') (hb : 0 < b') (hb' : b' < (4*p.w)^2)
    (hnom : ¬hasOutput p.marks) (hc : ∀ y k, choice y = some k → k ∈ b.Y.g.block) :
    LawTest b.Y C 8 (mixedTest (X := b.X) (Y := b.Y) C base choice a b') := by
  have hXc : ∀ y k, choice y = some k → k ∈ b.X.g.block := by rw [b.common.same] at hc; exact hc
  have hno : ¬hasOutput (StepOn.patternOf C) := b.marks ▸ hnom
  have hmX (V : Config G' n) (q : Config G n)
      (hV : ∀ f ∈ b.X.selections.graph b.X.T' C, ‖b.X.T'.diff V f‖ < 4*b.X.u') :
      JetAt 8 b.X.u' (fun W => b.X.marked ⟨b.X.selections.support C,StepOn.patternOf C,W,q⟩
        (fixedAct b.X C) choice) V 1 := by
    have H := b.markedX V q (fixedAct b.X C) choice
      ((b.common.goodOutput C V).mp (b.X.goodOutput_of_shortGraph hV)) hnom hXc
    simpa only [b.regionX,b.marks] using H
  have hmY (V : Config G' n) (q : Config G n)
      (hV : ∀ f ∈ b.Y.selections.graph b.Y.T' C, ‖b.Y.T'.diff V f‖ < 4*b.Y.u') :
      JetAt 8 b.Y.u' (fun W => b.Y.marked ⟨b.Y.selections.support C,StepOn.patternOf C,W,q⟩
        (fixedAct b.Y C) choice) V 1 := by
    simpa only [b.region,b.marks] using b.markedY V q (fixedAct b.Y C) choice
      (b.Y.goodOutput_of_shortGraph hV) hnom hc
  have hX := localTests_of_bounds (C := C) b.X b.boundsX base choice hab hb
    (by rwa [b.angleX]) (by rw [b.angleX]; exact h.w) (by rw [b.angleX]; linarith [h.small])
    hno hXc hmX
  have hY := localTests_of_bounds (C := C) b.Y b.boundsY base choice hab hb
    (by rwa [b.angleY]) (by rw [b.angleY]; exact h.w) (by rw [b.angleY]; linarith [h.small])
    hno hc hmY
  exact mixed_lawTest b.common C base choice a b' hX hY

end SigmaModel.WeightFactor.PairFactors
