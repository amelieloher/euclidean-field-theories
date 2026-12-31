module

public import SigmaModel.Statements.Del.ReverseBias
import SigmaModel.Proofs.Del.ReverseDecomposition.Split
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import Mathlib.Probability.Kernel.WithDensity

/-!
# `DelReverseDecomposition`: the two biases of the restricted joint draw
P2:L3810–3846. The joint draw at `V` is the residual law followed by the history law
(`μ ⊗ₘ K`). The restricted draw has the density `h₀` against it, and the transported one has
the density `h₁` against the joint draw at `V'` (the transport identity of
`DelRestrictedTransport`). Both are then split by `bias_split`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Hist Stiff Grad Del

namespace DelReverseDecomposition

/-- The history laws of a step form an s-finite kernel. -/
private theorem exists_historyKernel {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (p : StepData X Y (Site R R) J n) (E : Set p.Word)
    [IsFiniteMeasure (p.weights E).reference]
    (hw : Measurable (fun z : State X Y n × p.Collection => p.weight E z.1 z.2)) :
    ∃ K : Kernel (State X Y n) p.Collection, IsSFiniteKernel K ∧ ∀ r, K r = p.π E r := by
  have hZ : Measurable (p.Z E) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (p.weights E).reference)).measurable
  let k : State X Y n → p.Collection → ℝ≥0∞ := fun r γ =>
    ENNReal.ofReal (p.weight E r γ/p.Z E r)
  have hk : Measurable (Function.uncurry k) :=
    (Measurable.div hw (hZ.comp measurable_fst)).ennreal_ofReal
  let K : Kernel (State X Y n) p.Collection :=
    (Kernel.const _ (p.weights E).reference).withDensity k
  refine ⟨K,Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top,fun r => ?_⟩
  change Kernel.withDensity _ _ r = _
  rw [Kernel.withDensity_apply _ hk,Kernel.const_apply]
  rfl

/-- A normalized nonnegative cut gives a probability measure. -/
private theorem isProbabilityMeasure_cut {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {ψ : Ω → ℝ} (h0 : ∀ z, 0 ≤ ψ z) {Z : ℝ} (hZ : Z = ∫ z, ψ z ∂ρ) (hpos : 0 < Z) :
    IsProbabilityMeasure (ρ.withDensity (fun z => ENNReal.ofReal (ψ z/Z))) := by
  have hint : Integrable ψ ρ := by
    by_contra h
    rw [integral_undef h] at hZ
    exact hpos.ne' hZ
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const Z)
      (Filter.Eventually.of_forall fun z => div_nonneg (h0 z) hpos.le),
    integral_div,← hZ,div_self hpos.ne',ENNReal.ofReal_one]

end DelReverseDecomposition

open DelReverseDecomposition

/-- P2:L3810, L3832: the bias of the restricted draw is the integral of the history
covariance plus the residual covariance. -/
theorem DelReverseDecomposition.proof : DelReverseDecomposition.Stmt := by
  intro L hL tests ht c B a csp M' power Cc ac Ch ch vh Cmove cDrop cPath αHist Ctail ctail
    atail M Ader j s₀ Pmove hc hB ha hcsp hac hch hvh hCm hcD hcP hα hCt hct hat
  refine ⟨1,1,one_pos,one_pos,?_⟩
  intro u cDel hu huu hcd hcdc χ eps v heps heps1 hv radius
  refine ⟨1,1,one_pos,le_rfl,?_⟩
  intro g hg _ D p θ alloc h1 h2 hH h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Sstar h14 h15
    o A P₀ F h16 h17 h18 h19 h20 V V' h21 h22 h23 T a₀ h24 ψ₀ ψ₁ Z₀ Z₁ h25 h26 f h27 h28 h29
  -- the history law as a kernel
  obtain ⟨hfin,-,hw,hu,-,hpi⟩ := HistoryNormalisation.proof 3 le_rfl Cmove Pmove cDrop cPath
    hCm hcD hcP g.coarse h5.1.1 g.X g.Y g.TestLabel p h7 h8 ∅ MeasurableSet.empty
  have := hfin
  obtain ⟨K,hKs,hK⟩ := exists_historyKernel p ∅ hw
  have := hKs
  -- the joint draw is the residual law followed by the history law
  have facts : ∀ U : Config g.Y 3, Ecut tests.rate U < 8*tests.T →
      IsProbabilityMeasure (compactResidual D U) ∧
      (∀ᵐ q ∂compactResidual D U, IsProbabilityMeasure (p.π ∅ (q,U))) ∧
      DelJointDraw D p U = compactResidual D U ⊗ₘ
        K.comap (fun q => (q,U)) (measurable_id.prodMk measurable_const) ∧
      Measurable (fun z : Config g.X 3 × p.Collection => f (Collection.undo z.2 (z.1,U)).1) := by
    intro U hU
    have hμ : IsProbabilityMeasure (compactResidual D U) :=
      (h15.2.2 U (by rw [h1]; exact hU)).1
    refine ⟨hμ,?_,?_,?_⟩
    · have hch : MeasurableSet (chart D.tests.τ : Set (Config g.X 3)) :=
        (CompactLocalCentres.isOpen_chart _).measurableSet
      have hae : ∀ᵐ q ∂compactResidual D U, q ∈ chart D.tests.τ := by
        unfold compactResidual Grid.conditionalFine
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hch)
      filter_upwards [hae] with q hq
      refine (hpi (q,U) ?_).2.2.1
      rw [h10.2.2.2.1,← h1]
      exact hq
    · unfold DelJointDraw
      rw [← bind_map_prodMk_eq_compProd]
      simp only [Kernel.comap_apply,hK]
    · have hm : Measurable (fun z : State g.X g.Y 3 × p.Collection =>
          (Collection.undo z.2 z.1).1) := hu
      exact h27.comp (hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  obtain ⟨M₀,-,hM⟩ := h28
  -- the split, for any density against the joint draw which gives a probability measure
  have split : ∀ U : Config g.Y 3, Ecut tests.rate U < 8*tests.T →
      ∀ h : Config g.X 3 × p.Collection → ℝ, Measurable h → (∀ z, 0 ≤ h z) →
      IsProbabilityMeasure ((DelJointDraw D p U).withDensity (fun z => ENNReal.ofReal (h z))) →
      (∫ z, f (Collection.undo z.2 (z.1,U)).1
          ∂(DelJointDraw D p U).withDensity (fun z => ENNReal.ofReal (h z))) -
          projectedTest D p f U =
        (∫ q, DelHistoryBias (g := g) p f h U q ∂compactResidual D U) +
          ∫ q, DelResidualBias D p f h U q ∂compactResidual D U := by
    intro U hU h hm h0 hP
    obtain ⟨hμ,hprob,hJ,hF⟩ := facts U hU
    rw [hJ] at hP ⊢
    exact bias_split (compactResidual D U)
      (K.comap (fun q => (q,U)) (measurable_id.prodMk measurable_const))
      (fun q => p.π ∅ (q,U)) (fun q => hK (q,U)) hprob hm h0 hF (fun _ => hM _)
  -- the density at `V`
  obtain ⟨t1,t2,t3,t4,-,-,t7,-⟩ := h24
  have hψ : ∀ z, 0 ≤ ψ₀ z := by
    intro z
    simp only [ψ₀,DelJointCut]
    split_ifs
    · exact Finset.prod_nonneg fun _ _ => (χ.bounds _).1
    · exact le_rfl
  have hZ : 0 < Z₀ := by linarith
  have P0 : IsProbabilityMeasure ((DelJointDraw D p V).withDensity
      (fun z => ENNReal.ofReal (ψ₀ z/Z₀))) := isProbabilityMeasure_cut hψ rfl hZ
  refine ⟨split V h21 (fun z => ψ₀ z/Z₀) (t3.div_const _)
    (fun z => div_nonneg (hψ z) hZ.le) P0,?_⟩
  -- the density at `V'`
  have hmove : Measurable (fun z : Config g.X 3 × p.Collection => (T z.1,z.2)) :=
    (t1.comp measurable_fst).prodMk measurable_snd
  have hunmove : Measurable (fun z : Config g.X 3 × p.Collection => (T.symm z.1,z.2)) :=
    (t2.comp measurable_fst).prodMk measurable_snd
  let E : Config g.X 3 × p.Collection → ℝ := fun z =>
    Real.exp (a₀+D.b*DelTransportIncrement D p V V' T (T.symm z.1,z.2))
  have hE : Measurable E := (((t4.comp hunmove).const_mul _).const_add _).exp
  let h₁ : Config g.X 3 × p.Collection → ℝ := fun z => ψ₁ z*E z/Z₀
  have hm₁ : Measurable h₁ := ((t3.comp hunmove).mul hE).div_const _
  have h0₁ : ∀ z, 0 ≤ h₁ z := fun z =>
    div_nonneg (mul_nonneg (hψ _) (Real.exp_pos _).le) hZ.le
  have hν : ((DelJointDraw D p V).withDensity (fun z => ENNReal.ofReal (ψ₀ z/Z₀))).map
        (fun z => (T z.1,z.2)) =
      (DelJointDraw D p V').withDensity (fun z => ENNReal.ofReal (h₁ z)) := by
    have scale : ∀ (ρ : Measure (Config g.X 3 × p.Collection))
        (w : Config g.X 3 × p.Collection → ℝ), Measurable w →
        ρ.withDensity (fun z => ENNReal.ofReal (w z/Z₀)) =
          (ENNReal.ofReal Z₀)⁻¹ • ρ.withDensity (fun z => ENNReal.ofReal (w z)) := by
      intro ρ w hw'
      rw [← withDensity_smul _ hw'.ennreal_ofReal]
      congr 1
      funext z
      rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_div_of_pos hZ,ENNReal.div_eq_inv_mul]
    rw [scale _ ψ₀ t3,scale (DelJointDraw D p V') (fun z => ψ₁ z*E z)
      ((t3.comp hunmove).mul hE),Measure.map_smul _ hmove.aemeasurable]
    exact congrArg _ t7
  have P1 : IsProbabilityMeasure
      ((DelJointDraw D p V').withDensity (fun z => ENNReal.ofReal (h₁ z))) := by
    have := P0
    rw [← hν]
    infer_instance
  change (∫ z, f (Collection.undo z.2 (z.1,V')).1
      ∂((DelJointDraw D p V).withDensity (fun z => ENNReal.ofReal (ψ₀ z/Z₀))).map
        (fun z => (T z.1,z.2))) - projectedTest D p f V' = _
  rw [hν]
  exact split V' h22 h₁ hm₁ h0₁ P1

end SigmaModel
