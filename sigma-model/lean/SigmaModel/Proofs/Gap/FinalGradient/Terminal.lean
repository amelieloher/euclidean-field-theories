module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectionVariance.Restrict
public import SigmaModel.Proofs.Hist.JetInsertion.Measurable
public import SigmaModel.Proofs.Grad.PrefixPath.Tangent
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
public import SigmaModel.Proofs.Hist.Omission.Closed.HistoryFinalOmission

/-!
# Two facts on the terminal step, for `GapFinalGradient` (P2:L6199–6203)

At the terminal step the fine sites are the blocks and there is no observed field.

* `gradBlockSq_spinState`: the block gradient of the history mean is the site gradient of its
  value on spin fields.
* `lintegral_terminal_histories_le`: under the output law with the bonds `D` omitted, the
  reconstructed spins have law at most `(B (1 + log b)^Q)^|D|` times the incoming compact law
  (p.cpt.omit/final, P2:L1900–1901).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapFinalGradient

open Compact Hist Stiff Grad

variable {R n : ℕ} [NeZero R]

/-- At a step with singleton blocks and no observed field, the block gradient at `o` of a
function `G` of states is the site gradient at `o` of `G` on spin fields. -/
theorem gradBlockSq_spinState {J : Type} [Fintype J] [LinearOrder J]
    (h : StepData (Site R R) Empty (Site R R) J n) (hblock : h.block = id)
    (G : State (Site R R) Empty n → ℂ) (q : Config (Site R R) n)
    (hG : DifferentiableAt ℝ (normalizedExtension (G ∘ splitState))
      (Bg.ambientConfig (joinState (spinState q))))
    (o : Site R R) :
    gradBlockSq h G (spinState q) o = complexSiteSq (fun q => G (spinState q)) q o := by
  have h1 : gradBlockSq h G (spinState q) o =
      complexSiteSq (G ∘ splitState) (joinState (spinState q)) (.inl o) := by
    unfold gradBlockSq
    have hx (x : Site R R) : h.blockOf (.inl x) = x := congrFun hblock x
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset Empty))
      (fun e _ => e.elim), add_zero, Finset.sum_eq_single o]
    · exact ite_eq_left (hx o)
    · exact fun x _ hxo => ite_eq_right (fun he => hxo ((hx x).symm.trans he))
    · exact fun ho => (ho (Finset.mem_univ o)).elim
  rw [h1]
  exact (GradProjectionVariance.complexSiteSq_restrict (G ∘ splitState) noObservation q hG o).symm

/-- The reconstructed spins of the terminal step under the output law with the bonds `D`
omitted, for a nonnegative function of the spins. -/
theorem lintegral_terminal_histories_le [LinearOrder (Bond R)] (hn : 3 ≤ n) (hR : 3 ≤ R)
    {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    {d : StepData (Site R R) Empty (Site R R) (Bond R) n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath) (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    (hstep : TerminalStep d t U a₂ cut) (D : Finset (Bond R)) {Λ : ℝ≥0∞}
    (hom : d.restoredFine (d.omittedJoint D Set.univ) ≤ Λ • d.input.map Prod.fst)
    {F : Config (Site R R) n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, ∫⁻ γ, F (Collection.undo γ (spinState q)).1 ∂d.π ∅ (spinState q)
        ∂terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
          (fun e q => terminalPass t.mesh 8 a₂ cut q e) D) ≤
      Λ * ∫⁻ X, F X ∂compactLaw t d.b U := by
  have hker := HistoryTerminalKernel.proof n hn t C P c₀ cPath hC hc₀ hcp R hR hg d hp hs U a₂
    cut hstep
  have hw := HistEndKernels.weighted_of_normalisation HistoryNormalisation.proof hn hC hc₀ hcp hR
    hp hs
  have := hw.finite
  have hspin : Measurable (spinState : Config (Site R R) n → State (Site R R) Empty n) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable fun q : Config (Site R R) n => (d.weights ∅).joint (spinState q) :=
    (HistEndKernels.measurable_joint _ hw.measurable).comp hspin
  have hundo : Measurable fun z : State (Site R R) Empty n × d.Collection =>
      (Collection.undo z.2 z.1).1 :=
    measurable_fst.comp (HistoryJetInsertion.measurable_collection_undo hp)
  have hG : Measurable fun z : State (Site R R) Empty n × d.Collection =>
      F (Collection.undo z.2 z.1).1 := hF.comp hundo
  have h1 : (∫⁻ q, ∫⁻ γ, F (Collection.undo γ (spinState q)).1 ∂d.π ∅ (spinState q)
        ∂terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
          (fun e q => terminalPass t.mesh 8 a₂ cut q e) D) =
      ∫⁻ X, F X ∂d.restoredFine (d.omittedJoint D Set.univ) := by
    rw [StepData.restoredFine, lintegral_map hF hundo, ← hker.2.2.2 D,
      Measure.lintegral_bind hm.aemeasurable hG.aemeasurable]
    refine lintegral_congr fun q => ?_
    unfold HistoryWeights.joint
    rw [lintegral_map hG measurable_prodMk_left]
    rfl
  rw [h1]
  refine (lintegral_mono' hom le_rfl).trans_eq ?_
  rw [hker.1, lintegral_smul_measure, smul_eq_mul]

end SigmaModel.GapFinalGradient
