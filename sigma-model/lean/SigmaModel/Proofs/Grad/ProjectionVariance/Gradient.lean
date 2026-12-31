module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectionVariance.Basic
public import SigmaModel.Proofs.Grad.ProjectionVariance.History
public import SigmaModel.Proofs.Grad.ProjectionVariance.Restrict
public import SigmaModel.Proofs.Hist.PartitionSmooth.Ambient

/-!
# The fine gradient of the history average (t.grad.project/variance, P2:L3597 and L3601)

The block bounds of `GradHistoryBlock`, restricted to the fine sites and added over the
blocks, at one endpoint of the chart.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist

namespace SigmaModel.GradProjectionVariance

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (h : StepData X Y (Site R R) J n)

/-- The test and its site derivatives are bounded by `M` at all fields reconstructed from the
endpoint `r`. -/
@[expose] def FieldBounds (f : Config X n → ℂ) (M : ℝ) (r : State X Y n) : Prop :=
  ∀ γ : h.Collection, h.active ∅ r γ →
    ‖f (Collection.undo γ r).1‖ ≤ M ∧
    (∀ j, ‖f (Collection.undo (Collection.erase γ j) r).1‖ ≤ M) ∧
    ∀ x, complexSiteSq f (Collection.undo γ r).1 x ≤ M

/-- The squared site derivatives of the history average in the fine field, summed over the
sites, against those of the test and the removal forms of the blocks. -/
theorem sum_siteSq_mean_le (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P)
    {f : Config X n → ℂ} {r : State X Y n} (hr : r ∈ h.chart) {M : ℝ}
    (hM : FieldBounds h f M r) {B e u₀ : ℝ}
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (historyMean h f ∘ splitState))
      (ambientChart (splitState ⁻¹' h.chart)))
    (hblock : ∀ o, gradBlockSq h (historyMean h f) r o ≤
      B * (∫ γ, ∑ x, (if h.block x = o then
          complexSiteSq f (Collection.undo γ r).1 x else 0) ∂h.π ∅ r) +
        B * e * historyRemoval h u₀ (some o) f r) :
    ∑ x, complexSiteSq (fun q => historyMean h f (q, r.2)) r.1 x ≤
      B * (∫ γ, ∑ x, complexSiteSq f (Collection.undo γ r).1 x ∂h.π ∅ r) +
        B * e * ∑ o, historyRemoval h u₀ (some o) f r := by
  obtain ⟨hprob, hact⟩ := law_facts h hn hR hp hs hr
  have hd : DifferentiableAt ℝ (normalizedExtension (historyMean h f ∘ splitState))
      (Bg.ambientConfig (joinState (r.1, r.2))) := by
    have hopen := HistoryPartitionSmooth.isOpen_chartSet (X := X) (Y := Y) (n := n)
      hp.domains.1
    have hmem : Bg.ambientConfig (joinState r) ∈ ambientChart (splitState ⁻¹' h.chart) :=
      CompactLocalCentres.ambientChart_coe _ _ (show splitState (joinState r) ∈ h.chart from hr)
    exact (hsm.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have h1 : ∑ x, complexSiteSq (fun q => historyMean h f (q, r.2)) r.1 x ≤
      ∑ o, gradBlockSq h (historyMean h f) r o := by
    have h2 : ∑ o, gradBlockSq h (historyMean h f) r o =
        ∑ z, complexSiteSq (historyMean h f ∘ splitState) (joinState r) z := by
      unfold gradBlockSq
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [h2, Fintype.sum_sum_type]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun x _ => le_of_eq ?_)
      (Finset.sum_nonneg fun y _ => siteSq_nonneg _ _ _)
    exact complexSiteSq_restrict (historyMean h f ∘ splitState) r.2 r.1 hd x
  have hXm : Measurable fun γ : h.Collection => (Collection.undo γ r).1 :=
    ((HistorySiteOmission.measurable_collection_undo hp.normalized).comp
      measurable_prodMk_left).fst
  have hbi (o : Site R R) : Integrable (fun γ => ∑ x, if h.block x = o then
      complexSiteSq f (Collection.undo γ r).1 x else 0) (h.π ∅ r) := by
    refine integrable_finsetSum _ fun x _ => ?_
    split_ifs
    · refine Integrable.of_bound ((measurable_siteSq f x).comp hXm).aestronglyMeasurable M
        (hact.mono fun γ hγ => ?_)
      rw [Real.norm_of_nonneg (siteSq_nonneg _ _ _)]
      exact (hM γ hγ).2.2 x
    · exact integrable_zero _ _ _
  refine h1.trans ((Finset.sum_le_sum fun o _ => hblock o).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum _ fun o _ => hbi o]
  congr 2
  refine integral_congr_ae (.of_forall fun γ => ?_)
  dsimp only
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

end SigmaModel.GradProjectionVariance

end
