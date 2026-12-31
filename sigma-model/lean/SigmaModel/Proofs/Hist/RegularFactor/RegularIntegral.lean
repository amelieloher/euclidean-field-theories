module

public import SigmaModel.Proofs.Hist.RegularFactor.CompactIntegral
public import SigmaModel.Proofs.Hist.RegularFactor.Kernel
public import SigmaModel.Proofs.Compact.FactorGuards.RegularFactorGuards
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.PartitionSmooth.Proof

/-!
# HistoryRegularIntegral

Smoothness, normalization and positivity of the regular observation integral on a
general coarse chart, P2:L1876–1878, L2481, L2501 and L2602.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.CompactMinimumTools
open scoped Topology

namespace SigmaModel.HistoryRegularIntegral

noncomputable section

namespace RegularData

variable {g : Grid} {n : ℕ} (A : RegularData g n)

private theorem regular_eq_integral (v : Coarse g n)
    (hv : v ∈ ambientChart (chart A.ρ)) :
    normalizedExtension (g.regularFactor A.φ A.t A.b A.U A.S A.Z) v =
      ∫ q, A.kernel (v, fun x => (q x : Amb n)) ∂productUnif g.X n := by
  rw [normalizedExtension_apply _ _ hv.choose]
  simp_rw [A.kernel_spin v hv.choose]
  rw [integral_indicator (isOpen_chart A.t.τ).measurableSet]
  rfl


theorem regular_smooth (hn : 0 < n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (g.regularFactor A.φ A.t A.b A.U A.S A.Z))
      (ambientChart (chart A.ρ)) := by
  have := isProbabilityMeasure_sphUnif hn
  have hμ : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  have hc (R : ℕ) [NeZero R] : IsOpen
      (ambientChart (chart (R := R) (n := n) A.ρ)) := isOpen_ambientChart (isOpen_chart _)
  have hF := compact_integral_on (productUnif g.X n) (hc g.coarse)
    (isOpen_ambientChart isOpen_univ) A.kernel_smooth
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
    (fun q => chart_ambient_coe _ (mem_univ q))
  exact hF.1.congr (A.regular_eq_integral)


private theorem continuousOn_normalized_trace {X E : Type*} [Fintype X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Config X n → E}
    {D : Set (Config X n)} (h : ContinuousOn (normalizedExtension F) (ambientChart D)) :
    ContinuousOn F D :=
  (h.comp (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)).continuousOn
    (fun _ hq => chart_ambient_coe _ hq)).congr (fun q _ => (normalizedExtension_coe F q).symm)

private theorem continuous_centre : ContinuousOn A.S (chart A.ρ) := by
  have h := continuousOn_normalized_trace A.smoothS.continuousOn
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_pi
  intro x
  apply Continuous.subtype_mk
  exact (continuous_apply x).comp (continuousOn_iff_continuous_domRestrict.mp h)

private theorem continuous_partition :
    ContinuousOn A.Z (chart A.t.τ ×ˢ chart A.ρ) := by
  have h := continuousOn_normalized_trace A.smoothZ.continuousOn
  have hc : Continuous (joinState : State g.X g.Y n → Config (g.X ⊕ g.Y) n) := by
    apply continuous_pi
    intro k
    cases k with
    | inl x => exact (continuous_apply x).comp continuous_fst
    | inr Y => exact (continuous_apply Y).comp continuous_snd
  exact (h.comp hc.continuousOn (fun _ hp => hp.1)).congr fun r _ => by
    have hsplit : splitState (joinState r) = r := by rfl
    exact congrArg A.Z hsplit

theorem regular_guards (hn : 3 ≤ n) (hg : g.Legal) (hφ : IsBump A.φ) (hb : 0 < A.b)
    (hρ : 0 < A.ρ) (hZ : ∀ q ∈ chart A.t.τ, ∀ V ∈ chart A.ρ, 1 ≤ A.Z (q, V)) :
    ∀ V ∈ chart A.ρ,
      IntegrableOn (fun q => g.regularIntegrand A.φ A.t A.b A.U A.S A.Z q V)
        (chart A.t.τ) (productUnif g.X n) ∧
      0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V ∧
      IsProbabilityMeasure (g.conditionalFine A.φ A.t A.b A.U A.S A.Z V) := by
  have h := CompactRegularFactorGuards.proof n hn g A.φ A.t hφ hg A.valid A.ρ A.ρ'
    hρ A.margin.le A.b hb A.U A.S A.Z (continuousOn_normalized_trace A.smoothU.continuousOn)
    A.continuous_centre A.continuous_partition hZ A.residual
  intro V hV
  exact ⟨(h.1 V hV).1, (h.1 V hV).2.1, (h.1 V hV).2.2.1⟩

end RegularData
end

end SigmaModel.HistoryRegularIntegral

namespace SigmaModel

open HistoryRegularIntegral

/-- The regular integral follows from the smoothness and normalization of the
history partition, P2:L1876–1878. -/
theorem HistoryRegularIntegral.proof : HistoryRegularIntegral.Stmt := by
  have hSmooth := HistoryPartitionSmooth.proof_of HistoryInverseSupport.proof
    HistoryNormalisation.proof
  intro n hn φ hφ t ht C Q c₀ cPath hC hc₀ hcPath g hg _ d hD hDS hchart
    U S ρ ρ' hρ _ hρ' hU hS hm
  have hs := ((hSmooth n hn C Q c₀ cPath hC hc₀ hcPath g.coarse hg.1
    g.X g.Y g.TestLabel d hD hDS).1 ∅ MeasurableSet.empty).1
  rw [hchart] at hs
  let A : RegularData g n := ⟨φ, t, d.b, U, S, d.Z ∅, ρ, ρ', ht, hρ', hU, hS, hs, hm⟩
  have hN := HistoryNormalisation.proof n hn C Q c₀ cPath hC hc₀ hcPath g.coarse hg.1
    g.X g.Y g.TestLabel d hD hDS ∅ MeasurableSet.empty
  have hp (q : Config g.X n) (hq : q ∈ chart t.τ) (V : Config g.Y n) :
      1 ≤ A.Z (q, V) :=
    ((hN.2.2.2.2.2 (q, V) (hchart.symm ▸ hq)).2.1)
  exact ⟨A.regular_smooth (by omega), A.regular_guards hn hg hφ
    (zero_lt_one.trans_le hD.positive.2.1) hρ (fun q hq V _ => hp q hq V)⟩

end SigmaModel
