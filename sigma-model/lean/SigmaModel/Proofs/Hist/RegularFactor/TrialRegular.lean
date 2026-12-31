module

public import SigmaModel.Proofs.Hist.RegularFactor.TrialIntegral
public import SigmaModel.Proofs.Hist.RegularFactor.TrialPartitionJets

/-!
# HistoryTrialRegular

Continuity of every spin jet of the regular factor and of its logarithm on the trial
interval, P2:L1815, L1878, L2481 and L3011.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.Hist
open SigmaModel.HistoryRegularIntegral

namespace SigmaModel.HistoryTrialRegular

noncomputable section

private theorem one_in_trial : (1 : ℝ) ∈ trialRange := by
  change (1 / 2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2
  norm_num

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  {C : ℝ} {Q : ℕ} {c₀ cPath : ℝ}
  (d : StepData g.X g.Y g.Y g.TestLabel n) (f : TrialFactors d)

private theorem trial_jets_of_partition (hn : 3 ≤ n) (hg : g.Legal)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath)
    (hD : ∀ θ ∈ trialRange, RuleProperties (d.trial f θ) C Q c₀ cPath ∧
      RuleSmooth (d.trial f θ) C Q)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (t : Tests) (ht : t.Valid)
    (hchart : d.chart = {r | r.1 ∈ chart t.τ})
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (ρ ρ' : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ' < t.τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart t.τ)))
    (hS : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V x => (S V x : Amb n)))
      (ambientChart (chart ρ)))
    (hm : ∀ V ∈ chart ρ, ∀ q, (∀ x, residualChord q (S V) x ≤ 2 * t.σ) →
      q ∈ chart ρ' ∧ ∀ Y, 1 / 2 < ‖g.mean φ q Y‖)
    (hcont : ∀ k : ℕ, ContinuousOn
      (fun p : trialRange × ((g.X ⊕ g.Y) → Amb n) =>
        iteratedFDeriv ℝ k (normalizedExtension ((d.trial f p.1.val).Z ∅ ∘ splitState)) p.2)
      (univ ×ˢ ambientChart (splitState ⁻¹' {r | r.1 ∈ chart t.τ}))) :
    ∀ V ∈ chart ρ, ∀ m (I : Fin m → g.Y) v,
      ContinuousOn (fun θ => jet (g.regularFactor φ t d.b U S ((d.trial f θ).Z ∅))
        V I v) trialRange ∧
      ContinuousOn (fun θ => jet
        (fun V' => -Real.log (g.regularFactor φ t d.b U S ((d.trial f θ).Z ∅) V') / d.b)
        V I v) trialRange := by
  let fZ (θ : trialRange) := (d.trial f θ.1).Z ∅
  have hSmooth := HistoryPartitionSmooth.proof_of HistoryInverseSupport.proof
    HistoryNormalisation.proof
  have hZ (θ : trialRange) : Hist.SmoothOn (fZ θ) {r | r.1 ∈ chart t.τ} := by
    have h := hD θ.1 θ.2
    have hs := ((hSmooth n hn C Q c₀ cPath hC hc₀ hcPath g.coarse hg.1
      g.X g.Y g.TestLabel (d.trial f θ.1) h.1 h.2).1 ∅ MeasurableSet.empty).1
    have he : (d.trial f θ.1).chart = d.chart := rfl
    rw [he, hchart] at hs
    exact hs
  let A : RegularData g n := ⟨φ, t, d.b, U, S, fZ ⟨1, one_in_trial⟩,
    ρ, ρ', ht, hρ', hU, hS, hZ ⟨1, one_in_trial⟩, hm⟩
  have hpos (θ : trialRange) (_ : θ ∈ univ) (V : Config g.Y n) (hV : V ∈ chart A.ρ) :
      0 < g.regularFactor A.φ A.t A.b A.U A.S (fZ θ) V := by
    have h := hD θ.1 θ.2
    have hN := HistoryNormalisation.proof n hn C Q c₀ cPath hC hc₀ hcPath g.coarse hg.1
      g.X g.Y g.TestLabel (d.trial f θ.1) h.1 h.2 ∅ MeasurableSet.empty
    have hp (q : Config g.X n) (hq : q ∈ chart t.τ) (W : Config g.Y n) :
        1 ≤ fZ θ (q, W) := by
      have he : (d.trial f θ.1).chart = d.chart := rfl
      exact ((hN.2.2.2.2.2 (q, W) (he.symm ▸ hchart.symm ▸ hq)).2.1)
    have hb : 0 < d.b := zero_lt_one.trans_le h.1.positive.2.1
    exact (((A.withPartition (fZ θ) (hZ θ)).regular_guards hn hg hφ hb hρ
      (fun q hq W _ => hp q hq W)) V hV).2.1
  have : CompactSpace trialRange := isCompact_iff_compactSpace.mp isCompact_Icc
  intro V hV m I v
  have h := regular_trial_jets A fZ hZ (by omega) isCompact_univ hcont hpos V hV m I v
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr (continuousOn_univ.mp h.1),
    continuousOn_iff_continuous_domRestrict.mpr (continuousOn_univ.mp h.2)⟩

end

end SigmaModel.HistoryTrialRegular

namespace SigmaModel

open HistoryTrialRegular

/-- The trial ratio acts only on attempt factors. The common support and bounds give
joint continuity before integrating over the fine spins, P2:L1878 and L3011. -/
theorem HistoryTrialRegular.proof : HistoryTrialRegular.Stmt := by
  intro n hn φ hφ t ht C Q c₀ cPath hC hc₀ hcPath g hg _ d f hD hF hchart
    U S ρ ρ' hρ _ hρ' hU hS hm
  have hT : HistoryTrial.TrialHyp d f C Q c₀ cPath := ⟨hD, hF⟩
  let e (p : trialRange × ((g.X ⊕ g.Y) → Amb n)) : ℝ × ((g.X ⊕ g.Y) → Amb n) :=
    (p.1.val, p.2)
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hJ (k : ℕ) := trial_partition_joint hT hn hg.1 k
  have hc (k : ℕ) : ContinuousOn
      (fun p : trialRange × ((g.X ⊕ g.Y) → Amb n) =>
        iteratedFDeriv ℝ k (normalizedExtension ((d.trial f p.1.val).Z ∅ ∘ splitState)) p.2)
      (univ ×ˢ ambientChart (splitState ⁻¹' {r | r.1 ∈ chart t.τ})) := by
    have hmaps : MapsTo e (univ ×ˢ ambientChart (splitState ⁻¹' {r | r.1 ∈ chart t.τ}))
        (trialRange ×ˢ HistoryTrial.amb d.chart) := by
      rw [hchart]
      exact fun p hp => ⟨p.1.2, hp.2⟩
    let J (p : ℝ × ((g.X ⊕ g.Y) → Amb n)) :=
      iteratedFDeriv ℝ k (HistoryTrial.lift ((d.trial f p.1).Z ∅)) p.2
    have hj : ContinuousOn J (trialRange ×ˢ HistoryTrial.amb d.chart) := hJ k
    change ContinuousOn (J ∘ e) _
    exact hj.comp he.continuousOn hmaps
  exact trial_jets_of_partition d f hn hg hC hc₀ hcPath hD hφ t ht hchart
    U S ρ ρ' hρ hρ' hU hS hm hc

end SigmaModel
