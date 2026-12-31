module

public import SigmaModel.Proofs.Hist.ObservationMatch.RawPass
public import SigmaModel.Proofs.Hist.ObservationMatch.Centres

/-!
# Equality of the extended prescribed observation passes

P2:L1136–1166 and P2:L1769.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPass SigmaModel.Hist

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l n : ℕ} {m : Match A A' l}
  {P : RulePatchMap g.index id g'.index id m}
  {r : State g.X g.Y n} {r' : State g'.X g'.Y n}
  {S : Config g.Y n → Config g.X n} {S' : Config g'.Y n → Config g'.X n}

/-- The coarse periods and match radius needed for the literal pass readouts. -/
structure PassMargins (p : AllocationParams) (g g' : Grid) (l s₀ : ℕ) : Prop where
  rows : g.L ≤ l / 2
  scan : l / 2 + 4 * (p.radius + 1) ≤ l
  centres : l / 2 + (s₀ + 2 * p.j₀) ≤ l
  sourcePeriod : 2 * (s₀ + 2 * p.j₀) + 2 ≤ g.coarse
  targetPeriod : 2 * (s₀ + 2 * p.j₀) + 2 ≤ g'.coarse
  sourceCutoff : 2 * (p.tests.rcut + 1) ≤ g.coarse
  targetCutoff : 2 * (p.tests.rcut + 1) ≤ g'.coarse

/-- Compare the extended passes for all agreeing states on the readout stencil. -/
theorem literalPass_eq (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hR : 3 ≤ g.fine) (hR' : 3 ≤ g'.fine) (hL : g.L = g'.L) (hP : P.GridOffsets)
    (hφ : IsBump p.bump) (hτ : 0 < p.tests.τ)
    (hS : g.LocalCentres p.tests.τ p.j₀ S) (hS' : g'.LocalCentres p.tests.τ p.j₀ S')
    {s₀ : ℕ} (hs : PassMargins p g g' l s₀)
    (hc : ∀ V ∈ chart (4 * p.tests.τ), ∀ V' ∈ chart (4 * p.tests.τ),
      ∀ x x' s, s₀ ≤ s → ∀ a : Match ({g.index x} : Finset g.Y) ({g'.index x'} : Finset g'.Y) s,
        a.sameGrid = m.sameGrid → g.MatchedSites g' x x' s a → a.agree V V' →
        S V x = S' V' x')
    (cτ : PassProfile (p.tests.τ / 4) (p.tests.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) {j : g.TestLabel} {j' : g'.TestLabel}
    (hj : LabelMatch m.equiv P.fine j j')
    (hin : g.guardPatch p.radius j ⊆ neighbourhood A (l / 2))
    {H : ReadPatch P (g.guardPatch p.radius j) (g'.guardPatch p.radius j')}
    (h : H.Agree r r') :
    (p.alloc g).extendedPass p.bump p.tests cτ cm p.radius b θ S j r.1 r.2 =
      (p.alloc g').extendedPass p.bump p.tests cτ cm p.radius b θ S' j' r'.1 r'.2 := by
  obtain ⟨B⟩ := H.bonds hg hg' hP hR hR'
  have hguard := passGuard_eq B hg hg' hP hφ cτ cm h
  unfold Allocation.extendedPass
  rw [← hguard]
  by_cases hz : g.passGuard p.bump cτ cm p.radius j r.1 r.2 = 0
  · simp only [extendPass, hz, zero_mul]
  have hz' : g'.passGuard p.bump cτ cm p.radius j' r'.1 r'.2 ≠ 0 := by rwa [← hguard]
  have hshort := (guard_nonzero cτ cm p.radius j r.1 r.2 hz).1
  have hshort' := (guard_nonzero cτ cm p.radius j' r'.1 r'.2 hz').1
  have he := hj.ends P.fine_block
  have hr : p.j₀ ≤ p.radius := by unfold AllocationParams.radius passRadius; omega
  have centre_on_ends (x : {x : g.X // g.index x ∈ g.guardPatch p.radius j})
      (hx : g.index x.val ∈ g.testEnds j) : S r.2 x.val = S' r'.2 (H.fine x).val := by
    let w : {x : g.X // g.index x ∈ neighbourhood A l} := ⟨x.val, H.sets.left _ x.property⟩
    have hx' : g'.index (P.fine w).val ∈ g'.testEnds j' := by
      rw [P.fine_block]
      exact (he.mem _).mp hx
    have hball {k : Grid} (a : k.TestLabel) {Y : k.Y} (hY : Y ∈ k.testEnds a)
        {Z : k.Y} (hZ : Z ∈ ball Y p.j₀) : Z ∈ k.guardPatch p.radius a := by
      refine Finset.mem_biUnion.mpr ⟨Y, hY, ?_⟩
      rw [mem_ball_iff] at hZ ⊢
      exact hZ.trans hr
    exact centre_eq hτ hg hg' hL hP hs.rows hs.centres (by omega) (by omega)
      hs.sourcePeriod hs.targetPeriod hS hS' hc w (hin x.property) r.2 r'.2
      (fun e h₁ h₂ => hshort e (hball j hx h₁) (hball j hx h₂))
      (fun e h₁ h₂ => hshort' e (hball j' hx' h₁) (hball j' hx' h₂))
      (fun Y hY => h.coarse ⟨Y.val, hball j hx hY⟩)
  rw [rawPass_eq p hg hg' hR' hL hP hφ hs.sourceCutoff hs.targetCutoff b θ hj B h centre_on_ends]

end SigmaModel.HistoryObservationMatch
