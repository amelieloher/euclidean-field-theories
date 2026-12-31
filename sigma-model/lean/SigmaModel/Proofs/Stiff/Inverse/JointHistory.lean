module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Stiff.Interpolation.History

/-!
# ConditionalInverse: logarithm of the history factor in the joint ambient variables
P2:L2489, P2:L2538 and P2:L2559–2562.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff Filter
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The joint ambient history function, before composing the spin readout. -/
@[expose] def jointHistoryLog (D : ConditionalData g d)
    (q : g.X ⊕ g.Y → Amb (d+1)) : ℝ :=
  normalizedExtension ((fun r => Real.log (D.Z r)) ∘ splitState) q

/-- The joint history factor is smooth at every unit field in its chart. -/
theorem jointHistoryLog_smooth {D : ConditionalData g d} {C c a : ℝ}
    (hD : D.HistoryControl C c a) (r : Config g.X (d+1) × Config g.Y (d+1))
    (hr : r ∈ D.HistoryDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jointHistoryLog D) (fun i => (joinState r i : Amb (d+1))) := by
  let A : Set (Config (g.X ⊕ g.Y) (d+1)) := splitState ⁻¹' D.HistoryDomain
  have ho : IsOpen A :=
    (((continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
      (continuous_pi fun y => continuous_apply (Sum.inr y))).isOpen_preimage _
        ((CompactLocalCentres.isOpen_chart _).prod (CompactLocalCentres.isOpen_chart _)))
  have hZ : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (D.Z ∘ splitState)) (ambientChart A) :=
    hD.2.1
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (jointHistoryLog D) (ambientChart A) := by
    refine (hZ.log fun q hq => ?_).congr fun q hq => ?_
    · obtain ⟨hn, hq⟩ := hq
      unfold normalizedExtension
      rw [dite_eq_left hn]
      exact (hD.2.2.1 _ hq).ne'
    · obtain ⟨hn, _⟩ := hq
      unfold jointHistoryLog normalizedExtension
      rw [dite_eq_left hn, dite_eq_left hn]
      rfl
  have hr' : joinState r ∈ A := hr
  exact h.contDiffAt ((CompactLocalCentres.isOpen_ambientChart A ho).mem_nhds
    (CompactLocalCentres.ambientChart_coe A (joinState r) hr'))

/-- The log history function in split ambient variables is the same joint function. -/
theorem historyLog_split (D : ConditionalData g d) (q : g.X → Amb (d+1))
    (V : g.Y → Amb (d+1)) (hq : ∀ x, q x ≠ 0) (hV : ∀ y, V y ≠ 0) :
    normalizedExtension (fun V' => Real.log (normalizedExtension (fun q' => D.Z (q',V')) q)) V =
      jointHistoryLog D (Sum.elim q V) := by
  have hn : ∀ i : g.X ⊕ g.Y, Sum.elim q V i ≠ 0 := Sum.rec hq hV
  unfold jointHistoryLog normalizedExtension
  simp only [dite_eq_left hV, dite_eq_left hq, dite_eq_left hn]
  rfl

/-- The hypothesis on the history logarithm in ambient site directions. -/
theorem jointHistoryLog_jet {D : ConditionalData g d} {C c a : ℝ}
    (hD : D.HistoryControl C c a) {r : Config g.X (d+1) × Config g.Y (d+1)}
    (hr : r ∈ D.HistoryDomain) {m : ℕ} (I : Fin m → g.X ⊕ g.Y)
    (v : Fin m → Amb (d+1)) (hI : Hist.admissibleJet I) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |iteratedFDeriv ℝ m (jointHistoryLog D) (fun i => (joinState r i : Amb (d+1)))
        (fun j => Pi.single (I j) (v j))| ≤
      C * Real.exp (-c * D.b - a * diameter (blockLabel g ∘ I)) :=
  (hD.2.2.2.2 r hr m I v hI hv).1

end

end SigmaModel.ConditionalInverse
