module

public import SigmaModel.Defs.Hist.Weights
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Jets for a history state without observations (P2:L2459–2463)

With no observation coordinates, a joint jet is the spin jet on the fine chart.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.CompactLocalCentres Filter
open scoped Topology

namespace SigmaModel.TerminalHistoryInput

variable {X : Type} [Fintype X] [DecidableEq X] {n m : ℕ}

/-- Forget the empty observation coordinates in a joint jet, using its local energy formula. -/
theorem jointJet_empty_eq {D : Set (Config X n)} {U : Config X n → ℝ}
    {E : State X Empty n → ℝ} (hD : IsOpen D)
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart D))
    (hE : ∀ r : State X Empty n, r.1 ∈ D → E r = U r.1)
    {r : State X Empty n} (hr : r.1 ∈ D) (I : Fin m → X) (v : Fin m → Amb n) :
    jointJet E r (Sum.inl ∘ I) v = jet U r.1 I v := by
  let D' : Set (Config (X ⊕ Empty) n) := {q | q ∘ Sum.inl ∈ D}
  have hD' : IsOpen D' := hD.preimage (continuous_pi fun x => continuous_apply (Sum.inl x))
  have hr' : joinState r ∈ D' := hr
  let w₀ : X ⊕ Empty → Amb n := fun z => joinState r z
  have hnear : normalizedExtension (E ∘ splitState) =ᶠ[𝓝 w₀]
      normalizedExtension (fun q => U (q ∘ Sum.inl)) := by
    filter_upwards [(isOpen_ambientChart D' hD').mem_nhds (ambientChart_coe D' _ hr')] with w hw
    obtain ⟨hn, hw⟩ := hw
    rw [normalizedExtension, dite_eq_left hn, normalizedExtension, dite_eq_left hn]
    exact hE _ hw
  have he : jet (E ∘ splitState) (joinState r) (Sum.inl ∘ I) v =
      jet (fun q => U (q ∘ Sum.inl)) (joinState r) (Sum.inl ∘ I) v := by
    unfold jet
    rw [(hnear.iteratedFDeriv ℝ m).eq_of_nhds]
  rw [jointJet, he, jet_pullback Sum.inl U D hD hU (joinState r) hr']
  have hsingle : Fintype.piFinset (fun j => Finset.univ.filter
      (fun x : X => Sum.inl (β := Empty) x = (Sum.inl ∘ I) j)) = {I} := by
    ext J
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Sum.inl.injEq, Finset.mem_singleton]
    exact ⟨funext, fun h j => congrFun h j⟩
  rw [hsingle, Finset.sum_singleton]
  rfl

end SigmaModel.TerminalHistoryInput
