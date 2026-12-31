module

public import SigmaModel.Proofs.Hist.JetLocalisation.EnergyDecay
public import SigmaModel.Proofs.Hist.Insertion.Jets
import all SigmaModel.Proofs.Hist.Insertion.Jets

/-!
# Exponent jets used by the short test

Decay and agreement of energy derivatives, P2:L2260–2263 and P2:L2278.
The exponent jet identity comes from this repository's `Proofs/Hist/Insertion/Jets.lean`.
-/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness
open scoped Topology

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

theorem exponent_jet_agreement {C c₀ cPath α : ℝ} {P sStar s : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hi : Incoming d C P α sStar) (γ γ' : d.Collection) {r r' : State X Y n}
    (hr : r ∈ d.chart) (hr' : r' ∈ d.chart)
    (hu : Collection.undo γ r ∈ d.chart) (hu' : Collection.undo γ' r' ∈ d.chart)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    {N : ℕ} (hN : ∀ i, ((moves d γ).filter (keep d (d.blockOf (I i)))).length ≤ N)
    (hfilter : ∀ i, (moves d γ).filter (keep d (d.blockOf (I i))) =
      (moves d γ').filter (keep d (d.blockOf (I i))))
    (ha : d.Agree (Compact.neighbourhood (jetSites d I Finset.univ) (2 * s)) r r')
    (hau : d.Agree (Compact.neighbourhood (jetSites d I Finset.univ) (2 * s))
      (Collection.undo γ r) (Collection.undo γ' r')) :
    |jointJet (fun r => d.exponent r γ) r I v - jointJet (fun r => d.exponent r γ') r' I v| ≤
      2 * chainConst C * d.b ^ (P + 1) * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * s) := by
  have hb := zero_le_one.trans hd.positive.2.1
  have ha0 : d.Agree (jetSites d I Finset.univ) r r' := by
    intro z hz
    exact ha z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hz, by simp [siteDist]⟩)
  have h := undone_jet_agreement hd hs hi (moves d γ) (moves d γ')
    (by rwa [undo_eq] at hu) (by rwa [undo_eq] at hu') I v hI hv hN ha0 hfilter
    (by rwa [undo_eq, undo_eq] at hau)
  have h' : |jointJet d.energy r I v - jointJet d.energy r' I v| ≤
      chainConst C * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * s) :=
    undone_jet_agreement hd hs hi [] [] hr hr' I v hI hv
      (fun _ => Nat.zero_le _) ha0 (fun _ => rfl) ha
  rw [exponent_jet hd hs hr γ hu, exponent_jet hd hs hr' γ' hu', ← mul_sub,
    sub_sub_sub_comm, abs_mul, abs_neg, abs_of_nonneg hb]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h h')) hb).trans ?_
  rw [pow_succ]
  ring_nf
  rfl

theorem exponent_jet_decay {C c₀ cPath α : ℝ} {P sStar : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hi : Incoming d C P α sStar) (γ : d.Collection) {r : State X Y n}
    (hr : r ∈ d.chart) (hu : Collection.undo γ r ∈ d.chart)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    {N : ℕ} (hN : ∀ i, ((moves d γ).filter (keep d (d.blockOf (I i)))).length ≤ N) :
    |jointJet (fun r => d.exponent r γ) r I v| ≤
      2 * chainConst C * d.b ^ (P + 1) * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * diameter (d.blockOf ∘ I)) := by
  have hb := zero_le_one.trans hd.positive.2.1
  have h := undone_jet_decay hd hs hi (moves d γ) (by rwa [undo_eq] at hu) I v hI hv hN
  have h' : |jointJet d.energy r I v| ≤
      chainConst C * d.b ^ P * HistoryInsertionSmallness.growth C ^ (9 * N) *
        Real.exp (-α * diameter (d.blockOf ∘ I)) :=
    undone_jet_decay hd hs hi [] hr I v hI hv (fun _ => Nat.zero_le _)
  rw [exponent_jet hd hs hr γ hu, abs_mul, abs_neg, abs_of_nonneg hb]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h h')) hb).trans ?_
  rw [pow_succ]
  ring_nf
  rfl

end SigmaModel.HistoryJetLocalisation

