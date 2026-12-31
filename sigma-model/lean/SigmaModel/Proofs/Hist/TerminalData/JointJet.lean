module

public import SigmaModel.Defs.Hist.Weights
public import SigmaModel.Proofs.Moves.RatioJets.Smooth

/-!
# Jets of a function of a state from `smoothBound` (P2:L1510–1512, L1760)

General lemmas, used for `HistoryTerminalData`: a `smoothBound` of the function read on the
joint configuration bounds its `jointJet`, and at fixed volume gives every further order.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.Hist

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}
  {f : State X Y n → ℝ}

/-- A jet in unit directions is bounded by the norm bound on the unit configurations. -/
theorem abs_jointJet_le_of_smoothBound {k m : ℕ} {C : ℝ} (h : smoothBound (f ∘ splitState) k C)
    (hm : m ≤ k) (r : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) : |jointJet f r I v| ≤ C := by
  have hb := h.2 (joinState r) m hm
  have hC : 0 ≤ C := (norm_nonneg _).trans hb
  unfold jointJet jet
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul hb (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC).trans_eq (mul_one C)
  rw [Pi.norm_single]
  exact hv i

/-- At fixed volume one `smoothBound` gives bounds for the jets of every order. -/
theorem exists_jointJet_bound_of_smoothBound {k : ℕ} {C : ℝ}
    (h : smoothBound (f ∘ splitState) k C) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (r : State X Y n),
      (∀ i, ‖v i‖ ≤ 1) → |jointJet f r I v| ≤ K := by
  obtain ⟨D, hD⟩ := (CompactPassRatioJets.family_of_const (fun _ => f ∘ splitState)
    (f ∘ splitState) h fun _ _ => rfl).1 m
  have h1 : smoothBound (f ∘ splitState) m D := hD 1 ⟨by norm_num, by norm_num⟩
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun I v r hv => ?_⟩
  exact (abs_jointJet_le_of_smoothBound h1 le_rfl r I v hv).trans (le_max_left _ _)

end SigmaModel.Hist
