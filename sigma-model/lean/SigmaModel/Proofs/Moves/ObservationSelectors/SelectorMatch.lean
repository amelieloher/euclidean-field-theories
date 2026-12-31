module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Mixture
public import SigmaModel.Proofs.Ends.Observation

/-!
# Correspondence of the observation candidate indices
P2:L1708, L1769.

Candidates are indexed by a spin-flow type and a fine centre, or by an observation.
The neighbourhood of the pass patch determines the index set.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {n : ℕ} {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y}

abbrev FineCentres (A : Finset g.Y) (ρ : ℕ) :=
  {x : g.X // g.index x ∈ neighbourhood A ρ}

abbrev Index (A : Finset g.Y) (ρ : ℕ) := (Bool × FineCentres A ρ) ⊕ neighbourhood A ρ

/-- One spin family and one noise family determine the candidates of a label. -/
@[expose] def indexedRules (F : Bool → g.X → MoveRule g.X g.Y g.Y g.index id n)
    (N : g.Y → MoveRule g.X g.Y g.Y g.index id n) {ρ : ℕ} :
    Index A ρ → MoveRule g.X g.Y g.Y g.index id n
  | .inl (h, x) => F h x.val
  | .inr Y => N Y.val

theorem index_nonempty (hc : A.Nonempty) (ρ : ℕ) : Nonempty (Index A ρ) := by
  obtain ⟨Y, hY⟩ := hc
  exact ⟨Sum.inr ⟨Y, mem_nbhd.mpr ⟨Y, hY, by simp [siteDist]⟩⟩⟩

theorem card_index_le (hg : g.Legal) {c : g.Y} {k₀ : ℕ} (hA : A ⊆ ball c k₀) (ρ : ℕ) :
    Fintype.card (Index A ρ) ≤ (2 * (g.L + 1) ^ 2 + 1) * (2 * (2 * k₀ + ρ) + 1) ^ 2 := by
  have h := observedIndex_card hg hA ρ 0
  simpa only [ObservedIndex, Index, FineCentres, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, one_mul, zero_add] using h

/-- The fine centres over a smaller matched neighbourhood correspond. -/
@[expose] def fineCentresMatch {s : ℕ} {m : Match A A' s}
    (P : RulePatchMap g.index id g'.index id m) {ρ : ℕ} (hρ : ρ ≤ s) :
    FineCentres A ρ ≃ FineCentres A' ρ where
  toFun x := ⟨(P.fine ⟨x.val, nbhd_mono hρ x.2⟩).val, by
    rw [P.fine_block]
    exact match_nbhd m hρ _ x.2⟩
  invFun x := ⟨(P.fine.symm ⟨x.val, nbhd_mono hρ x.2⟩).val, by
    have h := P.fine_block (P.fine.symm ⟨x.val, nbhd_mono hρ x.2⟩)
    rw [Equiv.apply_symm_apply] at h
    refine (match_nbhd_iff m hρ ⟨_, (P.fine.symm ⟨x.val, nbhd_mono hρ x.2⟩).2⟩).mpr ?_
    exact h ▸ x.2⟩
  left_inv x := by simp
  right_inv x := by simp

/-- The matched fine and observation centres give a bijection of the candidate indices. -/
@[expose] def indexMatch {s : ℕ} {m : Match A A' s}
    (P : RulePatchMap g.index id g'.index id m) {ρ : ℕ} (hρ : ρ ≤ s) :
    Index A ρ ≃ Index A' ρ :=
  ((Equiv.refl Bool).prodCongr (fineCentresMatch P hρ)).sumCongr (matchSites m hρ)

theorem indexMatch_spin {s : ℕ} {m : Match A A' s}
    (P : RulePatchMap g.index id g'.index id m) {ρ : ℕ} (hρ : ρ ≤ s)
    (high : Bool) (x : FineCentres A ρ) :
    indexMatch P hρ (.inl (high, x)) =
      .inl (high, ⟨(P.fine ⟨x.val, nbhd_mono hρ x.2⟩).val, by
        rw [P.fine_block]
        exact match_nbhd m hρ _ x.2⟩) := rfl

theorem indexMatch_noise {s : ℕ} {m : Match A A' s}
    (P : RulePatchMap g.index id g'.index id m) {ρ : ℕ} (hρ : ρ ≤ s)
    (Y : neighbourhood A ρ) :
    indexMatch P hρ (.inr Y) = .inr (matchSites m hρ Y) := rfl

/-- Patch correspondence of the shared mixture, using the canonical candidate indexing. -/
theorem indexed_mixture_match {s : ℕ} {m : Match A A' s}
    (P : RulePatchMap g.index id g'.index id m)
    {ρ ρmove ρread : ℕ} (hρ : ρ ≤ s) (hm : ρmove ≤ s) (hr : ρread ≤ s)
    (c : Index A ρ → MoveRule g.X g.Y g.Y g.index id n)
    (c' : Index A' ρ → MoveRule g'.X g'.Y g'.Y g'.index id n)
    (centre : g.Y) (centre' : g'.Y)
    (hb : ∀ i, BorelSpace (c i).Mark) (hb' : ∀ i, BorelSpace (c' i).Mark)
    (h : ∀ i, MarksAgree P (c i) (c' (indexMatch P hρ i)) true) :
    P.rulesAgree (mixture c centre (neighbourhood A ρmove) (neighbourhood A ρread))
      (mixture c' centre' (neighbourhood A' ρmove) (neighbourhood A' ρread)) true :=
  rulesAgree_mixture (nbhd_mono hr) (nbhd_mono hr)
    (match_nbhd_iff m hr) (match_nbhd_iff m hm) hb hb' (indexMatch P hρ) h

end
end SigmaModel.CompactObservationSelectors
