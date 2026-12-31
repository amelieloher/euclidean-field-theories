module

public import SigmaModel.Proofs.Moves.ObservationSelectors.SelectorMatch
public import SigmaModel.Proofs.Moves.ObservationSelectors.FlowMatch

/-!
# Reference symmetries of CompactObservationSelectors
P2:L1726–1738, L1769.

The coarse coordinate permutation and its fine lift permute the two classes
of candidate indices. Zonal averages and the spin flow use those same coordinates.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {n : ℕ} {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y}

/-- The rule match of a single candidate supplies its mark match in a mixture. -/
theorem marksAgree_of_rulesAgree {s : ℕ} {m : Match A A' s}
    {P : RulePatchMap g.index id g'.index id m}
    {F : MoveRule g.X g.Y g.Y g.index id n} {F' : MoveRule g'.X g'.Y g'.Y g'.index id n}
    {paths : Bool} (h : P.rulesAgree F F' paths) : MarksAgree P F F' paths := by
  obtain ⟨_, _, _, _, e, he, hk, h⟩ := h
  exact ⟨e, he, hk, fun r r' hr => (h r r' hr).2⟩

variable {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X}

/-- A reference-grid symmetry permutes the fine centres and the observation centres. -/
@[expose] def indexSymmetry (hg : g.Legal) (h0 : g.remainder = 0) (hs : g.Symmetry σ f)
    (ρ : ℕ) : Index A ρ ≃ Index (A.map σ.toEmbedding) ρ :=
  ((Equiv.refl Bool).prodCongr (f.subtypeEquiv fun x => by
    rw [grid_symmetry_index hg h0 hs]
    exact (symmetry_nbhd (grid_symmetry_block hs)).symm)).sumCongr
    (σ.subtypeEquiv fun x => (symmetry_nbhd (grid_symmetry_block hs)).symm)

theorem indexed_mixture_symmetry (hg : g.Legal) (h0 : g.remainder = 0) (hs : g.Symmetry σ f)
    (ρ ρmove ρread : ℕ)
    (F : Index A ρ → MoveRule g.X g.Y g.Y g.index id n)
    (F' : Index (A.map σ.toEmbedding) ρ → MoveRule g.X g.Y g.Y g.index id n)
    (c c' : g.Y) (hb : ∀ i, BorelSpace (F i).Mark) (hb' : ∀ i, BorelSpace (F' i).Mark)
    (h : ∀ i, MarksConj (fun r => (r.1 ∘ f.symm, r.2 ∘ σ.symm)) true
      (F i) (F' (indexSymmetry hg h0 hs ρ i))) :
    RuleCarried σ f σ true
      (mixture F c (neighbourhood A ρmove) (neighbourhood A ρread))
      (mixture F' c' (neighbourhood (A.map σ.toEmbedding) ρmove)
        (neighbourhood (A.map σ.toEmbedding) ρread)) := by
  have hσ := grid_symmetry_block hs
  obtain ⟨e, he, hk, hconj⟩ := marksConj_mixture (centre := c) (centre' := c')
    (moving := neighbourhood A ρmove) (patch := neighbourhood A ρread)
    (moving' := neighbourhood (A.map σ.toEmbedding) ρmove)
    (patch' := neighbourhood (A.map σ.toEmbedding) ρread) hb hb'
    (indexSymmetry hg h0 hs ρ) h
  exact ⟨symmetry_nbhd_map hσ A ρread, symmetry_nbhd_map hσ A ρmove,
    e, he, hk, fun r => ⟨rfl, hconj r⟩⟩

/-- The weight, maps and paths of a transported spin candidate commute with a symmetry. -/
theorem flowCandidate_marksConj {M : MeanTransport n} {φ : ℝ → ℝ} {hn : 3 ≤ n}
    (hQ : ∀ Y x, g.Q φ (σ Y) (f x) = g.Q φ Y x)
    {η η' : g.X → ℝ} (hη : ∀ x, η' (f x) = η x) (t₀ : ℝ)
    (w w' : State g n × Sph n → ℝ)
    (hw : ∀ (r : State g n) z, w' ((r.1 ∘ f.symm, r.2 ∘ σ.symm), z) = w (r, z))
    (c c' : g.Y) (moving patch moving' patch' : Finset g.Y) :
    MarksConj (fun r => (r.1 ∘ f.symm, r.2 ∘ σ.symm)) true
      (flowCandidate M φ hn η t₀ w c moving patch)
      (flowCandidate M φ hn η' t₀ w' c' moving' patch') := by
  refine ⟨Homeomorph.refl (Sph n), MeasurePreserving.id _, fun _ => rfl, ?_⟩
  intro r (z : Sph n)
  refine ⟨hw r z, observedFlow_conj hQ hη z t₀ r, ?_⟩
  intro _ t _ _
  exact observedFlow_conj hQ hη z (t₀ * t) r

end
end SigmaModel.CompactObservationSelectors
