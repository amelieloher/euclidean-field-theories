module

public import SigmaModel.Proofs.Hist.ObservationMatch.ReadPatch
public import SigmaModel.Proofs.Hist.ObservationMatch.FiniteSupport
public import SigmaModel.Proofs.Moves.FineMatch.Means

/-!
# State readouts of a pass on matching patches

P2:L1136–1166 and P2:L1769.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l n : ℕ} {m : Match A A' l}
  {P : RulePatchMap g.index id g'.index id m} {U : Finset g.Y} {U' : Finset g'.Y}
  {H : ReadPatch P U U'} (B : ReadBonds H)

/-- Corresponding states restricted to the actual readout sites of a pass. -/
structure ReadPatch.Agree (H : ReadPatch P U U') (r : Config g.X n × Config g.Y n)
    (r' : Config g'.X n × Config g'.Y n) : Prop where
  fine : ∀ x, r.1 x.val = r'.1 (H.fine x).val
  coarse : ∀ Y, r.2 Y.val = r'.2 (H.coarse Y).val

variable {r : Config g.X n × Config g.Y n} {r' : Config g'.X n × Config g'.Y n} (h : H.Agree r r')

include h

theorem ReadPatch.Agree.mean_eq (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : U) :
    g.mean φ r.1 Y.val = g'.mean φ r'.1 (H.coarse Y).val := by
  refine match_mean hg hg' hP hφ ⟨Y.val, H.sets.left _ Y.property⟩ r.1 r'.1 fun x hx => ?_
  have hU : g.index x.val ∈ U := hx ▸ Y.property
  exact h.fine ⟨x.val, hU⟩

theorem ReadPatch.Agree.noise_eq (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : U) :
    g.noiseChord φ r.1 r.2 Y.val = g'.noiseChord φ r'.1 r'.2 (H.coarse Y).val := by
  rw [Grid.noiseChord, Grid.noiseChord, h.mean_eq hg hg' hP hφ Y, h.coarse Y]

theorem ReadBonds.coarseChord_eq (e : LocalCoarseBonds U) :
    chord r.2 e.val = chord r'.2 (B.coarse e).val :=
  chord_of_joins (B.coarse_joins e) (h.coarse ⟨e.val.1, e.property.1⟩)
    (h.coarse ⟨e.val.tip, e.property.2⟩)

theorem ReadBonds.fineChord_eq (e : LocalFineBonds U) :
    chord r.1 e.val = chord r'.1 (B.fine e).val :=
  chord_of_joins (B.fine_joins e) (h.fine ⟨e.val.1, e.property.1⟩)
    (h.fine ⟨e.val.tip, e.property.2⟩)

theorem ReadBonds.inputChord_eq (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (j : LocalInputs U) :
    g.inputChord φ r.1 r.2 j.val = g'.inputChord φ r'.1 r'.2 (B.input j).val := by
  obtain ⟨j, hj⟩ := j
  rcases j with e | Y
  · let e₀ : LocalFineBonds U := ⟨e, hj _ (Finset.mem_insert_self _ _),
      hj _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rw [B.input_fine e₀ hj]
    exact B.fineChord_eq h e₀
  · let Y₀ : U := ⟨Y, hj _ (Finset.mem_singleton_self _)⟩
    rw [B.input_noise Y₀ hj]
    exact h.noise_eq hg hg' hP hφ Y₀

omit h

theorem ReadBonds.coarseBond_match (e : LocalCoarseBonds U) :
    BondMatch m.equiv e.val (B.coarse e).val :=
  ⟨H.sets.left _ e.property.1, H.sets.left _ e.property.2, B.coarse_joins e⟩

theorem ReadBonds.input_match (j : LocalInputs U) :
    LabelMatch m.equiv P.fine (.inl j.val) (.inl (B.input j).val) := by
  obtain ⟨j, hj⟩ := j
  rcases j with e | Y
  · let e₀ : LocalFineBonds U := ⟨e, hj _ (Finset.mem_insert_self _ _),
      hj _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rw [B.input_fine e₀ hj]
    exact .fineInput ⟨H.sets.left _ e₀.property.1, H.sets.left _ e₀.property.2, B.fine_joins e₀⟩
  · let Y₀ : U := ⟨Y, hj _ (Finset.mem_singleton_self _)⟩
    rw [B.input_noise Y₀ hj]
    exact .noiseInput ⟨H.sets.left _ Y₀.property, rfl⟩

theorem passGuard_eq {j : g.TestLabel} {j' : g'.TestLabel} {radius : ℕ}
    {H : ReadPatch P (g.guardPatch radius j) (g'.guardPatch radius j')}
    (B : ReadBonds H) (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (h : H.Agree r r') :
    g.passGuard φ cτ cm radius j r.1 r.2 = g'.passGuard φ cτ cm radius j' r'.1 r'.2 := by
  classical
  unfold Grid.passGuard
  congr 1
  · rw [prod_supported (fun e : Bond g.coarse =>
          e.1 ∈ g.guardPatch radius j ∧ e.tip ∈ g.guardPatch radius j),
      prod_supported (fun e : Bond g'.coarse =>
          e.1 ∈ g'.guardPatch radius j' ∧ e.tip ∈ g'.guardPatch radius j'),
      ← Equiv.prod_comp B.coarse]
    · refine Finset.prod_congr rfl fun e _ => ?_
      simp only [ite_eq_left e.property, ite_eq_left (B.coarse e).property,
        B.coarseChord_eq h]
    all_goals exact fun e he => ite_eq_right he
  · rw [← Finset.prod_coe_sort (s := g.guardPatch radius j),
      ← Finset.prod_coe_sort (s := g'.guardPatch radius j'), ← Equiv.prod_comp H.coarse]
    exact Finset.prod_congr rfl fun Y _ => by rw [h.mean_eq hg hg' hP hφ Y]

end SigmaModel.HistoryObservationMatch
