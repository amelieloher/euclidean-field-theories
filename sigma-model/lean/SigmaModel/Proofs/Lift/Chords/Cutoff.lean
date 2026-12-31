module

public import SigmaModel.Statements.Lift.Chords
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-! LiftChords.Stmt (L3986, L4020, L4058–L4063, L4382).
Continuity and the exact plateaus of the finite squared-chord cutoff. -/

public section

namespace SigmaModel

namespace LiftChordProof

variable (X : TorusChain) {n : ℕ}

theorem fineChord_continuous (b : ℝ) (i : ℕ) (e : EdgeOf (X.Grp i)) :
    Continuous (fun q : Config (X.Grp i) n => X.liftFineChord b i q e) := by
  unfold TorusChain.liftFineChord Periods.diff
  fun_prop

theorem parentChord_continuous (g : StepGrid) (b : ℝ) (i : ℕ) (x : X.Grp i) :
    Continuous (fun p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n =>
      X.liftParentChord g b i p.1 p.2 x) := by
  unfold TorusChain.liftParentChord
  fun_prop

theorem patchChord_continuous (g : StepGrid) (b b' : ℝ) (i : ℕ)
    (S : Finset (X.Grp (i + 1))) (e : EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i + 1)) ⊕ X.Grp i) :
    Continuous (fun p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n =>
      X.liftPatchChords g b b' i S p.1 p.2 e) := by
  classical
  rcases e with e | e | x
  · simp only [TorusChain.liftPatchChords]
    split
    · exact (fineChord_continuous X b i e).comp continuous_fst
    · exact continuous_const
  · simp only [TorusChain.liftPatchChords]
    split
    · exact (fineChord_continuous X b' (i + 1) e).comp continuous_snd
    · exact continuous_const
  · simp only [TorusChain.liftPatchChords]
    split
    · exact parentChord_continuous X g b i x
    · exact continuous_const

end LiftChordProof

open LiftChordProof

theorem LiftChords.proof : LiftChords.Stmt := by
  classical
  intro n X g b b' c i x hb hb'
  dsimp only
  let s := Real.log b
  let S := X.liftBlocks g i x (s ^ 14)
  have hs : 1 ≤ s := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hb)).mpr hb
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨hcont, hrange, hone, hzero, _⟩ := hcut (s ^ 2) ((2 * s) ^ 2)
    (by nlinarith)
  let d := fun (p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n) e =>
    X.liftPatchChords g b b' i S p.1 p.2 e
  have hd e : Continuous (fun p => d p e) := patchChord_continuous X g b b' i S e
  have hnon (p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n) e : 0 ≤ d p e := by
    rcases e with e | e | y <;>
      simp only [d, TorusChain.liftPatchChords] <;>
      split <;> (try simp only [TorusChain.liftFineChord, TorusChain.liftParentChord]) <;>
      positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold TorusChain.liftCutoff
    exact continuous_finsetProd _ (fun e _ => hcont.continuous.comp ((hd e).pow 2))
  · change MeasurableSet {p | ∀ e, d p e ≤ s}
    rw [show {p | ∀ e, d p e ≤ s} = ⋂ e, {p | d p e ≤ s} by ext; simp]
    exact MeasurableSet.iInter (fun e => measurableSet_le (hd e).measurable measurable_const)
  · intro q V
    have hw : 1 ≤ X.liftChordWeight g b b' c i x q V := by
      unfold TorusChain.liftChordWeight
      have h₁ : 0 ≤ ∑ e : EdgeOf (X.Grp i),
          Real.exp (-c * (X.per i).dist x e.1) * X.liftFineChord b i q e :=
        Finset.sum_nonneg (fun _ _ => by unfold TorusChain.liftFineChord; positivity)
      have h₂ : 0 ≤ ∑ e : EdgeOf (X.Grp (i + 1)),
          Real.exp (-c * X.liftParentDist g i x e.1) * X.liftFineChord b' (i + 1) V e :=
        Finset.sum_nonneg (fun _ _ => by unfold TorusChain.liftFineChord; positivity)
      have h₃ : 0 ≤ ∑ y, Real.exp (-c * (X.per i).dist x y) *
          X.liftParentChord g b i q V y :=
        Finset.sum_nonneg (fun _ _ => by unfold TorusChain.liftParentChord; positivity)
      linarith
    refine ⟨le_min hs hw, ?_, ?_, ?_, ?_⟩
    · exact Finset.prod_nonneg (fun e _ => (hrange (d (q, V) e ^ 2)).1)
    · exact Finset.prod_le_one₀ (fun e _ => (hrange (d (q, V) e ^ 2)).1)
        (fun e _ => (hrange (d (q, V) e ^ 2)).2)
    · intro hg
      change ∀ e, d (q, V) e ≤ s at hg
      unfold TorusChain.liftCutoff
      apply Finset.prod_eq_one
      intro e _
      exact hone _ (by nlinarith [hnon (q, V) e, hg e])
    · intro hχ e
      by_contra! he
      have hz := hzero (d (q, V) e ^ 2) (by
        change 2 * s ≤ d (q, V) e at he
        nlinarith [hnon (q, V) e])
      apply hχ
      unfold TorusChain.liftCutoff
      exact Finset.prod_eq_zero (Finset.mem_univ e) hz

end SigmaModel
