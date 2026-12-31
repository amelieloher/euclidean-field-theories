module

public import SigmaModel.Proofs.Count.RawTail.Cover
public import SigmaModel.Proofs.Count.RawTail.Frame
public import SigmaModel.Proofs.Count.RawTail.LogInput
public import SigmaModel.Proofs.Exp.LogJoin.Proof

/-! Cover case of CountRuleRawTail, L7062–L7071. -/

public section

open scoped ENNReal

namespace SigmaModel.CountRawTail

private abbrev CoverStep {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : ℝ) (X : StepOn ℂ n G G') : Prop :=
  ∀ A : ℕ, let F := X.coverOut
    let F' := countRawCoverTrunc X A
    CountRemainder.coverNorm X.T' X.M' p (F - F') ≤
      ENNReal.ofReal (1 / ((A : ℝ) + 1)) ∧
    CountRemainder.coverNorm X.T' X.M' p (F' - F) ≤
      ENNReal.ofReal (1 / ((A : ℝ) + 1))

private theorem coverSteps (p : ℝ) (hp : 0 ≤ p)
    (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt) :
    ∀ n Cl, 3 ≤ n → Cl.IsValid →
      Uniformly n Cl fun _ K X₀ => ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
        (X : StepOn ℂ n G G') (δ κ : ℝ), X.toStepData = X₀ →
        X.IsRegular 8 K δ κ true → CoverStep p X := by
  intro n Cl hn hCl
  have h := logEstimate_uniform hn hCl (show 0 ≤ p + 1 by linarith) 8 hS hL hB
    (LogJoinBounds.proof (p + 1) (by linarith))
  refine Uniformly.mono (by omega : 2 ≤ n) h ?_
  intro m K X₀ hN hK h G G' _ _ X δ κ hX hreg A
  obtain ⟨hu, hl, ⟨a, ha⟩, B, hB, N, hN, hv, hsum, hs⟩ :=
    h ℂ G G' X 8 δ κ hX hreg rfl
  exact cover_tail hp N hN hv (fun x Y hY => (hsum x Y hY).trans hB) hs A

private theorem coverPart_smooth {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (u : ℝ) (a : CountRemainder n G) :
    (a.part true).IsSmooth T 7 u := by
  exact ⟨fun _ _ _ _ _ _ _ => ⟨contDiffAt_const, contDiffAt_const⟩,
    fun _ _ _ _ _ _ _ => contDiffAt_const⟩

/-- Cover part of the fixed raw-tail statement. -/
theorem cover_case (p : ℝ) (hp : 32 ≤ p)
    (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt) :
    CountRuleRawTail.At p true := by
  have hp' : 0 ≤ p := (by norm_num : 0 ≤ (32 : ℝ)).trans hp
  have hframe := @frame_of_steps (CoverStep p) (coverSteps p hp' hS hL hB)
  unfold CountRuleRawTail.At
  apply @CountContinuityFrame.map _ _ hframe
  intro n e v hf T V Cl φ L H P D W K C _ _ h
  obtain ⟨hn, hL2, hH, h⟩ := h
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' ε hε
  obtain ⟨hδ, hω⟩ := normalizers_pos (P := P) (D := D) hn hL2 hH j
  obtain ⟨A, hA⟩ := exists_cutoff ε _ hε hω
  refine ⟨A, ?_⟩
  intro i hi s b hb a ha F hF X f g
  have he : s.N - (i + 1) = j - 1 := by change i + j - (i + 1) = j - 1; omega
  have hd : s.δ (i + 1) = stepDelta n L H D (j - 1) := by
    change stepDelta n L H D (s.N - (i + 1)) = _
    rw [he]
  have hw : s.ω (i + 1) = stepW n L H P (j - 1) := by
    change stepW n L H P (s.N - (i + 1)) = _
    rw [he]
  have hδ' : 0 < s.δ (i + 1) := by rw [hd]; exact hδ
  have hω' : 0 < s.ω (i + 1) := by rw [hw]; exact hω
  have hA' : ENNReal.ofReal (1 / ((A : ℝ) + 1)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal (s.ω (i + 1)) := by rwa [hw]
  obtain ⟨hpl, htor⟩ := h j hj G G' U U' w w' hc hl hl' hww hm hm' i hi b hb a ha F hF
  obtain ⟨hbpl, hbpl'⟩ := hpl A
  obtain ⟨hbt, hbt'⟩ := htor A
  refine ⟨hδ', hω', coverPart_smooth _ _ _, coverPart_smooth _ _ _, ?_, ?_⟩
  all_goals
    unfold CountRemainder.atLevel CountRemainder.norm
    simp only [max_le_iff,
      ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ')) ENNReal.ofReal_ne_top,
      ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hω')) ENNReal.ofReal_ne_top]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals first
      | exact hbpl.trans hA'
      | exact hbpl'.trans hA'
      | exact hbt.trans hA'
      | exact hbt'.trans hA'
      | change CountRemainder.smoothNorm Periods.plane _ _ _ _
          ((0 : TermFamily ℂ n Lattice) - 0) ≤ _
        rw [sub_self, smoothNorm_zero]
        exact bot_le
      | change CountRemainder.smoothNorm U' _ _ _ _
          ((0 : TermFamily ℂ n G') - 0) ≤ _
        rw [sub_self, smoothNorm_zero]
        exact bot_le
      | change CountRemainder.coverNorm U' _ _
          ((0 : WeightFamily ℂ n G') - 0) ≤ _
        rw [sub_self, coverNorm_zero]
        exact bot_le

end SigmaModel.CountRawTail
