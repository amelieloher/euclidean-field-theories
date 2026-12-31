module

public import SigmaModel.Proofs.Count.RawTail.Smooth
public import SigmaModel.Proofs.Count.RawTail.Frame
public import SigmaModel.Proofs.Count.RawTail.LogInput
public import SigmaModel.Proofs.Exp.LogTuples.Proof
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Smooth case of CountRuleRawTail, L7062–L7071. -/

public section

open scoped ENNReal

namespace SigmaModel.CountRawTail

private abbrev SmoothStep {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : ℝ) (X : StepOn ℂ n G G') : Prop :=
  ∀ A : ℕ, let F := X.smoothOut
    let F' := countRawSmoothTrunc X A
    (∀ o P E q, (∀ f ∈ E, ‖X.T'.diff q f‖ < 4 * X.u') →
      ∀ k (D : Fin k → G' → Skew n),
      ContDiffAt ℝ 7 (fun z => F o P E (rotateSpins D z q)) 0 ∧
      ContDiffAt ℝ 7 (fun z => F' o P E (rotateSpins D z q)) 0) ∧
    CountRemainder.smoothNorm X.T' 7 X.M' X.u' p (F - F') ≤
      ENNReal.ofReal (1 / ((A : ℝ) + 1)) ∧
    CountRemainder.smoothNorm X.T' 7 X.M' X.u' p (F' - F) ≤
      ENNReal.ofReal (1 / ((A : ℝ) + 1))

private theorem smoothSteps (p : ℝ) (hp : 0 ≤ p)
    (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt) :
    ∀ n Cl, 3 ≤ n → Cl.IsValid →
      Uniformly n Cl fun _ K X₀ => ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
        (X : StepOn ℂ n G G') (δ κ : ℝ), X.toStepData = X₀ →
        X.IsRegular 8 K δ κ true → SmoothStep p X := by
  intro n Cl hn hCl
  have h := logEstimate_uniform hn hCl (show 0 ≤ p + 1 by linarith) 8 hS hL hB
    (LogTupleBounds.proof (p + 1) (by linarith))
  refine Uniformly.mono (by omega : 2 ≤ n) h ?_
  intro m K X₀ hN hK h G G' _ _ X δ κ hX hreg A
  obtain ⟨hu, hl, ⟨a, ha⟩, B, hB, W, hw, hj, hsum, hs, _⟩ :=
    h ℂ G G' X 8 δ κ hX hreg rfl
  have ha' : X.selections.HasBounds X.T' X.u' 7 X.M' K X.big m a :=
    ⟨ha.nonneg, ha.conn, fun C hC V hV k D => (ha.smooth C hC V hV k D).of_le (by norm_num),
      fun C hC o ho => Tools.jetLe_mono_order (ha.jet C hC o ho) (by omega) hu.le, ha.value⟩
  exact smooth_tail hp hu hl ha' W hw (fun sel o P E c =>
    Tools.jetLe_mono_order (hj sel o P E c) (by omega) hu.le)
    (fun o Y => (hsum o Y).trans hB) hs A

/-- Smooth part of the fixed raw-tail statement. -/
theorem smooth_case (p : ℝ) (hp : 32 ≤ p)
    (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt) :
    CountRuleRawTail.At p false := by
  have hp' : 0 ≤ p := (by norm_num : 0 ≤ (32 : ℝ)).trans hp
  have hframe := @frame_of_steps (SmoothStep p) (smoothSteps p hp' hS hL hB)
  unfold CountRuleRawTail.At
  apply @CountContinuityFrame.map _ _ hframe
  intro n e v hf T V Cl φ L H P D W K C _ _ h
  obtain ⟨hn, hL2, hH, h⟩ := h
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' ε hε
  obtain ⟨hδ, hω⟩ := normalizers_pos (P := P) (D := D) hn hL2 hH j
  obtain ⟨A, hA⟩ := exists_cutoff ε _ hε hδ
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
      ENNReal.ofReal ε * ENNReal.ofReal (s.δ (i + 1)) := by rwa [hd]
  obtain ⟨hpl, htor⟩ := h j hj G G' U U' w w' hc hl hl' hww hm hm' i hi b hb a ha F hF
  obtain ⟨hspl, hbpl, hbpl'⟩ := hpl A
  obtain ⟨hstor, hbt, hbt'⟩ := htor A
  refine ⟨hδ', hω', ?_, ?_, ?_, ?_⟩
  · exact ⟨fun o P E q hq m B => ⟨contDiffAt_const, (hstor o P E q hq m B).1⟩,
      fun o P E q hq m B => (hspl o P E q hq m B).1⟩
  · exact ⟨fun o P E q hq m B => ⟨contDiffAt_const, (hstor o P E q hq m B).2⟩,
      fun o P E q hq m B => (hspl o P E q hq m B).2⟩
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
      | change CountRemainder.smoothNorm U' _ _ _ _
          ((0 : TermFamily ℂ n G') - 0) ≤ _
        rw [sub_self, smoothNorm_zero]
        exact bot_le
      | change CountRemainder.coverNorm Periods.plane _ _
          ((0 : WeightFamily ℂ n Lattice) - 0) ≤ _
        rw [sub_self, coverNorm_zero]
        exact bot_le
      | change CountRemainder.coverNorm U' _ _
          ((0 : WeightFamily ℂ n G') - 0) ≤ _
        rw [sub_self, coverNorm_zero]
        exact bot_le

end SigmaModel.CountRawTail
