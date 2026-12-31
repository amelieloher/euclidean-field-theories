module

public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Statements.Hist.Prefix

/-!
# Assembly of p.del.removal (P2:L3700–3727)
The prefix order is that of l.hist.prefix.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory
open scoped ENNReal ContDiff

theorem delRegularRemoval_of (ord : HistoryPrefixOrder.Stmt)
    (inc : DelStepIncrements.Stmt) (sum : DelStepRemovalSum.Stmt) :
    DelRegularRemoval.Stmt := by
  intro n L r hr b₁ hb₁ hb u hu hul a ha
  obtain ⟨C₁, c, H₁, hC₁, hc, hH₁, inc⟩ := inc n L r hr b₁ hb₁ hb a ha
  obtain ⟨C₂, H₂, hC₂, _, sum⟩ := sum n L r hr u hu hul a ha c hc
  refine ⟨C₂*C₁, max H₁ H₂, mul_pos hC₂ hC₁, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH
  obtain ⟨β₁, hβ₁, inc⟩ := inc H ((le_max_left _ _).trans hH)
  obtain ⟨β₂, _, sum⟩ := sum H ((le_max_right _ _).trans hH)
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro β R hβ hR hs D hD K hK f hf hsm i
  have inc := inc β R ((le_max_left _ _).trans hβ) hR hs D hD K hK f hf hsm i
  have sum := sum β R ((le_max_right _ _).trans hβ) hR hs D hD K hK f hf hsm i
  let _ := (D.steps false i).order
  have hHist := (hD.1 false).2.2.1 i
  have hside := (hD.2.2.2.2.1 false i.succ).2
  have hs₀ : L^2 ≤ r.s₀ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hr
    exact h
  have hL : 10 ≤ L := hr.2.1
  have h3 : 3 ≤ (r.schedule H β R).sideAt false i.succ := by
    have : 100 ≤ L^2 := by nlinarith
    omega
  have hn : 3 ≤ n := hr.1
  have hC : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁,
      h₂, h₃, _⟩ := hr
    exact ⟨h₁, h₂, h₃⟩
  let _ : NeZero ((r.schedule H β R).sideAt false i.succ) :=
    (r.schedule H β R).levelNeZero hs false i.succ
  obtain ⟨o, hgood, hocc, hpair, hpath, _⟩ :=
    ord n hn r.Cmove r.Pmove r.cDrop r.cPath hC.1 hC.2.1 hC.2.2
      ((r.schedule H β R).sideAt false i.succ) h3 _ _ _ (D.steps false i).data
      hHist.1 hHist.2.1
  have ho : IsPrefixOrder (D.steps false i).data o := ⟨hgood, hocc, hpair, hpath⟩
  obtain ⟨M, hM, h4, h3'⟩ := inc o ho
  have key := sum o ho M hM
  refine ⟨fun hn4 => ?_, fun hn3 => ?_⟩
  · obtain ⟨hP, hle⟩ := h4 hn4
    have hb0 : 0 ≤ D.b i.val := by
      have h := hD.2.2.2.1.2.2.1 i.val (le_of_lt i.isLt)
      exact (zero_le_one.trans (hH₁.trans ((le_max_left _ _).trans hH))).trans h
    have h := key.trans (mul_le_mul_right hle _)
    rw [← ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC₂.le (div_nonneg (mul_nonneg hC₁.le hP) hb0))] at h
    refine h.trans_eq ?_
    ring
  · rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]
    exact key.trans (mul_le_mul_right (h3' hn3) _)

theorem delTerminalRemoval_of (ord : HistoryPrefixOrder.Stmt)
    (inc : DelTerminalIncrements.Stmt) (sum : DelTerminalRemovalSum.Stmt) :
    DelTerminalRemoval.Stmt := by
  intro n L r hr b₁ hb₁ hb u hu hul a ha
  obtain ⟨C₁, c, H₁, hC₁, hc, hH₁, inc⟩ := inc n L r hr b₁ hb₁ hb a ha
  obtain ⟨C₂, H₂, P, hC₂, _, sum⟩ := sum n L r hr u hu hul a ha c hc
  let C := max (C₂*C₁) C₂
  have hC : 0 < C := lt_max_of_lt_right hC₂
  refine ⟨C, max H₁ H₂, P, hC, hH₁.trans (le_max_left _ _), ?_⟩
  intro m H hH
  obtain ⟨β₁, hβ₁, inc⟩ := inc H ((le_max_left _ _).trans hH)
  obtain ⟨β₂, _, sum⟩ := sum m H ((le_max_right _ _).trans hH)
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro β R hβ hR hs D hD K hK f hf hsm i ν cost A
  have inc := inc β R ((le_max_left _ _).trans hβ) hR hs D hD K hK f hf hsm
  have sum := sum β R ((le_max_right _ _).trans hβ) hR hs D hD K hK f hf hsm
  have hHist := (hD.1 false).2.2.2
  have hside := (hD.2.2.2.2.1 false (Fin.last (r.schedule H β R).J)).2
  have hs₀ : L^2 ≤ r.s₀ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hr
    exact h
  have hL : 10 ≤ L := hr.2.1
  have h3 : 3 ≤ (r.schedule H β R).sideAt false i := by
    have : 100 ≤ L^2 := by nlinarith
    change 3 ≤ (r.schedule H β R).sideAt false (Fin.last (r.schedule H β R).J)
    omega
  have hn : 3 ≤ n := hr.1
  have hCm : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁,
      h₂, h₃, _⟩ := hr
    exact ⟨h₁, h₂, h₃⟩
  let _ := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
  let _ := (D.terminal false).order
  obtain ⟨o, hgood, hocc, hpair, hpath, _⟩ :=
    ord n hn r.Cmove r.Pmove r.cDrop r.cPath hCm.1 hCm.2.1 hCm.2.2
      ((r.schedule H β R).sideAt false i) h3 _ _ _ (D.terminal false).data
      hHist.1 hHist.2.1
  have ho : IsPrefixOrder (D.terminal false).data o := ⟨hgood, hocc, hpair, hpath⟩
  obtain ⟨M, hM, h4, h3'⟩ := inc o ho
  have key : cost ≤ ENNReal.ofReal (C₂ * (logarithmic C₂ P (D.b i.val))^m) * ∑ j, M j :=
    sum o ho M hM
  have hb1 : 1 ≤ D.b i.val := by
    have h := hD.2.2.2.1.2.2.1 (r.schedule H β R).J le_rfl
    exact (hH₁.trans ((le_max_left _ _).trans hH)).trans h
  have hlog : 0 ≤ (1 + Real.log (D.b i.val))^P :=
    pow_nonneg (by linarith [Real.log_nonneg hb1]) _
  have hl0 : 0 ≤ logarithmic C₂ P (D.b i.val) := mul_nonneg hC₂.le hlog
  have hl : logarithmic C₂ P (D.b i.val) ≤ logarithmic C P (D.b i.val) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hlog
  have hA : (C₂ * (logarithmic C₂ P (D.b i.val))^m) * C₁ ≤
      C * (logarithmic C P (D.b i.val))^m := by
    rw [mul_right_comm]
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hl0 hl m) (pow_nonneg hl0 _) hC.le
  have hA₂ : 0 ≤ C₂ * (logarithmic C₂ P (D.b i.val))^m := mul_nonneg hC₂.le (pow_nonneg hl0 _)
  have step : ∀ X : ℝ≥0∞, ∑ j, M j ≤ ENNReal.ofReal C₁ * X → cost ≤ A * X := by
    intro X hX
    refine key.trans ((mul_le_mul_right hX _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA₂]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hA) _
  refine ⟨fun hn4 => ?_, fun hn3 => step _ (h3' hn3)⟩
  obtain ⟨_, hle⟩ := h4 hn4
  refine step _ (hle.trans_eq ?_)
  rw [← ENNReal.ofReal_mul hC₁.le, mul_div_assoc]

end SigmaModel
