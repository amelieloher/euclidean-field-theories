module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Hist.ObservationMatch.Proof
import SigmaModel.Proofs.Hist.RetainedMatch.Main
import SigmaModel.Proofs.Hist.WideIncrement.Proof
import SigmaModel.Proofs.Ends.Geometry

/-!
# `ClockHistories`: the increment of the histories of two systems
P2:L2148–2154, L2452–2457, L2800–2817.

`HistoryObservationMatch` gives the matched rules beyond a logarithmic margin,
`HistoryRetainedMatch` the retained histories beyond another one, and `HistoryWideIncrement` at
the rate α = 1, with its margin above both, the bound at all margins.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockHistories

variable {d : ℕ}

/-- The properties of one system at one trial ratio which the increments use. -/
structure Side (r : ClockRules d) (P : PassConstants r.t.τ) (K : MoveConstants) (b θ : ℝ) (D : ℕ)
    (a : ObservationMoveInput (d+1)) (T : TrialSystem a) : Prop where
  literal : LiteralInput a r.φ r.t r.L r.j P.M P.grow P.C₁ P.c₁ P.C₂ P.c₂
  family : RuleFamily (a.g.movePassData r.φ r.t P.cτ P.cm b θ a.A a.S a.j₀ a.M)
    (a.g.running r.φ r.t) b K.B K.k D (fun j => (T.ratios j).ruleAt θ)
  paths : decide (4 ≤ d+1) = true → ∀ j, ((T.ratios j).ruleAt θ).PathMaps K.B
  stage : r.Stage b θ a.I (T.stage r.φ r.t P.cm b θ)
  incoming : letI := T.order
    Hist.Incoming (T.stage r.φ r.t P.cm b θ).data r.Cmove r.Pmove 1 r.s₀

/-- The logarithmic margin of the retained match contains the margin of the observation match. -/
private theorem observation_margin {Ko D s₀ s₁ l Q : ℕ} {KB B b : ℝ} (hKB : 1 ≤ KB)
    (hb : 1 ≤ b) (hD : (D : ℝ) ≤ KB * (1 + Real.log b) + 1)
    (hB : (Ko : ℝ) * (KB + s₁ + 2) ≤ B) (hQ : 1 ≤ Q)
    (hl : (s₀ : ℝ) + logarithmic B Q b ≤ l) : Ko * (D + s₁ + 1) ≤ l := by
  have hlog : 1 ≤ 1 + Real.log b := le_add_of_nonneg_right (Real.log_nonneg hb)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have h1 : (D : ℝ) + s₁ + 1 ≤ (KB + s₁ + 2) * (1 + Real.log b) := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ s₁ + 2 by positivity) hlog
    nlinarith
  have h2 : (Ko : ℝ) * ((D : ℝ) + s₁ + 1) ≤ logarithmic B Q b :=
    calc (Ko : ℝ) * ((D : ℝ) + s₁ + 1)
        ≤ (Ko : ℝ) * ((KB + s₁ + 2) * (1 + Real.log b)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((Ko : ℝ) * (KB + s₁ + 2)) * (1 + Real.log b) := by ring
      _ ≤ B * (1 + Real.log b) ^ Q :=
          mul_le_mul hB (le_self_pow₀ hlog (by omega)) (zero_le_one.trans hlog) hB0
  have h3 : ((Ko * (D + s₁ + 1) : ℕ) : ℝ) ≤ l := by
    push_cast
    exact h2.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hl)
  exact_mod_cast h3

/-- The increments of the histories of two systems, at all margins. The history rate precedes
the dimension and the rules. -/
theorem pair_increment : ∃ v₀ : ℝ, 0 < v₀ ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ (r : ClockRules d), r.Sizes → r.LocalTests → 1 ≤ r.Cmove →
      0 < r.cDrop → 0 < r.cPath →
    ∀ (P : PassConstants r.t.τ) (K : MoveConstants), P.Positive → K.Positive →
    ∃ C₀ c₀ b₀ N₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ b₀ ∧
    ∀ b ≥ b₀, ∀ (θ : ℝ) (D : ℕ), θ ∈ trialRange → (D : ℝ) ≤ K.B * (1 + Real.log b) + 1 →
    ∀ (a a' : ObservationMoveInput (d+1)) (T : TrialSystem a) (T' : TrialSystem a'),
      Side r P K b θ D a T → Side r P K b θ D a' T' →
      N₀ ≤ a.g.coarse → N₀ ≤ a'.g.coarse →
    ∀ same : Bool, (same = true → T.cap = T'.cap) →
      CentresAgree a.g a'.g d r.t.τ (r.s₀/100) same a.S a'.S →
      a.Matches a' r.φ r.t P.cτ P.cm b θ D (decide (4 ≤ d+1)) same
        (fun j => (T.ratios j).ruleAt θ) (fun j => (T'.ratios j).ruleAt θ) →
      r.Energetic P.cm b same T T' →
    ∀ (Ch ch vh : ℝ), C₀ ≤ Ch → ch ≤ c₀ → vh ≤ v₀ →
    ∀ (W : ConditionalData a.g d) (W' : ConditionalData a'.g d),
      W.tests = r.t → W'.tests = r.t → W.b = b →
      W.Z = (T.stage r.φ r.t P.cm b θ).Z → W'.Z = (T'.stage r.φ r.t P.cm b θ).Z →
      HistoryIncrement W W' same Ch ch vh := by
  obtain ⟨v, hv, wide⟩ := HistoryWideIncrement.proof 1 one_pos
  obtain ⟨_, _, retained⟩ := HistoryRetainedMatch.proof 1 one_pos
  refine ⟨v, hv, fun d hd r hS hL hC hc hp P K hP hK => ?_⟩
  have hn : 3 ≤ d+1 := by omega
  obtain ⟨Br, Qr, br, _, _, hret⟩ :=
    retained (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hc hp
  obtain ⟨hPg, hPC₁, hPc₁, hPC₂, hPc₂, _⟩ := hP
  have hL10 : 10 ≤ r.L := by have := hS.side.1; omega
  obtain ⟨Ko, _, hobs⟩ := HistoryObservationMatch.proof (d+1) hn r.φ hS.bump r.t hL.valid
    P.cτ P.cm r.L r.j P.M hL10 P.grow P.C₁ P.c₁ P.C₂ P.c₂ hPg hPC₁ hPc₁ hPC₂ hPc₂
  obtain ⟨B, c, Q, bw, hB, hQ, hB0, hc0, hbw, hw⟩ :=
    wide (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hC hc hp
      (max Br ((Ko : ℝ) * (K.B + (r.s₀/100 : ℕ) + 2))) (max Qr 1)
  refine ⟨B, c, max br bw, (Ko * (r.s₀/100 + 1) : ℕ), hB0, hc0,
    hbw.trans (le_max_right _ _), ?_⟩
  intro b hb θ D hθ hD a a' T T' h h' hN hN' same hcap hcen hmatch hen Ch ch vh hCh hch hvh
    W W' hWt hW't hWb hWZ hW'Z A A' s m hm p hp r₀ hr₀ r₁ hr₁ r₀' hr₀' r₁' hr₁'
    h1 h2 h3 h4 h5 h6
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hA' : A' = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
      have hy' : y ∈ Compact.neighbourhood A' s := mem_nbhd.mpr ⟨y, hy, by simp [siteDist]⟩
      obtain ⟨z, hz, -⟩ := mem_nbhd.mp (m.equiv.symm ⟨y, hy'⟩).property
      exact Finset.notMem_empty z hz
    subst hA'
    have e : r₀ = r₁ := Prod.ext (funext fun x => h1 x (Finset.notMem_empty _))
      (funext fun Y => h2 Y (Finset.notMem_empty _))
    have e' : r₀' = r₁' := Prod.ext (funext fun x => h3 x (Finset.notMem_empty _))
      (funext fun Y => h4 Y (Finset.notMem_empty _))
    subst e e'
    simp
  have hbr : br ≤ b := (le_max_left _ _).trans hb
  have hbw' : bw ≤ b := (le_max_right _ _).trans hb
  have hb1 : 1 ≤ b := hbw.trans hbw'
  let := T.order
  let := T'.order
  let e := (T.baseData r.φ r.t P.cm b).trial T.ratios θ
  let e' := (T'.baseData r.φ r.t P.cm b).trial T'.ratios θ
  have hR : 3 ≤ a.g.coarse := h.literal.1.1
  have hR' : 3 ≤ a'.g.coarse := h'.literal.1.1
  have hprop : RuleProperties e r.Cmove r.Pmove r.cDrop r.cPath ∧
      RuleSmooth e r.Cmove r.Pmove := h.stage.rules
  have hprop' : RuleProperties e' r.Cmove r.Pmove r.cDrop r.cPath ∧
      RuleSmooth e' r.Cmove r.Pmove := h'.stage.rules
  have hin : Hist.Incoming e r.Cmove r.Pmove 1 r.s₀ := h.incoming
  have hin' : Hist.Incoming e' r.Cmove r.Pmove 1 r.s₀ := h'.incoming
  have hretained : (r.s₀ : ℝ) + logarithmic B Q b ≤ s →
      ∃ E : RetainedMatch e e' p (Compact.neighbourhood A (s/4))
        (Compact.neighbourhood A' (s/4)), E.exclusions e e' p ∅ ∅ := by
    intro hl
    have hmargin : Ko * (D + r.s₀/100 + 1) ≤ s :=
      observation_margin hK.1 hb1 hD ((le_max_right _ _).trans hB)
        ((le_max_right _ _).trans hQ) hl
    obtain ⟨M⟩ := hobs (r.s₀/100) K.k D b θ K.B hb1 hθ.1 hθ.2 hK.1 a a' h.literal h'.literal
      (by exact_mod_cast hN) (by exact_mod_cast hN') same hcen _ _ h.family h'.family
      (fun hpa => ⟨h.paths hpa, h'.paths hpa⟩) hmatch T.equiv T'.equiv T.budget T.cap
      T'.budget T'.cap A A' s hA hmargin m hm p hp
    have hgrowth : logarithmic Br Qr b ≤ logarithmic B Q b := by
      have hlog : 1 ≤ 1 + Real.log b := le_add_of_nonneg_right (Real.log_nonneg hb1)
      exact mul_le_mul ((le_max_left _ _).trans hB)
        (pow_le_pow_right₀ hlog ((le_max_left _ _).trans hQ))
        (pow_nonneg (zero_le_one.trans hlog) _) hB0.le
    obtain ⟨E⟩ := hret a.g.coarse hR a.g.X a.g.Y a.g.TestLabel e hbr hprop.1 hprop.2 hin
      a'.g.coarse hR' a'.g.X a'.g.Y a'.g.TestLabel e' rfl hprop'.1 hprop'.2 hin'
      A A' s hA m p ((add_le_add_right hgrowth _).trans hl) ⟨M⟩ _ _
      (Finset.Subset.refl _) (Finset.Subset.refl _)
      (fun x => match_nbhd_iff m (Nat.div_le_self s 4) x)
    exact ⟨E, fun _ => Iff.rfl⟩
  have key := hw a.g.coarse hR a.g.X a.g.Y a.g.TestLabel e hbw' hprop.1 hprop.2 hin
    a'.g.coarse hR' a'.g.X a'.g.Y a'.g.TestLabel e' rfl hprop'.1 hprop'.2 hin'
    A A' s hA m (fun hs => hcap (hm ▸ hs)) p (hen A A' s m hm p hp) ∅ ∅
    MeasurableSet.empty MeasurableSet.empty hretained
    r₀ (by rw [ConditionalData.HistoryDomain, hWt] at hr₀; exact hr₀.1)
    r₁ (by rw [ConditionalData.HistoryDomain, hWt] at hr₁; exact hr₁.1)
    r₀' (by rw [ConditionalData.HistoryDomain, hW't] at hr₀'; exact hr₀'.1)
    r₁' (by rw [ConditionalData.HistoryDomain, hW't] at hr₁'; exact hr₁'.1)
    (by
      rintro (x | Y) hz
      · exact h1 x (Finset.mem_sdiff.mp hz).2
      · exact h2 Y (Finset.mem_sdiff.mp hz).2)
    (by
      rintro (x | Y) hz
      · exact h3 x (Finset.mem_sdiff.mp hz).2
      · exact h4 Y (Finset.mem_sdiff.mp hz).2)
    h5 h6
  rw [hWZ, hW'Z, hWb]
  refine key.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCh (Nat.cast_nonneg _))
    (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    (mul_nonneg (hB0.le.trans hCh) (Nat.cast_nonneg _)))
  have hcb : ch * b ≤ c * b := mul_le_mul_of_nonneg_right hch (zero_le_one.trans hb1)
  have hvs : vh * (s : ℝ) ≤ v * s := mul_le_mul_of_nonneg_right hvh (Nat.cast_nonneg _)
  change -c * b - v * s ≤ -ch * b - vh * s
  linarith

end SigmaModel.ClockHistories
