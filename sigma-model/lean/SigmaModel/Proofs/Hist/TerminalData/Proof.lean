module

public import SigmaModel.Proofs.Hist.TerminalData.Fields
public import SigmaModel.Proofs.Hist.Data.Basic

/-!
# `HistoryTerminalData`: x.hist.stepdata at the last stage
(P2:L1463–1469, L1482–1536, L1708–1769, L1809–1815, L1876–1878)

From the changes of area (`HistoryRuleAreas`) and the smoothness of bounded rules
(`HistoryRuleSmooth`), both named statements, the facts on the literal tests of the last
stage and the conclusions of p.cpt.moves for the terminal rules.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryTerminalData

variable {R n : ℕ} [NeZero R] {t : Tests} {U : Config (Site R R) n → ℝ} {b : ℝ}
  {rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n} {E : PathEquivs rules}
  {budget cap : ℕ}

/-- The fields of `RuleProperties` from the conclusion of p.cpt.moves, the facts on the
literal data, the changes of area and the choice of the budget and the cap. -/
private theorem properties [LinearOrder (Bond R)]
    {cut : PassProfile 1 2} {a₂ B c₀ cpath C : ℝ} {k D N P : ℕ}
    (hG : TerminalRuleGood t U cut a₂ b B c₀ cpath k D N (decide (4 ≤ n)) rules)
    (hE : decide (4 ≤ n) = true → ∀ j mark s, 0 ≤ s → s ≤ 1 → ∀ r,
      E j mark s r = (rules j).path mark s r)
    (hg : CutoffGuards (R := R) (n := n) t) (hb : 1 ≤ b) (hc₀ : 0 < c₀) (hcp : 0 < cpath)
    (hC : 1 ≤ C) (hBC : B ≤ C) (hNC : (N : ℝ) ≤ C) (hkC : (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ C)
    (hD : D ≤ ⌈logarithmic C P b⌉₊)
    (rest : StepTestFields (terminalData t U b rules E budget cap) C)
    (hjac : ∀ j mark, Measurable ((terminalData t U b rules E budget cap).invJac j mark) ∧
      (terminalData t U b rules E budget cap).area.map (rules j |>.map mark) =
        (terminalData t U b rules E budget cap).area.withDensity (fun r =>
          ENNReal.ofReal ((terminalData t U b rules E budget cap).invJac j mark r)) ∧
      ∀ r, 0 < (terminalData t U b rules E budget cap).invJac j mark r ∧
        (terminalData t U b rules E budget cap).invJac j mark r ≤ B)
    (hjacL : ∀ j mark r r',
      (terminalData t U b rules E budget cap).Agree (rules j).patch r r' →
      (terminalData t U b rules E budget cap).invJac j mark r =
        (terminalData t U b rules E budget cap).invJac j mark r')
    (hpjac : decide (4 ≤ n) = true → ∀ j mark s, 0 ≤ s → s ≤ 1 →
      (terminalData t U b rules E budget cap).area.map (E j mark s) =
        (terminalData t U b rules E budget cap).area.withDensity (fun r =>
          ENNReal.ofReal
            ((terminalData t U b rules E budget cap).pathInvJac j mark s r)) ∧
      ∀ r, 0 < (terminalData t U b rules E budget cap).pathInvJac j mark s r ∧
        (terminalData t U b rules E budget cap).pathInvJac j mark s r ≤ B)
    (hcap : C * Fintype.card (Site R R) ≤ cap ∧
      (∑ j, (1 + C * ∑ k ∈ neighbours rules j, ((rules k).moving.card : ℝ))) ≤ budget ∧
      ∀ j, 2 * cap * (neighbours rules j).card ≤ budget) :
    RuleProperties (terminalData t U b rules E budget cap) C P c₀ cpath := by
  classical
  obtain ⟨⟨hmark, hF, hover⟩, hj, hcount⟩ := hG
  set d := terminalData t U b rules E budget cap with hd
  have hτ : 0 < t.τ := hg.1.2.2.2.2.1
  have hen : ∀ r : State (Site R R) Empty n, r.1 ∈ chart t.τ → d.energy r = spinEnergy t U r.1 :=
    fun r hr => energy_of_mem hr
  have hpathin : ∀ j mark r, (r, mark) ∈ (rules j).support → r.1 ∈ chart t.τ →
      decide (4 ≤ n) = true → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ((rules j).path mark s r).1 ∈ chart t.τ ∧
        spinEnergy t U ((rules j).path mark s r).1 - spinEnergy t U r.1 ≤
          B * b ^ (-1/2 : ℝ) * s - cpath * s ^ 2 := by
    intro j mark r hr hc hp s h0 h1
    exact ((hj j).2.2.1 hp).2 r mark hr (Or.inl hc) s h0 h1
  have hin : ∀ r ∈ d.inputSupport, Ecut t.rate r.1 ≤ 3 * t.T :=
    fun r hr => inputSupport_subset hg hr
  exact
  { positive := ⟨hC, hb, hc₀, hcp⟩
    domains := rest.domains
    energy := rest.energy
    normalizer := rest.normalizer
    normalized := fun j => (hF j).1
    locality := fun j => (hF j).2.1
    markCompact := fun j => by
      have : CompactSpace (rules j).Mark := (hmark j).1
      exact isCompact_univ (X := (rules j).Mark)
    failBound := fun j r mark => ((hF j).2.2.2.2.2.1.2.1 r mark).trans hBC
    patch := fun j => by
      have h1 := (hF j).2.2.2.2.2.2.1
      have h2 := (hF j).2.2.2.2.2.2.2.2.2.1
      change (rules j).patch ⊆ ball (rules j).centre _
      rw [h1]
      exact h2.trans (ball_sub _ hD)
    overlap := fun x => (hover x).trans hBC
    labelsAt := rest.labelsAt
    moving := fun j => ⟨(hF j).2.2.2.2.2.2.2.1, by
      have h := (Finset.card_le_card (hF j).2.2.2.2.2.2.2.2.1).trans (ball_card_le _ k)
      exact le_trans (by exact_mod_cast h) hkC⟩
    blockSize := rest.blockSize
    fineCutoff := rest.fineCutoff
    cutoffCount := rest.cutoffCount
    cutoffLocal := rest.cutoffLocal
    cutoff := rest.cutoff
    cutoffCentre := rest.cutoffCentre
    cutoffPatch := fun z j hz => by
      rcases z with x | x
      · exact (hF j).2.2.2.2.2.2.2.2.2.2.2.1 _
          (Finset.mem_image_of_mem _ (Finset.mem_univ x)) hz
      · exact x.elim
    outputCutoffs := rest.outputCutoffs
    passOutput := rest.passOutput
    blockMap := fun j => (hF j).2.2.1
    jacobian := fun j mark => ⟨(hjac j mark).1, (hjac j mark).2.1, fun r =>
      ⟨((hjac j mark).2.2 r).1, ((hjac j mark).2.2 r).2.trans hBC⟩⟩
    jacLocal := hjacL
    descent := fun j mark r hr hc => by
      obtain ⟨h1, h2, h3⟩ := (hj j).1 r mark hr hc
      refine ⟨h1, h2, ?_⟩
      change d.energy ((rules j).map mark r) - d.energy r ≤ -c₀
      rw [hen _ h2, hen _ h1]
      exact h3
    compactPreimages := fun K hK hKc j => by
      obtain ⟨K', h1, h2, h3⟩ := compactPreimage_of_margin hτ K hK hKc
      exact ⟨K', h1, h2, fun mark r hr hm => h3 r _ hm ((hj j).2.1 r mark hr)⟩
    path := fun hp j mark r hr hc => by
      have hM := (((hj j).2.2.1 hp).1).1 mark r
      refine ⟨hM.1, hM.2, fun s h0 h1 => ⟨hE hp j mark s h0 h1 r, ?_, ?_⟩⟩
      · exact (hpathin j mark r hr hc hp s h0 h1).1
      · have h := hpathin j mark r hr hc hp s h0 h1
        change d.energy ((rules j).path mark s r) - d.energy r ≤ _
        rw [hen _ h.1, hen _ hc]
        refine h.2.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ h0) _)
        have hbpos : 0 < b := by linarith
        have e : (b ^ (-1/2 : ℝ) : ℝ) = 1 / Real.sqrt b := by
          have h12 : (-1/2 : ℝ) = -(1/2) := by norm_num
          rw [h12, Real.rpow_neg hbpos.le, Real.sqrt_eq_rpow]
          exact (one_div _).symm
        change B * b ^ (-1/2 : ℝ) ≤ C / Real.sqrt b
        rw [e, mul_one_div]
        exact div_le_div_of_nonneg_right hBC (Real.sqrt_nonneg b)
    pathLocal := fun hp j mark s h0 h1 r x hx => by
      obtain ⟨f, g, hfg, -⟩ := (((hj j).2.2.1 hp).1).2.1 mark s h0 h1
      obtain ⟨-, -, h3, h4⟩ := hfg r
      intro z hz
      have hz' : d.blockOf z = x := by simpa using hz
      subst hz'
      rcases z with y | y
      · exact h3 y hx
      · exact h4 y hx
    pathSpeed := fun hp j mark r s u h0 h1 h2 h3 z =>
      ((((hj j).2.2.1 hp).1).2.2.2 mark r s u h0 h1 h2 h3 z).trans
        (mul_le_mul_of_nonneg_right hBC (abs_nonneg _))
    pathJacobian := fun hp j mark s h0 h1 => ⟨(hpjac hp j mark s h0 h1).1, fun r =>
      ⟨((hpjac hp j mark s h0 h1).2 r).1, ((hpjac hp j mark s h0 h1).2 r).2.trans hBC⟩⟩
    noiseMonotone := fun _ _ _ _ _ => ⟨fun y => y.elim, fun _ _ _ _ y => y.elim⟩
    runCount := fun r hr (word : List (Attempt rules)) hw => by
      have h3T : Ecut t.rate r.1 ≤ 3 * t.T := hin r hr
      obtain ⟨h1, h2, -⟩ := hcount r h3T word hw
      refine ⟨h1, fun x => le_trans ?_ hNC⟩
      exact_mod_cast h2 x
    pathRunning := fun hp r hr (word : List (Attempt rules)) hw j (mark : (rules j).Mark)
        hs s h0 h1 => by
      let a₀ : Attempt rules := ⟨j, some mark⟩
      have hw' : SupportedWord r (word ++ [a₀]) := supported_append hw hs
      have h := (hcount r (hin r hr) _ hw').2.2.2 hp ⟨word.length, by simp⟩
      have h' : ∀ (e : Attempt rules), e = a₀ → ∀ r' : State (Site R R) Empty n,
          r' = runState r word →
          (∀ m : (rules e.1).Mark, e.2 = some m → ∀ u, 0 ≤ u → u ≤ 1 →
            (rules e.1).path m u r' ∈ {r | r.1 ∈ endpointRunning t}) →
          (rules j).path mark s (runState r word) ∈ {r | r.1 ∈ endpointRunning t} := by
        rintro e rfl r' rfl h
        exact h mark rfl s h0 h1
      exact h' _ (by simp) _ (by simp) h
    cap := hcap }

/-- x.hist.stepdata at the last stage, from the changes of area and the smoothness of
bounded rules. -/
theorem _root_.SigmaModel.HistoryTerminalData.proof_of (hArea : HistoryRuleAreas.Stmt)
    (hSmooth : HistoryRuleSmooth.Stmt) : HistoryTerminalData.Stmt := by
  intro n hn t ht cut a₂ ha₂ B c₀ cpath k N hB hc₀ hcp
  obtain ⟨Cχ, -, hchi⟩ := chi_jets_local hn t ht cut a₂ ha₂
  set m₁ : ℝ := (((2 * (k + (t.rcut + 1)) + 1) ^ 2 : ℕ) : ℝ) with hm₁
  set B' := max (max B Cχ) (max (max (N : ℝ) 2) m₁) with hB'
  have hBB' : B ≤ B' := (le_max_left _ _).trans (le_max_left _ _)
  have hχB' : Cχ ≤ B' := (le_max_right _ _).trans (le_max_left _ _)
  have hNB' : (N : ℝ) ≤ B' :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h2B' : 2 ≤ B' := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hmB' : m₁ ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  have hkB' : (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ B' := by
    refine le_trans ?_ hmB'
    rw [hm₁]
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * k + 1 ≤ 2 * (k + (t.rcut + 1)) + 1) 2
  have hB1 : 1 ≤ B' := hB.trans hBB'
  obtain ⟨C₂, P₂, hC₂, hS⟩ := hSmooth n hn B' hB1
  set C := max (B' + 1) C₂ with hC
  have hB'C : B' ≤ C := (by linarith : B' ≤ B' + 1).trans (le_max_left _ _)
  have hBC : B ≤ C := hBB'.trans hB'C
  have hC1 : 1 ≤ C := hB1.trans hB'C
  refine ⟨C, max P₂ 1, hC1, ?_⟩
  intro b hb D hD R hR _ hg hmargin U hU rules hgood _
  have hpath : decide (4 ≤ n) = true → ∀ j, (rules j).PathMaps B := fun hp j =>
    ((hgood.2.1 j).2.2.1 hp).1
  obtain ⟨E, hE⟩ := exists_pathEquivs (rules := rules) (C := B) (paths := decide (4 ≤ n)) hpath
  set cap : ℕ := ⌈C * Fintype.card (Site R R)⌉₊ with hcap
  set budget : ℕ := ⌈∑ j, (1 + C * ∑ k ∈ neighbours rules j, ((rules k).moving.card : ℝ))⌉₊ +
    ∑ j, 2 * cap * (neighbours rules j).card with hbudget
  have hF := hgood.1.2.1
  have hpass : ∀ j, ∀ r ∈ (terminalData t U b rules E budget cap).running,
      (rules j).pass r = terminalPass t.mesh 8 a₂ cut r.1 j := by
    intro j r hr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hF j
    exact h r hr
  have htest : ∀ C' : ℝ, B' ≤ C' →
      StepTestFields (terminalData t U b rules E budget cap) C' := fun C' hC' =>
    testFields hn hR hg hmargin hU hpass (fun j => (hF j).2.2.2.2.2.2.1)
      (fun j => (hF j).2.2.2.2.2.2.2.2.1) (hchi R hR) (h2B'.trans hC') (hχB'.trans hC')
      (hmB'.trans hC')
  set d := terminalData t U b rules E budget cap with hd
  have hsmooth : RuleSmooth d C₂ P₂ := by
    have hfields := htest B' le_rfl
    refine hS R hR (Site R R) Empty (Bond R) d hb (fun j => ?_) hfields.blockSize
      (fun z => (hfields.cutoff z).2.1) hfields.cutoffJets hfields.cutoffOrders
    refine ⟨(hF j).1, (hF j).2.1, smoothMaps_mono (hF j).2.2.2.2.1 (by linarith) hBB',
      weightBounds_mono (hF j).2.2.2.2.2.1 hb (by linarith) hBB', ?_⟩
    have h := (Finset.card_le_card (hF j).2.2.2.2.2.2.2.2.1).trans (ball_card_le _ k)
    exact le_trans (by exact_mod_cast h) hkB'
  obtain ⟨hjac, hjacL, hpjac⟩ := hArea n hn R hR (Site R R) Empty (Bond R) d B hB
    (fun j => ⟨(hF j).1, (hF j).2.1, (hF j).2.2.2.2.1⟩) (fun hp => hpath hp)
    (fun hp j mark s h0 h1 r => hE hp j mark s h0 h1 r)
  have hDP : D ≤ ⌈logarithmic C (max P₂ 1) b⌉₊ := by
    have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
    have h1 : (D : ℝ) ≤ logarithmic C (max P₂ 1) b := by
      have hpow : 1 + Real.log b ≤ (1 + Real.log b) ^ max P₂ 1 :=
        le_self_pow₀ (by linarith) (by omega)
      have hBC1 : B + 1 ≤ C := (add_le_add_left hBB' 1).trans (le_max_left _ _)
      refine hD.trans (le_trans ?_ (mul_le_mul hBC1 hpow (by linarith) (by linarith)))
      nlinarith only [hlog]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hcapfacts : C * Fintype.card (Site R R) ≤ cap ∧
      (∑ j, (1 + C * ∑ k ∈ neighbours rules j, ((rules k).moving.card : ℝ))) ≤ budget ∧
      ∀ j, 2 * cap * (neighbours rules j).card ≤ budget := by
    refine ⟨Nat.le_ceil _, ?_, fun j => ?_⟩
    · refine le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ?_)
      exact Nat.le_add_right _ _
    · refine le_trans ?_ (Nat.le_add_left _ _)
      exact Finset.single_le_sum (f := fun j => 2 * cap * (neighbours rules j).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨E, budget, cap, properties (P := max P₂ 1) hgood hE hg hb hc₀ hcp hC1 hBC
    (hNB'.trans hB'C) (hkB'.trans hB'C) hDP (htest C hB'C) hjac hjacL hpjac hcapfacts,
    hsmooth.mono (le_max_right _ _) (by linarith) (le_max_left _ _) hb, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun r hr => energy_of_mem hr, fun _ _ _ => rfl, hpass⟩

end SigmaModel.HistoryTerminalData
