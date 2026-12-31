module

public import SigmaModel.Proofs.Hist.Data.Basic

/-!
# x.hist.stepdata at the observation stages (P2:L1482–1536, L1809–1815, L1878)

`HistoryObservationData` from the changes of area, the smoothness of bounded rules and the
facts on the literal tests, all named statements.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact
open scoped ContDiff

namespace SigmaModel.Hist

noncomputable section

/-- The fields of `RuleProperties` from the conclusion of p.cpt.moves, the facts on the
literal data, the changes of area and the choice of the budget and the cap. -/
private theorem observationProperties {n : ℕ} (a : ObservationMoveInput n)
    [LinearOrder a.g.TestLabel]
    {φ : ℝ → ℝ} {t : Tests} {cτ : PassProfile (t.τ/4) (t.τ/2)} {cm : PassProfile (1/4) (1/2)}
    {b θ B c₀ cpath cnoise C : ℝ} {k D N P : ℕ} {rules : a.Rules} {E : PathEquivs rules}
    {budget cap : ℕ}
    (hG : a.Good φ t cτ cm b θ B c₀ cpath cnoise k D N (decide (4 ≤ n)) rules)
    (hE : decide (4 ≤ n) = true → ∀ j mark s, 0 ≤ s → s ≤ 1 → ∀ r,
      E j mark s r = (rules j).path mark s r)
    (hτ : 0 < t.τ) (hb : 1 ≤ b) (hc₀ : 0 < c₀) (hcp : 0 < cpath) (hC : 1 ≤ C) (hBC : B ≤ C)
    (hNC : (N : ℝ) ≤ C) (hkC : (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ C)
    (hD : D ≤ ⌈logarithmic C P b⌉₊)
    (hmean : ∀ q : Config a.g.X n, q ∈ chart t.τ → ∀ Y, 3/4 < ‖a.g.mean φ q Y‖)
    (hin : (observationData a φ t cm b rules E budget cap).inputSupport ⊆
      {r | Ecut t.rate r.1 ≤ 3 * t.T ∧ ∀ Y, a.g.noiseChord φ r.1 r.2 Y ≤ 2 * t.ν₀})
    (rest : StepTestFields (observationData a φ t cm b rules E budget cap) C)
    (hjac : ∀ j mark, Measurable ((observationData a φ t cm b rules E budget cap).invJac j mark) ∧
      (observationData a φ t cm b rules E budget cap).area.map (rules j |>.map mark) =
        (observationData a φ t cm b rules E budget cap).area.withDensity (fun r =>
          ENNReal.ofReal ((observationData a φ t cm b rules E budget cap).invJac j mark r)) ∧
      ∀ r, 0 < (observationData a φ t cm b rules E budget cap).invJac j mark r ∧
        (observationData a φ t cm b rules E budget cap).invJac j mark r ≤ B)
    (hjacL : ∀ j mark r r',
      (observationData a φ t cm b rules E budget cap).Agree (rules j).patch r r' →
      (observationData a φ t cm b rules E budget cap).invJac j mark r =
        (observationData a φ t cm b rules E budget cap).invJac j mark r')
    (hpjac : decide (4 ≤ n) = true → ∀ j mark s, 0 ≤ s → s ≤ 1 →
      (observationData a φ t cm b rules E budget cap).area.map (E j mark s) =
        (observationData a φ t cm b rules E budget cap).area.withDensity (fun r =>
          ENNReal.ofReal
            ((observationData a φ t cm b rules E budget cap).pathInvJac j mark s r)) ∧
      ∀ r, 0 < (observationData a φ t cm b rules E budget cap).pathInvJac j mark s r ∧
        (observationData a φ t cm b rules E budget cap).pathInvJac j mark s r ≤ B)
    (hcap : C * Fintype.card a.g.Y ≤ cap ∧
      (∑ j, (1 + C * ∑ k ∈ neighbours rules j, ((rules k).moving.card : ℝ))) ≤ budget ∧
      ∀ j, 2 * cap * (neighbours rules j).card ≤ budget) :
    RuleProperties (observationData a φ t cm b rules E budget cap) C P c₀ cpath := by
  classical
  obtain ⟨⟨hmark, hF, hover⟩, hpass, hj, hcount⟩ := hG
  set d := observationData a φ t cm b rules E budget cap with hd
  have hen : ∀ r : State a.g.X a.g.Y n, r.1 ∈ chart t.τ → d.energy r = a.g.Aincoming φ t a.I.U r :=
    fun r hr => ite_eq_left hr
  have hcut : ∀ r : State a.g.X a.g.Y n, r.1 ∈ chart t.τ → ∀ Y,
      d.cutoff (Sum.inr Y) r = t.noiseCut.f (a.g.noiseChord φ r.1 r.2 Y) := by
    intro r hr Y
    have h1 : cm.f (1 - ‖a.g.mean φ r.1 Y‖) = 1 := cm.one _ (by linarith [hmean r.1 hr Y])
    change extendPass (cm.f (1 - ‖a.g.mean φ r.1 Y‖)) _ = _
    rw [h1]
    simp [extendPass]
  have hpathin : ∀ j mark r, (r, mark) ∈ (rules j).support → r.1 ∈ chart t.τ →
      decide (4 ≤ n) = true → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ((rules j).path mark s r).1 ∈ chart t.τ ∧
        a.g.Aincoming φ t a.I.U ((rules j).path mark s r) - a.g.Aincoming φ t a.I.U r ≤
          B * b ^ (-1/2 : ℝ) * s - cpath * s ^ 2 := by
    intro j mark r hr hc hp s h0 h1
    exact ((hj j).2.2.1 hp).2 r mark hr (Or.inl hc) s h0 h1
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
      refine (hF j).2.2.2.2.2.2.2.2.2.2.2.1 _ ?_ hz
      rcases z with x | Y
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ Y))
    outputCutoffs := rest.outputCutoffs
    passOutput := rest.passOutput
    blockMap := fun j => (hF j).2.2.1
    jacobian := fun j mark => ⟨(hjac j mark).1, (hjac j mark).2.1, fun r =>
      ⟨((hjac j mark).2.2 r).1, ((hjac j mark).2.2 r).2.trans hBC⟩⟩
    jacLocal := hjacL
    descent := fun j mark r hr hc => by
      obtain ⟨h1, h2, h3⟩ := (hj j).1 r mark hr hc
      refine ⟨h1, h2, ?_⟩
      have e2 := hen _ h2
      have e1 := hen _ h1
      change d.energy ((rules j).map mark r) - d.energy r ≤ -c₀
      rw [e2, e1]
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
      rcases z with y | Y
      · exact h3 y hx
      · exact h4 Y hx
    pathSpeed := fun hp j mark r s u h0 h1 h2 h3 z =>
      ((((hj j).2.2.1 hp).1).2.2.2 mark r s u h0 h1 h2 h3 z).trans
        (mul_le_mul_of_nonneg_right hBC (abs_nonneg _))
    pathJacobian := fun hp j mark s h0 h1 => ⟨(hpjac hp j mark s h0 h1).1, fun r =>
      ⟨((hpjac hp j mark s h0 h1).2 r).1, ((hpjac hp j mark s h0 h1).2 r).2.trans hBC⟩⟩
    noiseMonotone := fun j mark r hr hc => by
      obtain ⟨-, -, h3, -, h5⟩ := (hj j).2.2.2.1 r mark hr hc
      have hc' := ((hj j).1 r mark hr (Or.inl hc)).2.1
      refine ⟨fun Y => ?_, fun hp s h0 h1 Y => ?_⟩
      · rw [hcut r hc Y]
        exact (t.noiseCut.anti (h3 Y)).trans_eq (hcut _ hc' Y).symm
      · rw [hcut r hc Y]
        exact (t.noiseCut.anti ((h5 hp s h0 h1).2.2.1 Y)).trans_eq
          (hcut _ (hpathin j mark r hr hc hp s h0 h1).1 Y).symm
    runCount := fun r hr (word : List (Attempt rules)) hw => by
      obtain ⟨h1, h2, -⟩ := hcount r (hin hr) word hw
      refine ⟨h1, fun x => le_trans ?_ hNC⟩
      exact_mod_cast h2 x
    pathRunning := fun hp r hr (word : List (Attempt rules)) hw j (mark : (rules j).Mark)
        hs s h0 h1 => by
      let a₀ : Attempt rules := ⟨j, some mark⟩
      have hw' : SupportedWord r (word ++ [a₀]) := supported_append hw hs
      have h := (hcount r (hin hr) _ hw').2.2.2 hp ⟨word.length, by simp⟩
      have h' : ∀ (e : Attempt rules), e = a₀ → ∀ r' : State a.g.X a.g.Y n,
          r' = runState r word →
          (∀ m : (rules e.1).Mark, e.2 = some m → ∀ u, 0 ≤ u → u ≤ 1 →
            (rules e.1).path m u r' ∈ a.g.running φ t) →
          (rules j).path mark s (runState r word) ∈ a.g.running φ t := by
        rintro e rfl r' rfl h
        exact h mark rfl s h0 h1
      exact h' _ (by simp) _ (by simp) h
    cap := hcap }

/-- x.hist.stepdata at the observation stages, from its three parts. -/
theorem _root_.SigmaModel.HistoryObservationData.proof_of (hArea : HistoryRuleAreas.Stmt)
    (hSmooth : HistoryRuleSmooth.Stmt) (hTests : HistoryObservationTests.Stmt) :
    HistoryObservationData.Stmt := by
  intro n hn φ hφ t ht cτ cm L hL B c₀ cpath cnoise k N hB hc₀ hcp
  obtain ⟨C₁, hC₁, hT⟩ :=
    hTests n hn φ hφ t ht cτ cm L hL B c₀ cpath cnoise k N hB hc₀ hcp
  set B' := max (max B C₁) (max (N : ℝ) (((2 * k + 1) ^ 2 : ℕ) : ℝ)) with hB'
  have hBB' : B ≤ B' := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁B' : C₁ ≤ B' := (le_max_right _ _).trans (le_max_left _ _)
  have hNB' : (N : ℝ) ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have hkB' : (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  have hB1 : 1 ≤ B' := hB.trans hBB'
  obtain ⟨C₂, P₂, hC₂, hS⟩ := hSmooth n hn B' hB1
  set C := max (B' + 1) C₂ with hC
  have hB'C : B' ≤ C := (by linarith : B' ≤ B' + 1).trans (le_max_left _ _)
  have hBC : B ≤ C := hBB'.trans hB'C
  have hC1 : 1 ≤ C := hB1.trans hB'C
  refine ⟨C, max P₂ 1, hC1, ?_⟩
  intro b hb D hD a hlegal haL hg₁ hg₂ hU hcen hmarg base ratios hratio hgood _
  have h1mem : (1 : ℝ) ∈ trialRange := by constructor <;> norm_num
  have hpath : decide (4 ≤ n) = true → ∀ j, (base j).PathMaps B := fun hp j =>
    (((hgood 1 h1mem).2.2.1 j).2.2.1 hp).1
  obtain ⟨E, hE⟩ := exists_pathEquivs (rules := base) (C := B) (paths := decide (4 ≤ n)) hpath
  set cap : ℕ := ⌈C * Fintype.card a.g.Y⌉₊ with hcap
  set budget : ℕ := ⌈∑ j, (1 + C * ∑ k ∈ neighbours base j, ((base k).moving.card : ℝ))⌉₊ +
    ∑ j, 2 * cap * (neighbours base j).card with hbudget
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  refine ⟨E, budget, cap, ⟨?_, hratio⟩, fun θ hθ => ?_⟩
  · intro K hK hKc j
    obtain ⟨K', h1, h2, h3⟩ := compactPreimage_of_margin hτ K hK hKc
    exact ⟨K', h1, h2, fun θ hθ mark r hr hm =>
      h3 r _ hm (((hgood θ hθ).2.2.1 j).2.1 r mark hr)⟩
  set rules : a.Rules := fun j => (ratios j).ruleAt θ with hrules
  have hG := hgood θ hθ
  obtain ⟨hF, hover⟩ : (∀ j, (rules j).Normalized ∧ (rules j).Local ∧
      (rules j).SmoothMaps B ∧ (rules j).WeightBounds b B ∧
      (rules j).moving ⊆ ball (a.g.testCentre j) k) ∧ True := by
    refine ⟨fun j => ?_, trivial⟩
    have h := hG.1.2.1 j
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hR : 3 ≤ a.g.coarse := hlegal.1
  obtain ⟨hfields, hin, hstep⟩ := hT b hb D hD a hlegal haL hg₁ hg₂ hU hcen hmarg θ hθ rules
    hG E budget cap
  set d := observationData a φ t cm b rules E budget cap with hd
  have hsmooth : RuleSmooth d C₂ P₂ := by
    refine hS a.g.coarse hR a.g.X a.g.Y a.g.TestLabel d hb (fun j => ?_) (fun x => ?_)
      (fun z => (hfields.cutoff z).2.1)
      (fun m I v r h1 h9 hv z => (hfields.cutoffJets m I v r h1 h9 hv z).trans hC₁B')
      hfields.cutoffOrders
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hF j
      refine ⟨h1, h2, smoothMaps_mono h3 (by linarith) hBB',
        weightBounds_mono h4 hb (by linarith) hBB', ?_⟩
      have h := (Finset.card_le_card h5).trans (ball_card_le _ k)
      exact le_trans (by exact_mod_cast h) hkB'
    · exact (hfields.blockSize x).trans hC₁B'
  obtain ⟨hjac, hjacL, hpjac⟩ := hArea n hn a.g.coarse hR a.g.X a.g.Y a.g.TestLabel d B hB
    (fun j => ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1⟩) (fun hp => hpath hp)
    (fun hp j mark s h0 h1 r => hE hp j mark s h0 h1 r)
  have hfieldsC : StepTestFields d C :=
    { hfields with
      labelsAt := fun x => (hfields.labelsAt x).trans (hC₁B'.trans hB'C)
      blockSize := fun x => (hfields.blockSize x).trans (hC₁B'.trans hB'C)
      cutoffCount := fun j => (hfields.cutoffCount j).trans (hC₁B'.trans hB'C)
      cutoffJets := fun m I v r h1 h9 hv z =>
        (hfields.cutoffJets m I v r h1 h9 hv z).trans (hC₁B'.trans hB'C) }
  have hDP : D ≤ ⌈logarithmic C (max P₂ 1) b⌉₊ := by
    have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
    have h1 : (D : ℝ) ≤ logarithmic C (max P₂ 1) b := by
      have hpow : 1 + Real.log b ≤ (1 + Real.log b) ^ max P₂ 1 :=
        le_self_pow₀ (by linarith) (by omega)
      have hBC1 : B + 1 ≤ C := (add_le_add_left hBB' 1).trans (le_max_left _ _)
      refine hD.trans (le_trans ?_ (mul_le_mul hBC1 hpow (by linarith) (by linarith)))
      nlinarith only [hlog]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hcapfacts : C * Fintype.card a.g.Y ≤ cap ∧
      (∑ j, (1 + C * ∑ k ∈ neighbours rules j, ((rules k).moving.card : ℝ))) ≤ budget ∧
      ∀ j, 2 * cap * (neighbours rules j).card ≤ budget := by
    refine ⟨Nat.le_ceil _, ?_, fun j => ?_⟩
    · refine le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ?_)
      exact Nat.le_add_right _ _
    · refine le_trans ?_ (Nat.le_add_left _ _)
      exact Finset.single_le_sum (f := fun j => 2 * cap * (neighbours base j).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨observationProperties (P := max P₂ 1) a hG hE hτ hb hc₀ hcp hC1 hBC (hNB'.trans hB'C)
    (hkB'.trans hB'C) hDP hmarg.1 hin hfieldsC hjac hjacL hpjac hcapfacts, ?_, hstep⟩
  exact hsmooth.mono (le_max_right _ _) (by linarith) (le_max_left _ _) hb

end

end SigmaModel.Hist
