module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Hist.EndSymmetry.Initial
import SigmaModel.Proofs.Hist.InitialData.Closed.HistoryInitialData
import SigmaModel.Proofs.Hist.InitialMatch.Proof
import SigmaModel.Proofs.Moves.Assembled.Closed.CompactInitialMatchedMoves
import SigmaModel.Proofs.Moves.PairTrace.Geometry
import SigmaModel.Proofs.Stiff.ClockEnds.Incoming
import SigmaModel.Proofs.Stiff.InitialGrid.Energy
import SigmaModel.Proofs.Stiff.InitialInput.Initial
import SigmaModel.Proofs.Stiff.MatchRestriction.Proof
import SigmaModel.Proofs.Stiff.RuleRaise
import SigmaModel.Statements.Moves.ObservationAssembly

/-!
# The first marked stages of the stiffness clock

`ClockFirsts.Stmt`, P2:L1493–1506, L1976–1980, L2450, L3606.

The nearest-neighbour energy has identical increments on matched changes. The
one-torus construction raises the rule constants and uses the initial incoming
bounds at rate one. One family of rules supplies the two stages and all three
comparisons, with the smallness condition imposed at the choice of the chord cutoff.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff

namespace SigmaModel.ClockFirsts

/-- The matched increment is zero because every affected bond lies in the restricted patch. -/
private theorem matched_energy {n R R' : ℕ} [NeZero R] [NeZero R']
    [LinearOrder (InitialLabel R)] [LinearOrder (InitialLabel R')]
    (hR : 3 ≤ R) (hR' : 3 ≤ R') {t : Tests} {b C : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C)
    {Q s₀ : ℕ} (hs₀ : 1 ≤ s₀)
    {rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n}
    {rules' : InitialLabel R' → MoveRule (Site R' R') Empty (Site R' R') id noObs n}
    (E : PathEquivs rules) (E' : PathEquivs rules') (budget cap budget' cap' : ℕ)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} {m : Match A A' l}
    (p : RulePatchMap (id : Site R R → Site R R) noObs (id : Site R' R' → Site R' R') noObs m) :
    MatchedEnergy (initialData t b rules E budget cap) (initialData t b rules' E' budget' cap')
      p C Q 1 s₀ := by
  intro B B' s hs hpatch hpatch' hB r₀ _ r₁ _ r₀' _ r₁' _ hoff hoff' hagree₀ hagree₁
  obtain ⟨m', -, -, -, hval⟩ :=
    MatchRestriction.proof R R' A A' l m B B' s hpatch hpatch' hB
  have off : ∀ x ∉ B, r₀.1 x = r₁.1 x := fun x hx =>
    hoff (.inl x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
  have off' : ∀ x ∉ B', r₀'.1 x = r₁'.1 x := fun x hx =>
    hoff' (.inl x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
  have agree (r : State (Site R R) Empty n) (r' : State (Site R' R') Empty n)
      (h : p.agree r r') : m'.agree r.1 r'.1 := by
    intro x
    have hx := hpatch x.property
    have he : (p.fine ⟨x.val, hx⟩).val = (m.equiv ⟨x.val, hx⟩).val :=
      p.fine_block ⟨x.val, hx⟩
    rw [hval x hx, ← he]
    exact h.1 ⟨x.val, hx⟩
  have henergy := CompactInitialGrid.torusEnergy_match hR hR' (hs₀.trans hs) m'
    off off' (agree _ _ hagree₀) (agree _ _ hagree₁)
  change |(torusEnergy b r₁.1 / b - torusEnergy b r₀.1 / b) -
    (torusEnergy b r₁'.1 / b - torusEnergy b r₀'.1 / b)| ≤
    C * b ^ Q * B.card * Real.exp (-1 * s)
  simp only [CompactInitialGrid.torusEnergy_div b (zero_lt_one.trans_le hb).ne',
    henergy, sub_self, abs_zero]
  positivity

private theorem stage_inputs {d R : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
    {r : ClockRules d} (hα : r.α ≤ 1) {b B c₀ cpath : ℝ} {k D N M : ℕ}
    {rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs (d+1)}
    (hF : InitialRuleGood r.t b B c₀ cpath k D N M rules)
    (E : PathEquivs rules) (budget cap : ℕ)
    (hk : k ≤ r.radius) (hB : B ≤ r.Cmove) (hb : 1 ≤ b) (hC : 0 ≤ r.Cmove)
    (hI : Incoming (initialData r.t b rules E budget cap) r.Cmove r.Pmove 1 r.s₀) :
    StageInputs (initialData r.t b rules E budget cap) r.Cmove r.Pmove r.α r.s₀ r.radius
      true := by
  refine ⟨hI.mono hb hC le_rfl le_rfl hα le_rfl,
    ?_, ?_, fun _ j => ((hF.2.1 j).2.1).mono hB⟩
  · intro j
    obtain ⟨_, _, _, _, _, _, hcentre, _, hmoving, _, _, _, _⟩ := hF.1.2.1 j
    rw [show (initialData r.t b rules E budget cap).rules j = rules j from rfl, hcentre]
    exact hmoving.trans (PairTrace.ball_subset _ hk)
  · exact fun j => (hF.1.2.1 j).2.2.2.1

private noncomputable abbrev labelOrder (R : ℕ) [NeZero R] : LinearOrder (InitialLabel R) :=
  LinearOrder.lift' (Finite.equivFin (InitialLabel R)) (Finite.equivFin (InitialLabel R)).injective

/-- One initial family works for both sides and all three comparisons. -/
private theorem firsts_for_moves {d : ℕ} (hn : 3 ≤ d+1) (r : ClockRules d)
    (hS : r.Sizes) (hL : r.LocalTests) (hδ : 2 * r.t.δ < min r.t.ε (Real.sqrt (2 * r.t.δ))) :
    ForMoves fun radius C P cDrop cPath => (r.withMoves radius C P cDrop cPath).Firsts := by
  obtain ⟨B, c₀, cpath, b₀, k, D, N, M, hB, hc₀, hcpath, hb₀, _, _, hfamily⟩ :=
    CompactInitialMatchedMoves.proof (d+1) hn r.t hL.valid hδ
  obtain ⟨Cr, P, hCr, hdata⟩ :=
    HistoryInitialData.proof (d+1) hn r.t hL.valid B c₀ cpath k D N M hB hc₀ hcpath
  obtain ⟨Ci, hCi, hincoming⟩ := InitialHistoryInput.proof (d+1) hn
  obtain ⟨K, _, hmatch⟩ := HistoryInitialMatch.proof (d+1) hn r.t hL.valid
  refine ⟨k, max B (max Cr Ci), P, min c₀ cpath, hB.trans (le_max_left _ _),
    lt_min hc₀ hcpath, ?_⟩
  intro radius hradius C hC Q hQ cDrop cPath hDrop hDrop' hPath hPath'
  let r' := r.withMoves radius C Q cDrop cPath
  change r'.Firsts
  have hBC : B ≤ C := (le_max_left _ _).trans hC
  have hCrC : Cr ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hCiC : Ci ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have hC₁ : 1 ≤ C := hB.trans hBC
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  have hs₀ : 1 ≤ r.s₀ := by have := hS.margin.2; omega
  let side := max (100 * (D + 1)) K
  refine ⟨b₀, side, K * (D + 1), hb₀, ?_⟩
  intro b hb R R' _ _ hR hR'
  have hb₁ : 1 ≤ b := hb₀.trans hb
  obtain ⟨fam, hgood, hpairs⟩ := hfamily b hb
  have room {W : ℕ} (hw : side ≤ W) : 100 * (D + 1) ≤ W := (le_max_left _ _).trans hw
  have large {W : ℕ} (hw : side ≤ W) : 3 ≤ W := by have := room hw; omega
  have makeStage (W : ℕ) [NeZero W] (hw : side ≤ W) :
      ∃ (E : PathEquivs (fam W)) (budget cap : ℕ),
        let S : MarkedStage (Site W W) Empty (Site W W) (InitialLabel W) (d+1) :=
          ⟨labelOrder W, initialData r.t b (fam W) E budget cap⟩
        let _ := S.order
        r'.First b S ∧ Incoming S.data C Q 1 r.s₀ := by
    let _ := labelOrder W
    have hf := hgood W (room hw)
    obtain ⟨E, budget₀, cap₀, hprops, hsmooth, hstep⟩ :=
      hdata b hb₁ W (large hw) (hL.guards W (large hw)) (fam W) hf
    obtain ⟨budget, cap, hraise⟩ := RuleRaise.proof (InitialLabel W) W C hC₁
    have hraised := hraise (Site W W) Empty (d+1)
      (initialData r.t b (fam W) E budget₀ cap₀) Cr c₀ cpath P hprops hsmooth
      cDrop cPath Q hCrC hQ hDrop (hDrop'.trans (min_le_left _ _))
      hPath (hPath'.trans (min_le_right _ _))
    let data := initialData r.t b (fam W) E budget cap
    have hstep' : InitialStep data r.t := hstep
    have hi := hincoming W (large hw) data r.t hb₁ hstep'
    have hi' := hi.mono hb₁ hCi.le hCiC (Nat.zero_le Q) le_rfl hs₀
    have hα : r'.α ≤ 1 := hS.history.2.2.2.2.trans (by norm_num)
    exact ⟨E, budget, cap,
      ⟨hraised, stage_inputs hα hf E budget cap hradius hBC hb₁ hC₀ hi', hstep', rfl⟩, hi'⟩
  have matchStages (W W' : ℕ) [NeZero W] [NeZero W'] (hw : side ≤ W) (hw' : side ≤ W')
      (E : PathEquivs (fam W)) (E' : PathEquivs (fam W'))
      (budget cap budget' cap' : ℕ) (same : Bool) :
      r'.FirstMatch (K * (D + 1)) same
        ⟨labelOrder W, initialData r.t b (fam W) E budget cap⟩
        ⟨labelOrder W', initialData r.t b (fam W') E' budget' cap'⟩ := by
    let _ := labelOrder W
    let _ := labelOrder W'
    intro A A' l hA m hm p
    refine ⟨matched_energy (large hw) (large hw') hb₁ hC₀ hs₀ E E' budget cap budget' cap' p,
      fun hl => ?_⟩
    have hF := hgood W (room hw)
    have hF' := hgood W' (room hw')
    exact hmatch k D b B hb₁ hB W W' ((le_max_right _ _).trans hw) ((le_max_right _ _).trans hw')
      (fam W) (fam W') hF.1 hF'.1 (fun j => (hF.2.1 j).2.1) (fun j => (hF'.2.1 j).2.1)
      same (hpairs W W' (room hw) (room hw') same) E E' budget cap budget' cap' A A' l hA hl m hm p
  obtain ⟨E, budget, cap, hN, hIN⟩ := makeStage R hR
  obtain ⟨E', budget', cap', hN', hIN'⟩ := makeStage R' hR'
  refine ⟨⟨labelOrder R, initialData r.t b (fam R) E budget cap⟩,
    ⟨labelOrder R', initialData r.t b (fam R') E' budget' cap'⟩,
    ⟨hN, hN', ⟨hIN, hIN'⟩, ?_, matchStages R R hR hR E E budget cap budget cap true,
      matchStages R' R' hR' hR' E' E' budget' cap' budget' cap' true,
      matchStages R R' hR hR' E E' budget cap budget' cap' false⟩⟩
  have hF' := hgood R' (room hR')
  exact HistoryInitialSymmetry.proof (d+1) hn r.t hL.valid k D b B hb₁ hB R' (large hR')
    (fam R') hF'.1 hF'.2.2.2 E' budget' cap'

private theorem small_cutoff {δ u : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ min (u/4) (1/4)) :
    2 * δ < min u (Real.sqrt (2 * δ)) := by
  have huδ := hδmax.trans (min_le_left _ _)
  have hone : 2 * δ < 1 := by linarith only [hδmax.trans (min_le_right _ _)]
  refine lt_min (by linarith only [huδ, hδ]) (Real.lt_sqrt_of_sq_lt ?_)
  have hmul := mul_lt_mul_of_pos_left hone (show 0 < 2 * δ by positivity)
  nlinarith only [hmul]

end SigmaModel.ClockFirsts

namespace SigmaModel

/-- The paired first stages with uniform constants and exact matching of energy increments. -/
theorem ClockFirsts.proof : ClockFirsts.Stmt := by
  unfold ClockFirsts.Stmt
  intro d hd φ _
  unfold ForLocalTests
  intro pen cut a₂ _ c B aPred cK csp η _ _ _ _ _ _
  refine ⟨1, by norm_num, ?_⟩
  intro ε _ _
  refine ⟨1000001, by omega, ?_⟩
  intro L _ _ _ M M' p Cc ac _ _ _ _ _
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro h kpen _ _ _
  refine ⟨1, 1/2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
  intro ζ τ _ _ _ _
  refine ⟨1, by norm_num, ?_⟩
  intro ν _ _
  refine ⟨1, by norm_num, ?_⟩
  intro T _ _
  refine ⟨1/2, by norm_num, by norm_num, ?_⟩
  intro ω _ _
  refine ⟨1, by norm_num, ?_⟩
  intro σ _ _
  refine ⟨0, 1, by norm_num, ?_⟩
  intro rcut u _ hu _ a₃ _
  refine ⟨0, ?_⟩
  intro mesh _ S _
  refine ⟨min (u/4) (1/4), lt_min (by positivity) (by norm_num), ?_⟩
  intro δ hδ hδmax r _ _ _ _ _ _
    _ _ _ _ _ _
    _ _ _ _ _ _ _
    _ _ _ _ _ _
    _ _ _ hchord _ hcutoff _ hS hL
  refine ClockFirsts.firsts_for_moves (Nat.succ_le_succ hd) r hS hL ?_
  rw [hchord, hcutoff]
  exact ClockFirsts.small_cutoff hδ hδmax

end SigmaModel

