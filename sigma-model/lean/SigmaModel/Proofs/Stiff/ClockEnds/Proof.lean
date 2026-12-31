module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Stiff.ClockEnds.Incoming
public import SigmaModel.Proofs.Stiff.ClockEnds.Pass
public import SigmaModel.Proofs.Stiff.ClockEnds.Patch
public import SigmaModel.Proofs.Stiff.ChainEnd.LegalGrid
public import SigmaModel.Proofs.Pred.Incoming.ScalarHessian
public import SigmaModel.Proofs.Compact.Increment.Geometry
public import SigmaModel.Proofs.Hist.TerminalData.Closed.HistoryTerminalData
public import SigmaModel.Proofs.Hist.TerminalMatch.Proof
public import SigmaModel.Proofs.Hist.EndSymmetry.Terminal
public import SigmaModel.Proofs.Stiff.TerminalInput.Proof
public import SigmaModel.Proofs.Stiff.RuleRaise
public import SigmaModel.Statements.Moves.ObservationAssembly

/-!
# ClockEnds (P2:L2457–2463, L4573–4582, L5821–5823)

The terminal move families give marked stages on the two tori with common incoming and rule
constants. The reference translations and the aligned patch comparisons use the same stage data.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Pred SigmaModel.Stiff

namespace SigmaModel.ClockEnds

noncomputable section

variable {d : ℕ} {r : ClockRules d}

private theorem pass_energy (hs : r.Sizes) (ht : r.LocalTests) {R : ℕ} [NeZero R]
    (hR : 3 ≤ R) (q : Config (Site R R) (d+1))
    (hp : ∀ e, 0 < terminalPass r.t.mesh 8 r.a₂ r.cut q e) :
    Ecut r.t.rate q < r.t.T / 2 := by
  have hm : 0 < r.t.mesh := by have := ht.mesh; omega
  have ha : 2 * r.a₂ ≤ r.a₃ := by linarith [hs.chords.1, hs.chords.2]
  exact (ht.small R hR q fun e =>
    (chord_lt_of_terminalPass_pos hm (by norm_num) hs.chords.1.le (hp e)).le.trans
      (div_le_div_of_nonneg_right ha (Nat.cast_nonneg _))).2

private theorem rate_le (hs : r.Sizes) : r.α ≤ min 1 (min r.csp r.η) / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact le_min (by linarith [hs.history.2.2.2.2])
    (le_min (by linarith [hs.history.2.2.2.1])
      (by linarith [hs.history.2.2.1, hs.increment]))

private theorem terminal_decay (hn : 3 ≤ d+1) (hs : r.Sizes) (ht : r.LocalTests)
    (hp : r.Predictions) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, ∀ (R : ℕ) [NeZero R], 3 ≤ R → r.L*r.L+3*r.L ≤ R →
    ∀ (k : ℕ) (κ : Lattice → ℝ) (U : Config (Site R R) (d+1) → ℝ)
      (Q : Matrix (Site R R) (Site R R) ℝ),
      ReferenceBound r.F r.h r.CL b κ (r.κ₀ k) →
      StripBound r.L r.α r.A r.E r.cK Q (planeFold R (convKer κ)) →
      StepRegular r.t.τ r.csp b r.M r.M' r.p U Q →
      ∀ x y, |Q x y| ≤ r.B * Real.exp (-2*r.csp*siteDist x y) := by
  obtain ⟨b₀, hb₀, hp⟩ := hp
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb R _ hR hsize k κ U Q hbound hstrip hreg
  have hL : 2 ≤ r.L := by have := hs.side.1; omega
  obtain ⟨c, hc, hg⟩ := ChainEnd.exists_legalGrid r.L R hL hsize
  have hsym := CutScalarHessian.proof (d+1) R hn hR r.t.τ ht.valid.2.2.2.2.1 U Q
    hreg.1 hreg.2.1 hreg.2.2.1
  exact (hp b hb _ hg rfl k κ Q hbound hsym.1 hsym.2 hstrip).1.2.2.2

private theorem match_margin {D J P : ℕ} {B C b : ℝ} (hB : 1 ≤ B) (hb : 1 ≤ b)
    (hD : (D : ℝ) ≤ B * (1 + Real.log b) + 1)
    (hC : (J : ℝ) * (B + 2) ≤ C) (hP : 1 ≤ P) :
    J * (D + 1) ≤ ⌈logarithmic C P b⌉₊ := by
  have hbase : 1 ≤ 1 + Real.log b := le_add_of_nonneg_right (Real.log_nonneg hb)
  have hC₀ : 0 ≤ C := (mul_nonneg (Nat.cast_nonneg J) (by linarith)).trans hC
  have hpow : 1 + Real.log b ≤ (1 + Real.log b) ^ P := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase hP
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    (J : ℝ) * ((D : ℝ) + 1) ≤ J * ((B + 2) * (1 + Real.log b)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg J)
    _ = (J * (B + 2)) * (1 + Real.log b) := by ring
    _ ≤ logarithmic C P b := mul_le_mul hC hpow (by linarith) hC₀
    _ ≤ _ := Nat.le_ceil _

private theorem mark_stage {K : MoveConstants} {R D : ℕ} [NeZero R] [LinearOrder (Bond R)]
    {b : ℝ} {U : Config (Site R R) (d+1) → ℝ}
    {rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs (d+1)}
    (E : PathEquivs rules) (budget cap : ℕ)
    (hgood : TerminalRuleGood r.t U r.cut r.a₂ b K.B K.c₀ K.cpath K.k D K.N
      (decide (4 ≤ d+1)) rules)
    (hR : K.k ≤ r.radius) (hB : K.B ≤ r.Cmove)
    (hprops : RuleProperties (terminalData r.t U b rules E budget cap)
      r.Cmove r.Pmove r.cDrop r.cPath)
    (hsmooth : RuleSmooth (terminalData r.t U b rules E budget cap) r.Cmove r.Pmove)
    (hstep : TerminalStep (terminalData r.t U b rules E budget cap) r.t U r.a₂ r.cut)
    (hin : Hist.Incoming (terminalData r.t U b rules E budget cap)
      r.Cmove r.Pmove r.α r.s₀) :
    r.Last b U ⟨inferInstance, terminalData r.t U b rules E budget cap⟩ := by
  refine ⟨⟨hprops, hsmooth⟩, ⟨hin, ?_, ?_, ?_⟩, hstep, rfl⟩
  · intro j
    obtain ⟨_, _, _, _, _, _, hcentre, _, hmoving, _⟩ := hgood.1.2.1 j
    change (rules j).moving ⊆ ball (rules j).centre r.radius
    rw [hcentre]
    exact hmoving.trans (ball_mono_radius _ hR)
  · exact fun j => (hgood.1.2.1 j).2.2.2.1
  · exact fun h j => MoveRule.PathMaps.mono hB (((hgood.2.1 j).2.2.1 h).1)

private abbrev bondOrder (R : ℕ) [NeZero R] : LinearOrder (Bond R) :=
  LinearOrder.lift' (Finite.equivFin (Bond R)) (Finite.equivFin (Bond R)).injective

end
end SigmaModel.ClockEnds

namespace SigmaModel

open ClockEnds

/-- The terminal rules at every level of the actual and reference tori. -/
theorem ClockEnds.proof : ClockEnds.Stmt := by
  intro d hd r hs ht hp K hK hfamily
  have hn : 3 ≤ d+1 := by omega
  obtain ⟨CI, PI, hCI, hinput⟩ := TerminalHistoryInput.proof (d+1) hn r.cK r.csp r.η r.B
    hs.entry.1 hs.space.1 hs.increment hs.precision.2.1 r.t ht.valid
    r.M r.M' r.p hs.regular.2.1 hs.regular.2.2 r.s₀
  obtain ⟨CD, PD, hCD, hdata⟩ := HistoryTerminalData.proof (d+1) hn r.t ht.valid r.cut r.a₂
    hs.chords.1 K.B K.c₀ K.cpath K.k K.N hK.1 hK.2.1 hK.2.2.1
  obtain ⟨J, hJ, hmatch⟩ := HistoryTerminalMatch.proof (d+1) hn r.t ht.valid r.cut r.a₂
    hs.chords.1
  let C₀ := max (max CD CI) (max K.B ((J : ℝ) * (K.B + 2)))
  let P₀ := max (max PD PI) 1
  let c₀ := min K.c₀ K.cpath
  have hCD₀ : CD ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hCI₀ : CI ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hKB₀ : K.B ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hJ₀ : (J : ℝ) * (K.B + 2) ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hPD₀ : PD ≤ P₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hPI₀ : PI ≤ P₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨K.k, C₀, P₀, c₀, hCD.trans hCD₀, lt_min hK.2.1 hK.2.2.1, ?_⟩
  intro radius hradius C hC P hP cDrop cPath hDrop hDrop₀ hPath hPath₀
  let r' := r.withMoves radius C P cDrop cPath
  have hC₁ : 1 ≤ C := (hCD.trans hCD₀).trans hC
  obtain ⟨bP, hbP, hdecay⟩ := terminal_decay hn hs ht hp
  obtain ⟨bF, BF, m, hbF, hBF, hfamily⟩ := hfamily
  let B₀ : ℝ := max BF (max (J : ℝ) ((r.L*r.L+3*r.L : ℕ) : ℝ))
  have hB₀ : 0 < B₀ := hBF.trans_le (le_max_left _ _)
  change r'.Ends
  refine ⟨max bF bP, B₀, m, hbF.trans (le_max_left _ _), hB₀, ?_⟩
  intro R R' _ _ hR hRR' hmesh b hb hroom k U Q U' Q' κ hlevel
  have hbF' := (le_max_left bF bP).trans hb
  have hbP' := (le_max_right bF bP).trans hb
  have hb₁ := hbF.trans hbF'
  have hbase : 1 ≤ 1 + Real.log b := le_add_of_nonneg_right (Real.log_nonneg hb₁)
  have hBroom : B₀ ≤ (R : ℝ) :=
    (le_mul_of_one_le_right hB₀.le (one_le_pow₀ hbase)).trans hroom
  have hRF : BF * (1 + Real.log b) ^ m ≤ (R : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)).trans hroom
  have hgrid : r.L*r.L+3*r.L ≤ R := (Nat.cast_le (α := ℝ)).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBroom))
  have hJR : J ≤ R := (Nat.cast_le (α := ℝ)).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hBroom))
  have hRR : R ≤ R' := by omega
  have hR' := hR.trans hRR
  have hQ := hdecay b hbP' R hR hgrid k κ U Q hlevel.bound hlevel.strip hlevel.actual.1
  have hstrip' : StripBound r.L r.α r.A r.E r.cK Q' (planeFold R' (convKer κ)) := by
    intro x y
    rw [hlevel.kernel, sub_self, abs_zero]
    have hA : 0 ≤ r.A := hs.strip.1.le
    have hE : 0 ≤ r.E := hs.strip.2.1.le
    unfold stripWeight
    positivity
  have hQ' := hdecay b hbP' R' hR' (hgrid.trans hRR) k κ U' Q' hlevel.bound
    hstrip' hlevel.reference.1
  have hlevel₀ : r.Level k b U Q U' Q' κ :=
    ⟨hlevel.actual, hlevel.reference, hlevel.symmetry, hlevel.pair, hlevel.bound, hlevel.kernel,
      hlevel.strip, hlevel.affine, hlevel.jets, hlevel.first⟩
  obtain ⟨D, rules, rules', hrules⟩ :=
    hfamily R R' hR hRR' hmesh b hbF' hRF k U Q U' Q' κ hlevel₀
  have build : ∀ (W : ℕ) [NeZero W] [LinearOrder (Bond W)], 3 ≤ W →
      ∀ (V : Config (Site W W) (d+1) → ℝ) (S : Matrix (Site W W) (Site W W) ℝ),
      StepRegular r.t.τ r.csp b r.M r.M' r.p V S →
      IncrementMatch true r.t.τ 1 r.η r.s₀ V V →
      (∀ x y, |S x y| ≤ r.B * Real.exp (-2*r.csp*siteDist x y)) →
      ∀ rules : Bond W → MoveRule (Site W W) Empty (Site W W) id noObs (d+1),
      TerminalRuleGood r.t V r.cut r.a₂ b K.B K.c₀ K.cpath K.k D K.N (decide (4 ≤ d+1)) rules →
      ∃ (E : PathEquivs rules) (budget cap : ℕ),
        r'.Last b V ⟨inferInstance, terminalData r.t V b rules E budget cap⟩ := by
    intro W _ _ hW V S hreg hinc hS moves hgood
    obtain ⟨E, budget, cap, hdprop, hdsmooth, hstep⟩ :=
      hdata b hb₁ D hrules.range W hW (ht.guards W hW) (pass_energy hs ht hW) V hreg.1 moves hgood
    obtain ⟨budget', cap', hraise⟩ := RuleRaise.proof (Bond W) W C hC₁
    let data := terminalData r.t V b moves E budget cap
    obtain ⟨hprop, hsmooth⟩ := hraise (Site W W) Empty (d+1) data CD K.c₀ K.cpath PD
      hdprop hdsmooth cDrop cPath P (hCD₀.trans hC) (hPD₀.trans hP)
      hDrop (hDrop₀.trans (min_le_left _ _)) hPath (hPath₀.trans (min_le_right _ _))
    have hstep' : TerminalStep (terminalData r.t V b moves E budget' cap') r.t V r.a₂ r.cut :=
      hstep
    have hin := hinput W hW (terminalData r.t V b moves E budget' cap') V S r.a₂ r.cut
      hb₁ hstep' hreg hS hinc
    exact ⟨E, budget', cap', mark_stage (r := r') E budget' cap' hgood hradius
      (hKB₀.trans hC) hprop hsmooth hstep'
      (hin.mono hb₁ hCI.le (hCI₀.trans hC) (hPI₀.trans hP) (rate_le (r := r) hs) le_rfl)⟩
  let : LinearOrder (Bond R) := bondOrder R
  let : LinearOrder (Bond R') := bondOrder R'
  obtain ⟨E, budget, cap, hlast⟩ :=
    build R hR U Q hlevel.actual.1 hlevel.actual.2 hQ rules hrules.actual
  obtain ⟨E', budget', cap', hlast'⟩ :=
    build R' hR' U' Q' hlevel.reference.1 hlevel.reference.2 hQ' rules' hrules.reference
  refine ⟨_, _, hlast, hlast', ?_, ?_⟩
  · exact HistoryTerminalSymmetry.proof (d+1) hn r.t ht.valid r.cut r.a₂ hs.chords.1 K.k D
      b K.B hb₁ hK.1 R' hR' hmesh U' hlevel.symmetry rules' hrules.reference.1 hrules.symmetric
      E' budget' cap'
  · intro A A' l hA hl m' hm' haligned
    let patch := RulePatchMap.ofNoObservations noObs noObs m'
    refine ⟨patch, hmatch K.k D b K.B hb₁ hK.1 R R' hJR (hJR.trans hRR) U U' rules rules'
      hrules.actual.1 hrules.reference.1 (fun h => ⟨?_, ?_⟩) hrules.matched
      E E' budget cap budget' cap' A A' l hA ?_ m' hm' haligned patch⟩
    · exact fun j => ((hrules.actual.2.1 j).2.2.1 h).1
    · exact fun j => ((hrules.reference.2.1 j).2.2.1 h).1
    · have hmargin := match_margin hK.1 hb₁ hrules.range (hJ₀.trans hC)
        ((le_max_right _ _ : 1 ≤ P₀).trans hP)
      change 10 * (⌈logarithmic C P b⌉₊ + r.s₀ + 1) ≤ l at hl
      omega

end SigmaModel
