module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Compact.Increment.Geometry
import SigmaModel.Proofs.Hist.Data.Closed.HistoryObservationData
import SigmaModel.Proofs.Stiff.ClockEnds.Incoming
import SigmaModel.Proofs.Stiff.HistoryInput.Proof
import SigmaModel.Proofs.Stiff.RuleRaise
import SigmaModel.Statements.Moves.ObservationAssembly

/-!
# ClockSystems, the system of one grid (P2:L1760–1815, L1968–1980, L2440–2463)

The step data of a marked rule family (`HistoryObservationData`) are raised to the constants of
the clock (`RuleRaise`); the incoming history bounds come from `CompactHistoryInput` at the block
rate 1. All constants precede the strength and the grid, so the result is stated in `ForMoves`.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockSystems

variable {d : ℕ}

/-- The data of the observation on one grid at the strength b. -/
structure GridData (r : ClockRules d) (b : ℝ) (a : ObservationMoveInput (d+1)) : Prop where
  legal : a.g.Legal
  side : a.g.L = r.L
  radius : a.j₀ = r.j
  margins : ObservationMargins a r.φ r.t
  allocation : a.A.Bounds
  regular : StepRegular r.t.τ r.csp b r.M r.M' r.p a.I.U a.I.K
  kernel : ∀ x y, |a.I.K x y| ≤ r.B * Real.exp (-2*r.csp*siteDist x y)
  increment : IncrementMatch true r.t.τ 1 r.η r.s₀ a.I.U a.I.U
  centres : ∃ Sstar, CompactCentreEstimates a.g r.φ a.I b r.t.τ r.t.kpen r.t.δ r.t.σ
    r.Cc r.ac r.Ader r.j Sstar a.S

/-- A marked rule family of p.cpt.moves on one grid, at all trial ratios. -/
structure FamilyData (r : ClockRules d) (P : PassConstants r.t.τ) (K : MoveConstants) (b : ℝ)
    (D : ℕ) (a : ObservationMoveInput (d+1)) (base : a.Rules)
    (ratios : ∀ j, (base j).RatioFamily) : Prop where
  range : (D : ℝ) ≤ K.B * (1 + Real.log b) + 1
  continuous : ∀ j, (ratios j).ContinuousJets
  good : ∀ θ ∈ trialRange, a.Good r.φ r.t P.cτ P.cm b θ K.B K.c₀ K.cpath K.cnoise K.k D K.N
    (decide (4 ≤ d+1)) fun j => (ratios j).ruleAt θ

/-- The threshold of `CompactHistoryInput` is below the margin of the rules. -/
private theorem threshold_le {L s : ℕ} (hL : 1000000 < L) (hs : L^2 ≤ s) :
    4 + 2*((s+L-1)/L) ≤ s := by
  have hLs : L ≤ s := (Nat.le_self_pow two_ne_zero L).trans hs
  have hq : (s+L-1)/L * L ≤ s+L-1 := Nat.div_mul_le_self _ _
  have h10 : (s+L-1)/L * 10 ≤ (s+L-1)/L * L := Nat.mul_le_mul_left _ (by omega)
  omega

/-- One marked family gives a system of step data with the properties of p.cpt.history input,
with one order of the labels, one choice of path equivalences, one budget and one cap. -/
theorem exists_system (hd : 2 ≤ d) (r : ClockRules d) (hs : r.Sizes) (ht : r.LocalTests)
    (P : PassConstants r.t.τ) (K : MoveConstants) (hK : K.Positive) :
    ForMoves fun radius C Q cDrop cPath =>
      ∀ b : ℝ, 1 ≤ b → ∀ a : ObservationMoveInput (d+1), GridData r b a →
      ∀ (D : ℕ) (base : a.Rules) (ratios : ∀ j, (base j).RatioFamily),
        FamilyData r P K b D a base ratios →
      ∃ (order : LinearOrder a.g.TestLabel) (equiv : PathEquivs base) (budget cap : ℕ),
        (r.withMoves radius C Q cDrop cPath).System P.cm b a
          ⟨order, base, ratios, equiv, budget, cap⟩ := by
  have hn : 3 ≤ d+1 := by omega
  have hL : 10 ≤ r.L := by have := hs.side.1; omega
  obtain ⟨CD, PD, hCD, hdata⟩ := HistoryObservationData.proof (d+1) hn r.φ hs.bump r.t ht.valid
    P.cτ P.cm r.L hL K.B K.c₀ K.cpath K.cnoise K.k K.N hK.1 hK.2.1 hK.2.2.1
  obtain ⟨CI, PI, hCI, hinput⟩ := CompactHistoryInput.proof (d+1) hn r.φ hs.bump
    r.cK r.csp r.η r.B hs.entry.1 hs.space.1 hs.increment hs.precision.2.1 r.L hL
    hs.side.2.2 r.t ht.valid r.M r.M' r.p hs.regular.2.1 hs.regular.2.2 r.s₀ hs.margin.1
  refine ⟨K.k, max (max CD CI) K.B, max PD PI, min K.c₀ K.cpath,
    hCD.trans ((le_max_left _ _).trans (le_max_left _ _)), lt_min hK.2.1 hK.2.2.1, ?_⟩
  intro radius hradius C hC Q hQ cDrop cPath hDrop hDrop₀ hPath hPath₀ b hb a ha D base ratios
    hfam
  have hCD₀ : CD ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans hC
  have hCI₀ : CI ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans hC
  have hKB : K.B ≤ C := (le_max_right _ _).trans hC
  have hPD₀ : PD ≤ Q := (le_max_left _ _).trans hQ
  have hPI₀ : PI ≤ Q := (le_max_right _ _).trans hQ
  let order : LinearOrder a.g.TestLabel :=
    LinearOrder.lift' (Finite.equivFin a.g.TestLabel) (Finite.equivFin a.g.TestLabel).injective
  have hfine : 3 ≤ a.g.fine := by
    obtain ⟨h3, h2, hle, -⟩ := ha.legal
    exact le_trans (le_trans h3 (Nat.le_mul_of_pos_left _ (by omega))) hle
  have hlocal : a.g.LocalCentres r.t.τ a.j₀ a.S := by
    rw [ha.radius]
    exact ha.centres.elim fun _ h => h.2.1
  obtain ⟨E, budget, cap, hcont, hθ⟩ :=
    hdata b hb D hfam.range a ha.legal ha.side (ht.guards _ hfine) (ht.guards _ ha.legal.1)
      ha.regular.1 hlocal ha.margins base ratios hfam.continuous hfam.good
  obtain ⟨budget', cap', hraise⟩ :=
    RuleRaise.proof a.g.TestLabel a.g.coarse C (hCD.trans hCD₀)
  refine ⟨order, E, budget', cap', ?_⟩
  let r' := r.withMoves radius C Q cDrop cPath
  let T : TrialSystem a := ⟨order, base, ratios, E, budget', cap'⟩
  have hprops : ∀ θ ∈ trialRange,
      (RuleProperties (T.stage r.φ r.t P.cm b θ).data C Q cDrop cPath ∧
        RuleSmooth (T.stage r.φ r.t P.cm b θ).data C Q) ∧
      ObservationStep a.g (T.stage r.φ r.t P.cm b θ).data r.φ r.t a.I.U a.S θ a.A := by
    intro θ hθ'
    obtain ⟨hp, hsm, hstep⟩ := hθ θ hθ'
    exact ⟨hraise a.g.X a.g.Y (d+1) _ CD K.c₀ K.cpath PD hp hsm cDrop cPath Q hCD₀ hPD₀
      hDrop (hDrop₀.trans (min_le_left _ _)) hPath (hPath₀.trans (min_le_right _ _)), hstep⟩
  have hin : ∀ θ ∈ trialRange,
      Hist.Incoming (T.stage r.φ r.t P.cm b θ).data CI PI 1 (4+2*((r.s₀+r.L-1)/r.L)) := by
    intro θ hθ'
    have hstep := (hprops θ hθ').2
    exact hinput a.g ha.legal ha.side (T.stage r.φ r.t P.cm b θ).data a.I hb
      (fun q hq Y => lt_trans (by norm_num) (ha.margins.1 q hq Y)) hstep.1 hstep.2.1
      hstep.2.2.2.1 hstep.2.2.2.2.2.2.1 ha.regular ha.kernel ha.increment
  have hmargin : 4+2*((r.s₀+r.L-1)/r.L) ≤ r.s₀ := threshold_le hs.side.1 hs.margin.1
  have hmono : ∀ α : ℝ, α ≤ 1 → ∀ θ ∈ trialRange,
      Hist.Incoming (T.stage r.φ r.t P.cm b θ).data C Q α r.s₀ := fun α hα θ hθ' =>
    (hin θ hθ').mono hb hCI.le hCI₀ hPI₀ hα hmargin
  refine ⟨hcont, fun θ hθ' => ?_, fun θ hθ' => hmono 1 le_rfl θ hθ'⟩
  have hgood := hfam.good θ hθ'
  refine ⟨(hprops θ hθ').1, ?_, (hprops θ hθ').2, ha.allocation, rfl, ha.centres⟩
  refine ⟨hmono r.α (hs.history.2.2.2.2.trans (by norm_num)) θ hθ', ?_, ?_, ?_⟩
  · intro j
    obtain ⟨-, -, -, -, -, -, hcentre, -, hmoving, -⟩ := hgood.1.2.1 j
    change ((ratios j).ruleAt θ).moving ⊆ ball ((ratios j).ruleAt θ).centre radius
    rw [hcentre]
    exact hmoving.trans (ball_mono_radius _ hradius)
  · exact fun j => (hgood.1.2.1 j).2.2.2.1
  · exact fun h j => MoveRule.PathMaps.mono hKB (((hgood.2.2.1 j).2.2.1 h).1)

end SigmaModel.ClockSystems
