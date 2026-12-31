module

public import SigmaModel.Proofs.Cal.ScalarBump.Symmetry
public import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# Rotations and block translations of one reverse step on a grid

For `CalScalarBump`; P2:L5016–5018, P2:L1769, P2:L2993.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist
open scoped ENNReal

theorem chart_le {R n : ℕ} {τ τ' : ℝ} (h : τ ≤ τ') {q : Config (Site R R) n} (hq : q ∈ chart τ) :
    q ∈ chart τ' :=
  fun e => (hq e).trans_le h

/-- The data of one observation of the reference chain which the symmetries read. -/
structure StepFacts {n : ℕ} (g : Grid) [LinearOrder g.TestLabel]
    (φ : ℝ → ℝ) (t : Tests) (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (d : StepData g.X g.Y g.Y g.TestLabel n) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) : Prop where
  three_le : 3 ≤ n
  legal : g.Legal
  guard : ∀ [NeZero g.coarse], CutoffGuards (R := g.coarse) (n := n) t
  props : ∀ [NeZero g.coarse], RuleProperties d C P c₀ cPath
  smooth : ∀ [NeZero g.coarse], RuleSmooth d C P
  observation : ∀ [NeZero g.fine] [NeZero g.coarse],
    ∃ θ a, ObservationStep g d φ t U S θ a

namespace StepFacts

variable {n : ℕ} {g : Grid} [LinearOrder g.TestLabel] {φ : ℝ → ℝ} {t : Tests}
  {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n}
  {d : StepData g.X g.Y g.Y g.TestLabel n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- Rotations carry the reverse step to itself. -/
theorem rotation [NeZero g.fine] [NeZero g.coarse] (F : StepFacts g φ t U S d C P c₀ cPath)
    (b : ℝ) (hrot : ∀ j, (d.rules j).RotationEquivariant) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hU : ∀ q ∈ chart t.τ, U (rotConfig a q) = U q)
    (hS : ∀ W ∈ chart (4 * t.τ), S (rotConfig a W) = rotConfig a (S W))
    (V : Config g.Y n) (hV : V ∈ chart t.τ) :
    (g.reverseJoint φ t b U S (d.weights ∅) (rotConfig a V)).map
        (fun z => (d.weights ∅).undo z.1 z.2) =
      ((g.reverseJoint φ t b U S (d.weights ∅) V).map
        (fun z => (d.weights ∅).undo z.1 z.2)).map (rotConfig a) := by
  have hd := F.props
  have hsm := F.smooth
  have hg := F.legal
  have hτ : 0 < t.τ := F.guard.1.2.2.2.2.1
  obtain ⟨_, _, hobs⟩ := F.observation
  have hnorm := HistoryNormalisation.proof n F.three_le C P c₀ cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd
    hsm ∅ MeasurableSet.empty
  have := hnorm.1
  obtain ⟨-, -, -, hchart, -, hout, hen, -, hcutx, hcuty, -⟩ := hobs
  have hSrot (W : Config g.Y n) (hW : W ∈ chart t.τ) :
      S (rotConfig a W) = rotConfig a (S W) := hS W (chart_le (by linarith) hW)
  have hc (x : State g.X g.Y n) :
      x ∈ d.chart ↔ (rotConfig a x.1, rotConfig a x.2) ∈ d.chart := by
    rw [hchart]
    exact (chart_rot a t.τ x.1).symm
  have ho (x : State g.X g.Y n) :
      x ∈ d.output ↔ (rotConfig a x.1, rotConfig a x.2) ∈ d.output := by
    rw [hout]
    change (Ecut t.rate x.2 < 8 * t.T ∧ _) ↔ (Ecut t.rate (rotConfig a x.2) < 8 * t.T ∧ _)
    rw [Ecut_rot]
    refine and_congr_right fun h => ?_
    have hx : x.2 ∈ chart t.τ := DelPairedReverse.chart_of_Ecut F.guard.1 F.guard.2.1 h
    rw [hSrot x.2 hx]
    simp only [residual_rot]
  have he (x : State g.X g.Y n) (hx : x ∈ d.chart) :
      d.energy (rotConfig a x.1, rotConfig a x.2) = d.energy x := by
    rw [hen x hx, hen _ ((hc x).1 hx)]
    rw [hchart] at hx
    simp only [Grid.Aincoming, Grid.Wzero, Grid.Nzero, noise_rot, V_rot]
    rw [hU x.1 hx]
  have hcut (z : g.X ⊕ g.Y) (x : State g.X g.Y n) (hx : x ∈ d.chart) :
      d.cutoff z (rotConfig a x.1, rotConfig a x.2) = d.cutoff z x := by
    have hx' := (hc x).1 hx
    cases z with
    | inl z => rw [hcutx z x hx, hcutx z _ hx', chi_rot]
    | inr z => rw [hcuty z x hx, hcuty z _ hx', noise_rot]
  have hsym := (HistoryRotation.proof n F.three_le C P c₀ cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd
    hsm hrot a hc ho he hcut).2
  have hmem (q : Config g.X n) (hq : q ∈ chart t.τ) : (q, V) ∈ d.chart := by
    rw [hchart]
    exact hq
  have h := observation_symm (g := g) φ t b U S (d.weights ∅) hnorm.2.2.1 hnorm.2.2.2.1
    (HistoryRotation.configEquiv g.X a) (rotConfig a) V
    (HistoryRotation.preserving_config g.X a)
    (fun q => by rw [HistoryRotation.coe_configEquiv]; exact chart_rot a t.τ q)
    (fun q hq => by
      rw [HistoryRotation.coe_configEquiv]
      have hZ : (d.weights ∅).Z (rotConfig a q, rotConfig a V) = (d.weights ∅).Z (q, V) :=
        (hsym (q, V) (hmem q hq)).1
      unfold Grid.regularIntegrand
      rw [hSrot V hV, hU q hq, hZ]
      simp only [Grid.Wzero, noise_rot, Tests.Dres, residual_rot])
    (fun q hq => by
      rw [HistoryRotation.coe_configEquiv]
      exact (hsym (q, V) (hmem q hq)).2)
  rw [HistoryRotation.coe_configEquiv] at h
  exact h

/-- Block translations carry the reverse step to itself. -/
theorem translation [NeZero g.fine] [NeZero g.coarse] (F : StepFacts g φ t U S d C P c₀ cPath)
    (b : ℝ) (c : g.Y) (c' : g.X) (Sm : StepSymmetry d) (hSm : Sm.Valid d)
    (hfine : ∀ x, Sm.fine x = x + -c') (hobsv : ∀ y, Sm.observation y = y + -c)
    (hQ : ∀ Y x, g.Q φ (Y + c) (x + c') = g.Q φ Y x)
    (hU : ∀ q ∈ chart t.τ, U (shift c' q) = U q)
    (hS : ∀ W ∈ chart (4 * t.τ), S (shift c W) = shift c' (S W))
    (V : Config g.Y n) (hV : V ∈ chart t.τ) :
    (g.reverseJoint φ t b U S (d.weights ∅) (shift c V)).map
        (fun z => (d.weights ∅).undo z.1 z.2) =
      ((g.reverseJoint φ t b U S (d.weights ∅) V).map
        (fun z => (d.weights ∅).undo z.1 z.2)).map (shift c') := by
  have hd := F.props
  have hsm := F.smooth
  have hg := F.legal
  have hτ : 0 < t.τ := F.guard.1.2.2.2.2.1
  obtain ⟨_, _, hobs⟩ := F.observation
  have hnorm := HistoryNormalisation.proof n F.three_le C P c₀ cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd
    hsm ∅ MeasurableSet.empty
  have := hnorm.1
  obtain ⟨-, -, -, hchart, -⟩ := hobs
  have hfs (x : g.X) : Sm.fine.symm x = x + c' :=
    Sm.fine.symm_apply_eq.2 (by rw [hfine, add_neg_cancel_right])
  have hos (y : g.Y) : Sm.observation.symm y = y + c :=
    Sm.observation.symm_apply_eq.2 (by rw [hobsv, add_neg_cancel_right])
  have hsym := (HistorySymmetry.proof n F.three_le C P c₀ cPath
    hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 _ _ _ d hd hsm Sm hSm).2
  have hmem (q : Config g.X n) (hq : q ∈ chart t.τ) : (q, V) ∈ d.chart := by
    rw [hchart]
    exact hq
  have hact (q : Config g.X n) : Sm.act d (q, V) = (shift c' q, shift c V) :=
    Prod.ext (funext fun x => congrArg q (hfs x)) (funext fun y => congrArg V (hos y))
  have hScomm : S (shift c V) = shift c' (S V) := hS V (chart_le (by linarith) hV)
  have hmean (q : Config g.X n) (Y : g.Y) :
      g.mean φ (shift c' q) Y = g.mean φ q (Y + c) := by
    unfold Grid.mean
    refine Fintype.sum_equiv (Equiv.addRight c') _ _ fun x => ?_
    change g.Q φ Y x • (q (x + c') : Amb n) = g.Q φ (Y + c) (x + c') • (q (x + c') : Amb n)
    rw [hQ]
  have hnoise (q : Config g.X n) (Y : g.Y) :
      g.noiseChord φ (shift c' q) (shift c V) Y = g.noiseChord φ q V (Y + c) := by
    unfold Grid.noiseChord
    rw [hmean]
    rfl
  have hW (q : Config g.X n) : g.Wzero φ (shift c' q) (shift c V) = g.Wzero φ q V := by
    unfold Grid.Wzero
    simp only [hnoise]
    exact Equiv.sum_comp (Equiv.addRight c) (fun Y => g.noiseChord φ q V Y ^ 2 / 2)
  have hres (q W : Config g.X n) (x : g.X) :
      residualChord (shift c' q) (shift c' W) x = residualChord q W (x + c') := rfl
  have hD (q W : Config g.X n) : t.Dres (shift c' q) (shift c' W) = t.Dres q W := by
    unfold Tests.Dres
    simp only [hres]
    exact congrArg _ (Equiv.sum_comp (Equiv.addRight c')
      (fun x => t.B (t.kpen * t.δ) (residualChord q W x)))
  have hprod (q W : Config g.X n) :
      ∏ x, t.ξ (residualChord (shift c' q) (shift c' W) x) = ∏ x, t.ξ (residualChord q W x) := by
    simp only [hres]
    exact Equiv.prod_comp (Equiv.addRight c') (fun x => t.ξ (residualChord q W x))
  have h := observation_symm (g := g) φ t b U S (d.weights ∅) hnorm.2.2.1 hnorm.2.2.2.1
    (shiftEquiv n c') (shift c) V (preserving_shift (n := n) (R := g.fine) c')
    (fun q => by rw [shiftEquiv_apply]; exact chart_shift _ t.τ q)
    (fun q hq => by
      rw [shiftEquiv_apply]
      have hZ : (d.weights ∅).Z (shift c' q, shift c V) = (d.weights ∅).Z (q, V) := by
        have h := (hsym (q, V) (hmem q hq)).1
        rw [hact] at h
        exact h
      unfold Grid.regularIntegrand
      rw [hScomm, hW, hD, hprod, hU q hq, hZ])
    (fun q hq => by
      have h := (hsym (q, V) (hmem q hq)).2
      rw [hact] at h
      rw [shiftEquiv_apply]
      refine Eq.trans ?_ h
      congr 1
      funext p x
      rw [shiftEquiv_apply]
      exact (congrArg p (hfs x)).symm)
  refine h.trans ?_
  congr 1
  funext p
  exact shiftEquiv_apply _ p

end StepFacts

end SigmaModel.CalScalarBump
