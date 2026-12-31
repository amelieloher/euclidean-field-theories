module

public import SigmaModel.Proofs.Pin.Lag.History
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Statements.Pin.Assembly
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! Smoothness and probability inputs for the lagged Pin estimate, L4643–L4677. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PinLag

/-- Uniform step regularity and positivity on an available history. -/
theorem history_steps {n L J m₀ : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {K : StepRules} {H P Dlog C_L M₀ β Pper : ℝ} {s : StepScales n}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)]
    (hH : 2 ≤ H) {Ag : ℕ → ℝ} (hreg : ∀ j, (K.grid j).IsRegular Ag)
    (history : LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀) :
    ∀ j < J, (K.grid j).IsRegular Ag ∧ 0 < b j := by
  intro j hj
  have hsc := history.1
  refine ⟨hreg j,zero_lt_one.trans_le (Tools.one_le_strength ?_ ?_
    (hsc.2.2.2 j (hj.le.trans history.2.1.le)).1)⟩
  · rw [congrArg StepScales.L hsc.1]
    exact Tools.stiffGamma_nonneg (L := L) hn (by omega)
  · rwa [congrArg StepScales.H hsc.1]

/-- The thresholds for the two smooth local formulas can be chosen after the inverse orders. -/
theorem smooth_data (hPatch : PinPatchTensor.Stmt) {n L : ℕ} [NeZero L]
    (hn : 3 ≤ n) (hL : 2 ≤ L) (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (F : FormClass)
    (K : StepRules) (CL : ℝ) (σ : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hc : 0 < c) (hC : c ≤ C) (Jorder J' : ℕ) (Cjet : ℕ → ℝ) :
    ∃ T : ℝ, ∀ (X : TorusChain) (J m₀ : ℕ)
      (b B : ℕ → ℝ) (β transport C₁ c' G : ℝ)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (D : ℕ → LiftStepData n L),
      m₀ < J → 0 < transport → X.IsCompatible K.grid J →
      (∀ j < J, (K.grid j).IsRegular Ag ∧ 0 < b j) →
      LiftLag.HistoryBounds X b B m₀ T C₁ c' G →
      LiftProductFamily D K φ Ag F σ CL d c C Jorder m₀ Cjet b κ Cfree →
      ∀ k : Fin (J+1), k.val ≤ m₀ →
      PinInputs.SmoothData (X := X) ⟨K.grid,b,β,D,J',transport⟩ k := by
  let Bpoly := max CL 1
  have hBpoly : 0 < Bpoly := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨bs, hbs, patch⟩ := hPatch n L hn hL φ Ag F σ Bpoly d c C hBpoly hc hC
    Jorder J' Cjet
  obtain ⟨_, smooth⟩ := LiftOneSmooth.proof n hn L hL φ Ag F σ Bpoly d c C 2
    hc hC (by norm_num) 0
  obtain ⟨_,bu,_,hbu,smooth⟩ := smooth Jorder Cjet
  refine ⟨max bs bu,?_⟩
  intro X J m₀ b B β transport C₁ c' G κ Cfree D hm htr hcomp hsteps hsc family k hk
  have hmatch (j : ℕ) (hj : j < m₀) := (family j hj).1
  have hperiod (j : ℕ) (hj : j < m₀) : LiftPatchPeriod (D j) X j := by
    refine ⟨?_,?_⟩
    · rw [LiftStepData.grid, (hmatch j hj).1, (hmatch j hj).2.1]
      exact hcomp j (hj.trans hm)
    · rw [(hmatch j hj).2.2.1]
      exact hsc.period j hj.le
  refine ⟨hn,hcomp,⟨Ag,hsteps⟩,htr,?_ ,?_ ,?_⟩
  · intro j hj
    have hj' := hj.trans_le hk
    change 1 < (D j).strength
    rw [(hmatch j hj').2.2.1]
    exact ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hbs).trans_le
      ((le_max_left ..).trans (hsc.strength j hj'.le))
  · intro j hj
    have hj' := hj.trans_le hk
    obtain ⟨hmatch,ho,hu,hl,hs⟩ := family j hj'
    have hb : bu ≤ (D j).strength := by
      rw [hmatch.2.2.1]
      exact (le_max_right ..).trans (hsc.strength j hj'.le)
    exact (smooth (D j) hb ho (hl.mono_poly (le_max_left _ _)) hu hs
      (by rw [hmatch.2.2.1,hmatch.2.2.2.1]; linarith [(hsc.ratio j hj').1])
      (by rw [hmatch.2.2.1,hmatch.2.2.2.1]; exact (hsc.ratio j hj').2)
      X j (hperiod j hj')).1
  · intro j hj
    have hj' := hj.trans_le hk
    obtain ⟨hmatch,ho,hu,hl,hs⟩ := family j hj'
    have hb : bs ≤ (D j).strength := by
      rw [hmatch.2.2.1]
      exact (le_max_left ..).trans (hsc.strength j hj'.le)
    exact patch (D j) hb ho hu (hl.mono_poly (le_max_left _ _)) hs X j
      (hperiod j hj') (by rw [hmatch.2.2.1,hmatch.2.2.2.1]; exact (hsc.ratio j hj').1)
      (by rw [hmatch.2.2.1,hmatch.2.2.2.1]; exact (hsc.ratio j hj').2)

end SigmaModel.PinLag
