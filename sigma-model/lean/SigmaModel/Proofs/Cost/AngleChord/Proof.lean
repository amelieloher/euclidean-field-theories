module

public import SigmaModel.Statements.Cost.Angles
public import SigmaModel.Proofs.Cost.AngleChord.ParentBounds
public import SigmaModel.Proofs.Cost.AngleChord.PredictionPath
public import SigmaModel.Proofs.Cost.AngleChord.PathEstimate
public import SigmaModel.Proofs.Cost.AngleChord.FinalScale

/-! CostAngleChord.Stmt, L4998 and L5005–L5018.
The degree-one prediction is used with accuracy five. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open CostAngleChord

theorem CostAngleChord.proof_of (prediction : SpinPrediction.Stmt) : CostAngleChord.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₁, hL₁, pred⟩ := prediction n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₂, hL₂, parent⟩ := parent_bounds n hn φ Ag F
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left ..), ?_⟩
  intro L _ hL hdy K A σ hA hr κ Cfree O ε P D M₀ hP hM
  have hL₃ : 3 ≤ L := hL₁.trans ((le_max_left ..).trans hL)
  have hL₂' : 2 ≤ L := by omega
  refine ⟨2, le_rfl, ?_⟩
  intro H hH q hq
  let p : ℕ := 2 * ⌈q⌉₊
  let p' : ℝ≥0 := p
  have hpq : q ≤ (p : ℝ) := by
    dsimp [p]
    push_cast
    linarith [Nat.le_ceil q, Nat.cast_nonneg (α := ℝ) ⌈q⌉₊]
  have hp : 2 ≤ p := by exact_mod_cast hq.trans hpq
  have hp' : (2 : ℝ) ≤ (p' : ℝ) := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    simpa only [p', NNReal.coe_natCast] using hpR
  have hp₁ : (1 : ℝ≥0) ≤ p' := by
    change (1 : ℝ) ≤ (p' : ℝ)
    linarith
  have he : Even p := even_two_mul _
  by_cases hfree : (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧
      IsFreeTower K.grid κ Cfree
  · obtain ⟨Cpar, Ppar, hCpar, hPpar, par⟩ :=
      parent L ((le_max_right ..).trans hL) hdy K A σ κ Cfree hr
        hfree.1 hfree.2.1 hfree.2.2 P D M₀ H hP hM hH p he hp
    obtain ⟨A', A₀, P₀, K', d, Cscore, Cmom, hA', hA₀, hP₀, hCmom, pred⟩ :=
      pred L ((le_max_left ..).trans hL) hdy K A σ hA hr P D H M₀ hP hH hM
        1 5 (by norm_num) (by linarith [(degree_one_exponent hn).2])
    let C := 2 * Cmom p'
    let γ := stiffGamma n L
    let a := (1 + A') * (2 * C + Cpar) + (2 * A' + 2 * γ)
    let c := (1 + A') * C
    have hC : 0 < C := by dsimp [C]; linarith [(hCmom p' hp₁).2]
    have hγ := SpinPredictionBounds.gamma_pos hn hL₂'
    have ha : 0 ≤ a := by dsimp [a, γ]; positivity
    have hc : 0 ≤ c := by dsimp [c]; positivity
    let Cfinal := Real.sqrt ((p : ℝ) - 1) * (a + c) + 3 * c + A' + 4 * γ
    have hCf : 0 ≤ Cfinal := by dsimp [Cfinal, γ]; positivity
    refine ⟨Cfinal, max Ppar P₀, hCf, hPpar.trans_le (le_max_left ..), ?_⟩
    intro Pper hPper
    obtain ⟨Bpar, hBpar, par⟩ := par Pper ((le_max_left ..).trans hPper)
    obtain ⟨b₀, Bmom, hb₀, hBm, pred⟩ := pred Pper ((le_max_right ..).trans hPper)
    let Bmin := max Bpar (max (Bmom p') (2 * M₀ + 2))
    refine ⟨Bmin, hBpar.trans_le (le_max_left ..), ?_⟩
    intro β b B Y s setup J t w _ _ ht hw X had l h hk hBmin margin hshort x
    by_cases hh : h = 0
    · subst h
      simp [TorusChain.liftAncestor, ancestor, Periods.proj_lift]
    have hkN : l + h ≤ s.N := hk.trans had.le
    have hBpar' := (le_max_left Bpar _).trans hBmin
    have hBmom' := (le_max_left (Bmom p') _).trans ((le_max_right Bpar _).trans hBmin)
    have hb₀' := (hBm p' hp₁).trans hBmom'
    have hSpin := SpinMeanSetup.ofRegular setup
    have hstrength : LocChordScales s L P D H M₀ β b B :=
      ⟨rfl, setup.beta_ge, setup.strength_zero, setup.strength⟩
    obtain ⟨_, _, Dpred⟩ := pred β s.N b B Y κ Cfree O ε hSpin.2.1
      setup.form setup.tower setup.step hstrength
    obtain ⟨predData, predD⟩ := Dpred l (by omega)
    obtain ⟨_, tests, moments⟩ := predD (l + h) (by omega) hkN hb₀'
    have hmom := moments t w (had.mono hk) margin p' hp₁ hBmom'
    have hreg (i : ℕ) (hi : i < J) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
      refine ⟨by rw [setup.grid]; exact hr.1, ?_⟩
      exact zero_lt_one.trans_le (Tools.one_le_strength
        (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH (setup.strength i
        (hi.le.trans had.le)).1)
    let z := (X.per l).lift x
    have hparent := par β b B Y hstrength setup.prefix J t w ht hw had
      (l + h) hk hBpar' margin
    obtain ⟨R, hRD, hRr, hRA, hRC, hRpar, hRz, hEnd⟩ :=
      make_path (X := X) (x := z) hn hL₂' hk hp' had.compatible hreg
        (fun i hi => (setup.lawful i (hi.trans_le had.le)).2) Cfree A' (Cmom p')
        Cpar M₀ hA'.le (hCmom p' hp₁).2.le hCpar hM.le
        (fun i hi => (setup.strength i (hi.trans hkN)).2.1)
        (fun i hi => ⟨Tools.one_le_strength (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH
          (setup.strength i (hi.trans hkN)).1, (setup.strength i (hi.trans hkN)).2.2⟩)
        ((le_max_right (Bmom p') _).trans ((le_max_right Bpar _).trans hBmin))
        predData K' tests hmom
        (fun m hm => by
          have hpCast : (p' : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            simp only [p', NNReal.coe_natCast]
          rw [hpCast]
          exact hparent (l + m) (by omega) (ancestor K.grid l z m))
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let : IsProbabilityMeasure μ :=
      (LocHistoryMarginals.proof n hn K.grid Ag b β J X had.compatible hreg).1
    have hch := R.chord_bound
    rw [hRA, hRC, hRpar, hRz, hRr] at hch
    have hB₀ : 1 ≤ B (l + h) := by linarith [
      (le_max_right (Bmom p') _).trans ((le_max_right Bpar _).trans hBmin)]
    have hscale := final_scale hB₀ (by omega : 1 ≤ h) hshort hp'
      ha hc hA'.le hγ.le
    have he' : ENNReal.ofReal q ≤ (p' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hpq
    have hch' : eLpNorm (fun v : X.LocHistory J n =>
        (v ⟨l, by omega⟩ ((X.per l).proj z) : Amb n) -
        v ⟨l + h, by omega⟩ ((X.per (l + h)).proj (ancestor K.grid l z h)))
        (p' : ℝ≥0∞) μ ≤ ENNReal.ofReal (Cfinal * Real.sqrt (h / B (l + h))) := by
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [C, γ, a, c] at hscale
      exact (add_le_add_right hEnd _).trans
        (by simpa only [Cfinal, C, γ, a, c, p', NNReal.coe_natCast] using hscale)
    refine (eLpNorm_le_eLpNorm_of_exponent_le he').trans ?_
    simpa only [z, TorusChain.liftAncestor, Periods.proj_lift] using hch'
  · refine ⟨0, 1, le_rfl, zero_lt_one, ?_⟩
    intro Pper _
    refine ⟨2, one_lt_two, ?_⟩
    intro β b B Y s setup
    exact (hfree ⟨setup.form, setup.base, setup.tower⟩).elim

end SigmaModel
