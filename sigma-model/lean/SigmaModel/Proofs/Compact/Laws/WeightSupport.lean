module

public import SigmaModel.Statements.Compact.Tests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Compact weight support and continuity (P2:L891–905, L926–931). -/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLaws

theorem continuous_chord {R n : ℕ} (e : Bond R) :
    Continuous (fun q : Config (Site R R) n => chord q e) := by
  unfold chord
  exact ((continuous_subtype_val.comp (continuous_apply e.1)).sub
    (continuous_subtype_val.comp (continuous_apply e.tip))).norm

theorem isOpen_chart {R n : ℕ} [NeZero R] (τ : ℝ) :
    IsOpen (chart τ : Set (Config (Site R R) n)) := by
  rw [show (chart τ : Set (Config (Site R R) n)) =
    ⋂ e : Bond R, {q | chord q e < τ} by ext q; simp [chart]]
  exact isOpen_iInter_of_finite fun e => isOpen_lt (continuous_chord e) continuous_const

theorem continuous_penalty (f : PassProfile 1 2) (s : ℝ) :
    Continuous (penalty (fun u => 1 - f.f u) s) := by
  have hquot : Continuous (fun u : ℝ => (1 - f.f u) / u) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    by_cases hu : u = 0
    · subst u
      apply continuousAt_const (y := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [IsOpen.mem_nhds isOpen_Iio (show (0 : ℝ) ∈ Set.Iio 1 by norm_num)]
        with v hv
      rw [f.one v hv.le, sub_self, zero_div]
    · exact (continuousAt_const.sub f.smooth.continuous.continuousAt).div
        continuousAt_id hu
  have hg : Continuous (growth (fun u => 1 - f.f u)) := by
    unfold growth
    exact Real.continuous_exp.comp (continuous_const.mul (intervalIntegral.continuous_primitive
      (fun a b => hquot.intervalIntegrable a b) 0))
  unfold penalty
  exact (intervalIntegral.continuous_primitive
    (fun a b => ((hg.comp (continuous_id.div_const s)).sub
      continuous_const).intervalIntegrable a b) 0).comp
        ((continuous_id.pow 2).div_const 2)

theorem continuous_V {R n : ℕ} [NeZero R] (d : Tests) :
    Continuous (d.V : Config (Site R R) n → ℝ) := by
  unfold Tests.V Tests.B
  exact continuous_const.mul (continuous_finsetSum _ fun e _ =>
    (continuous_penalty d.penProfile d.δ).comp (continuous_chord e))

theorem continuous_weightedEnergy {R n : ℕ} [NeZero R] (rate : ℝ) (x : Site R R) :
    Continuous (fun q : Config (Site R R) n => weightedEnergy rate q x) := by
  unfold weightedEnergy
  exact continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_chord e).rpow_const fun _ => Or.inr (by norm_num [p]))

theorem continuous_χ {R n : ℕ} [NeZero R] (d : Tests) (x : Site R R) :
    Continuous (fun q : Config (Site R R) n => d.χ q x) := by
  unfold Tests.χ Tests.Ezero
  refine d.cut.smooth.continuous.comp ((continuous_finsetSum _ fun e _ => ?_).div_const d.T)
  split_ifs
  · exact (continuous_const.mul ((continuous_chord e).rpow_const
      fun _ => Or.inr (by norm_num [p]))).mul
        (continuous_const.sub (d.chordCut.smooth.continuous.comp (continuous_chord e)))
  · exact continuous_const

theorem ecut_lt_iff {R n : ℕ} [NeZero R] (rate t : ℝ)
    (q : Config (Site R R) n) : Ecut rate q < t ↔ ∀ x, weightedEnergy rate q x < t := by
  have : Nonempty (Site R R) := ⟨0⟩
  constructor
  · intro h x
    exact (le_ciSup (Finite.bddAbove_range _) x).trans_lt h
  · intro h
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := weightedEnergy rate q)
    unfold Ecut
    rw [← hx]
    exact h x

theorem isOpen_ecut_lt {R n : ℕ} [NeZero R] (rate t : ℝ) :
    IsOpen {q : Config (Site R R) n | Ecut rate q < t} := by
  rw [show {q : Config (Site R R) n | Ecut rate q < t} =
    ⋂ x : Site R R, {q | weightedEnergy rate q x < t} by
      ext q; simp [ecut_lt_iff]]
  exact isOpen_iInter_of_finite fun x =>
    isOpen_lt (continuous_weightedEnergy rate x) continuous_const

theorem chord_rpow_le_ecut {R n : ℕ} [NeZero R] (rate : ℝ)
    (q : Config (Site R R) n) (e : Bond R) :
    chord q e ^ p ≤ Ecut rate q := by
  have hdist : bondDistance e.1 e = 0 := by simp [bondDistance, siteDist]
  have hs : chord q e ^ p ≤ weightedEnergy rate q e.1 := by
    unfold weightedEnergy
    simpa only [hdist, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using
      (Finset.single_le_sum (s := Finset.univ)
        (f := fun e' : Bond R => Real.exp (-rate * bondDistance e.1 e') * chord q e' ^ p)
        (fun e' _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.mem_univ e))
  exact hs.trans (le_ciSup (Finite.bddAbove_range _) e.1)

end SigmaModel.CompactLaws
