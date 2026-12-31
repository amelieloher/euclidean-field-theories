module

public import YMFlow.M1.Proofs.Pointwise.HFlow2
public import YMFlow.M1.Proofs.Pointwise.RowsConv
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N} {R : Type} [DecidableEq R] [Fintype (Link R)]
  {I : Type} (d : RowData R N I) {T Ups H : Field R (SU N) → ℝ} {γ : ℝ}

theorem ups_chart (hΥ : ∀ U, Ups U = T U - H U + H 1) (U : Field R (SU N)) :
    chart Ups Finset.univ U =
      fun a => chart T Finset.univ U a - chart H Finset.univ U a + H 1 := by
  funext a
  unfold chart
  rw [hΥ]

theorem ups_isCk (hL : LogOK N c₁ L) (hN : N ≠ 0)
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (hr : EnergyRep H γ)
    (hΥ : ∀ U, Ups U = T U - H U + H 1) : IsCk 6 Ups Finset.univ := by
  intro U
  rw [ups_chart hΥ U]
  have h1 : ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart T Finset.univ U) 0 := d.chart_ck hL hN hT U
  have h2 : ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart H Finset.univ U) 0 :=
    (hr.isCk U).of_le (by norm_cast)
  have := (h1.sub h2).add (contDiffAt_const (c := H 1))
  exact_mod_cast this

theorem ups_curve (hL : LogOK N c₁ L) (hN : N ≠ 0)
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (hr : EnergyRep H γ) (hγ : 0 ≤ γ) {Bm : ℝ}
    (hB : ∀ V : SU N, ‖iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (hΥ : ∀ U, Ups U = T U - H U + H 1) (U : Field R (SU N)) (A : Field R (Lie N)) :
    ContDiff ℝ 2 (fun t : ℝ => Ups (expMul (t • A) U)) ∧
      ∀ s, -((d.B 2 + γ * Bm) * ∑ e, ‖A e‖ ^ 2) ≤
        iteratedDeriv 2 (fun t : ℝ => Ups (expMul (t • A) U)) s := by
  obtain ⟨hc1, hb1⟩ := d.curve_bound hL hN hT U A
  obtain ⟨hc2, hb2⟩ := hr.curve hγ hB U A
  have e : (fun t : ℝ => Ups (expMul (t • A) U)) =
      fun t => H 1 + (T (expMul (t • A) U) - H (expMul (t • A) U)) := by
    funext t; rw [hΥ]; ring
  rw [e]
  refine ⟨contDiff_const.add (hc1.sub hc2), fun s => ?_⟩
  rw [iteratedDeriv_const_add (by norm_num),
    iteratedDeriv_fun_sub (hc1.contDiffAt) (hc2.contDiffAt)]
  have := (abs_le.1 (hb1 s)).1
  have h2 := hb2 s
  nlinarith [this, h2]

theorem ups_derivX (hL : LogOK N c₁ L) (hN : N ≠ 0)
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (hr : EnergyRep H γ)
    (hΥ : ∀ U, Ups U = T U - H U + H 1) (U : Field R (SU N)) {i : ℕ} (hi1 : 1 ≤ i) (hi6 : i ≤ 6)
    (At : Fin i → Lib.Misc.Eb R N) :
    derivX Ups Finset.univ U i At =
      iteratedFDeriv ℝ i (chart T Finset.univ U) 0 At - derivX H Finset.univ U i At := by
  have h1 : ContDiffAt ℝ i (chart T Finset.univ U) 0 :=
    (d.chart_ck hL hN hT U).of_le (by exact_mod_cast hi6)
  have h2 : ContDiffAt ℝ i (chart H Finset.univ U) 0 :=
    (hr.isCk U).of_le (by exact_mod_cast le_top)
  unfold derivX
  rw [ups_chart hΥ U, Lib.Taylor.iteratedFDeriv_add_const_at (by omega) (h1.sub h2)]
  exact congrArg (fun T => T At) (iteratedFDeriv_sub_apply h1 h2)

end YMFlow.M1.Pointwise
