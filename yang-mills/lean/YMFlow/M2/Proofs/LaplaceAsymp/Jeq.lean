module

public import YMFlow.Paper.Defs.Formal
public import YMFlow.M1.Defs.Event
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.SUChart.SUChart09

/-!
# `Y_j` does not depend on the chart

Two charts have the same density near `0` (`J_eq_of_chart`), and `Y_j` reads `J` only through its Taylor
coefficients at `0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Filter Topology

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem logJ_germ (H H' : HaarChart N) (X : Lie N) :
    (fun s : ℝ => Real.log (H.J (s • X) / H.J 0)) =ᶠ[𝓝 0]
      fun s => Real.log (H'.J (s • X) / H'.J 0) := by
  have hm : 0 < min H.r H'.r := lt_min H.r_pos H'.r_pos
  have hc : Continuous fun s : ℝ => s • X := continuous_id.smul continuous_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖s • X‖ < min H.r H'.r := by
    have := hc.continuousAt (x := 0)
    simp only [ContinuousAt, zero_smul] at this
    exact this.eventually (Metric.ball_mem_nhds _ hm) |>.mono fun s hs => by
      simpa [dist_zero_right] using hs
  filter_upwards [hev] with s hs
  rw [Lib.SUChart.J_eq_of_chart H H' hs, Lib.SUChart.J_eq_of_chart H H' (by simpa using hm)]

theorem torusYj_chart (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H H' : HaarChart N) {Lc Lf : ℕ+} (j : ℕ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : torusYj K W H j A B = torusYj K W H' j A B := by
  unfold torusYj
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold taylorCoeff
  rw [(logJ_germ H H' (A e.1)).iteratedDeriv_eq]

theorem torusCumSum_chart (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H H' : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    torusCumSum K W H Lf j B = torusCumSum K W H' Lf j B := by
  unfold torusCumSum
  simp only [torusYj_chart K W H H']

theorem torusPj_chart (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H H' : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H Lf j B = torusPj K W H' Lf j B := by
  unfold torusPj
  simp only [torusCumSum_chart K W H H']

end YMFlow.M2.Proofs.LaplaceAsymp
