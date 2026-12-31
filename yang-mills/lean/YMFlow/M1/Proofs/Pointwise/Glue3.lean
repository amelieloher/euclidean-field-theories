module

public import YMFlow.M1.Proofs.Pointwise.Glue2
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}
variable {R : Type} [DecidableEq R] [Fintype (Link R)]

namespace RowData

variable {I : Type} (d : RowData R N I)

/-- The derivatives of the sum of the row terms in directions supported on a set `E0` of links. -/
theorem deriv_bound (hL : LogOK N c₁ L) (hN : N ≠ 0) {T : Field R (SU N) → ℝ}
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (U : Field R (SU N)) {i : ℕ}
    (hi1 : 1 ≤ i) (hi6 : i ≤ 6) (At : Fin i → Lib.Misc.Eb R N) (hA : ∀ l e, ‖At l e‖ ≤ 1)
    (E0 : Finset (Link R))
    (hA0 : ∀ l (e : ↥(Finset.univ : Finset (Link R))), e.1 ∉ E0 → At l e = 0) :
    |iteratedFDeriv ℝ i (chart T Finset.univ U) 0 At| ≤ E0.card * d.B i := by
  have e : chart T Finset.univ U = fun a => ∑' t, chart (d.F t) Finset.univ U a :=
    funext fun a => (hT _).tsum_eq.symm
  have h0 : (0 : Lib.Misc.Eb R N) ∈ Metric.ball (0 : Lib.Misc.Eb R N) 1 := Metric.mem_ball_self one_pos
  have hs := ser_chart_summable hL hN d.X d.F d.dep d.ck d.m d.m_summable
    (fun t U l hl => d.hM t U hl) U 0 (by simp) i hi6
  have hd := (ser_chart hL hN d.X d.F d.dep d.ck d.m d.m_summable
    (fun t U l hl => d.hM t U hl) U).2 0 h0 i hi6
  rw [e, hd, ContinuousMultilinearMap.tsum_eval hs, ← Real.norm_eq_abs]
  have hg : HasSum (fun t => ∑ e ∈ E0, (if e ∈ d.X t then d.sd t i else 0))
      (∑ e ∈ E0, ∑' t, (if e ∈ d.X t then d.sd t i else 0)) :=
    hasSum_sum fun e _ => (d.sum_le e i hi6).1.hasSum
  refine (tsum_of_norm_bounded hg fun t => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact d.term_norm_le hL hN t U hi1 hi6 At hA E0 hA0
  · calc _ ≤ ∑ e ∈ E0, d.B i := Finset.sum_le_sum fun e _ => (d.sum_le e i hi6).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Along a curve `s ↦ exp(sA) U` the sum of the row terms is `C²` and its second derivative is
bounded by `B₂ ‖A‖²`. -/
theorem curve_bound (hL : LogOK N c₁ L) (hN : N ≠ 0) {T : Field R (SU N) → ℝ}
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (U : Field R (SU N)) (A : Field R (Lie N)) :
    ContDiff ℝ 2 (fun s : ℝ => T (expMul (s • A) U)) ∧
      ∀ s, |iteratedDeriv 2 (fun s : ℝ => T (expMul (s • A) U)) s| ≤
        d.B 2 * ∑ e, ‖A e‖ ^ 2 := by
  have ha : 0 ≤ ∑ e, ‖A e‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : ∀ e, ‖A e‖ ≤ ∑ e, ‖A e‖ := fun e =>
    Finset.single_le_sum (f := fun e => ‖A e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)
  have hck2 : ∀ t U, ContDiffAt ℝ 2 (chart (d.F t) (d.X t) U) 0 := fun t U =>
    (d.ck t U).of_le (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 6))
  obtain ⟨hc, hder⟩ := ser_curve hL hN d.X d.F d.dep hck2 d.m d.m_summable
    (fun t U l hl => d.hM t U (hl.trans (by norm_num))) U A hA ha
  have e : (fun s : ℝ => T (expMul (s • A) U)) = fun s => ∑' t, d.F t (expMul (s • A) U) :=
    funext fun s => (hT _).tsum_eq.symm
  rw [e]
  refine ⟨hc, fun s => ?_⟩
  rw [hder s, ← Real.norm_eq_abs]
  have hg : HasSum (fun t => ∑ e : Link R, (if e ∈ d.X t then d.sd t 2 else 0) * ‖A e‖ ^ 2)
      (∑ e : Link R, (∑' t, (if e ∈ d.X t then d.sd t 2 else 0)) * ‖A e‖ ^ 2) :=
    hasSum_sum fun e _ => ((d.sum_le e 2 (by norm_num)).1.hasSum).mul_right _
  refine (tsum_of_norm_bounded hg fun t => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    have h1 := norm_iteratedDeriv_curve_le hL hN (d.dep t) (d.ck t) U A s (k := 2) (by norm_num)
      (M := d.sd t 2) (fun U => d.sd_bound t U 2 (by norm_num))
    refine h1.trans ?_
    have h2 : ∑ e : Link R, (if e ∈ d.X t then d.sd t 2 else 0) * ‖A e‖ ^ 2 =
        d.sd t 2 * ∑ e ∈ d.X t, ‖A e‖ ^ 2 := by
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [h2]
    exact mul_le_mul_of_nonneg_left (norm_resA_le _ _) (d.sd_nonneg t 2)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (d.sum_le e 2 (by norm_num)).2 (sq_nonneg _)

end RowData

end YMFlow.M1.Pointwise
