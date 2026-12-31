module

public import YMFlow.M1.Proofs.Pointwise.Glue
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}
variable {R : Type} [DecidableEq R] [Fintype (Link R)]

namespace RowData

variable {I : Type} (d : RowData R N I)

theorem hM (i : I) (U : Field R (SU N)) {l : ℕ} (hl : l ≤ 6) :
    ‖iteratedFDeriv ℝ l (chart (d.F i) (d.X i) U) 0‖ ≤ d.m i :=
  (d.sd_bound i U l hl).trans (d.sd_le_m i hl)

theorem chart_ck (hL : LogOK N c₁ L) (hN : N ≠ 0) {T : Field R (SU N) → ℝ}
    (hT : ∀ U, HasSum (fun i => d.F i U) (T U)) (U : Field R (SU N)) :
    ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart T Finset.univ U) 0 := by
  have e : chart T Finset.univ U = fun a => ∑' i, chart (d.F i) Finset.univ U a :=
    funext fun a => (hT _).tsum_eq.symm
  rw [e]
  have h0 : (0 : Lib.Misc.Eb R N) ∈ Metric.ball (0 : Lib.Misc.Eb R N) 1 := Metric.mem_ball_self one_pos
  exact (ser_chart hL hN d.X d.F d.dep d.ck d.m d.m_summable (fun i U l hl => d.hM i U hl) U).1.contDiffAt
    (Metric.isOpen_ball.mem_nhds h0)

/-- The termwise derivative of a row term in a direction field. -/
theorem term_apply (hL : LogOK N c₁ L) (hN : N ≠ 0) (t : I) (U : Field R (SU N)) {i : ℕ}
    (hi6 : i ≤ 6) (At : Fin i → Lib.Misc.Eb R N) :
    iteratedFDeriv ℝ i (chart (d.F t) Finset.univ U) 0 At =
      iteratedFDeriv ℝ i (chart (d.F t) (d.X t) U) 0 (fun l => resL N (d.X t) (At l)) := by
  have e : chart (d.F t) Finset.univ U = chart (d.F t) (d.X t) U ∘ resL N (d.X t) :=
    funext fun a => chart_univ_eq (d.dep t) U a
  have hc := (contDiffAt_chart_ball hL hN (d.dep t) (d.ck t) U (resL N (d.X t) 0)).of_le
    (show (i : WithTop ℕ∞) ≤ ((6 : ℕ) : WithTop ℕ∞) by exact_mod_cast hi6)
  rw [e, Lib.Taylor.iteratedFDeriv_comp_clm_at (n := i) (resL N (d.X t)) hc le_rfl, map_zero]
  rfl

theorem term_norm_le (hL : LogOK N c₁ L) (hN : N ≠ 0) (t : I) (U : Field R (SU N)) {i : ℕ}
    (hi1 : 1 ≤ i) (hi6 : i ≤ 6) (At : Fin i → Lib.Misc.Eb R N) (hA : ∀ l e, ‖At l e‖ ≤ 1)
    (E0 : Finset (Link R)) (hA0 : ∀ l (e : ↥(Finset.univ : Finset (Link R))), e.1 ∉ E0 → At l e = 0) :
    |iteratedFDeriv ℝ i (chart (d.F t) Finset.univ U) 0 At| ≤
      ∑ e ∈ E0, (if e ∈ d.X t then d.sd t i else 0) := by
  rw [d.term_apply hL hN t U hi6 At, ← Real.norm_eq_abs]
  have hg0 : 0 ≤ ∑ e ∈ E0, (if e ∈ d.X t then d.sd t i else 0) :=
    Finset.sum_nonneg fun e _ => by
      split_ifs
      · exact d.sd_nonneg t i
      · exact le_rfl
  by_cases hex : ∃ e ∈ E0, e ∈ d.X t
  · obtain ⟨e0, he0, he0X⟩ := hex
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h1 : ∏ l : Fin i, ‖resL N (d.X t) (At l)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ =>
        (norm_resL_le _ _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 (hA l))
    have h2 : d.sd t i ≤ ∑ e ∈ E0, (if e ∈ d.X t then d.sd t i else 0) := by
      have := Finset.single_le_sum (f := fun e => if e ∈ d.X t then d.sd t i else 0)
        (fun e _ => by
          split_ifs
          · exact d.sd_nonneg t i
          · exact le_rfl) he0
      simpa [he0X] using this
    calc _ ≤ d.sd t i * 1 :=
          mul_le_mul (d.sd_bound t U i hi6) h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            ((norm_nonneg _).trans (d.sd_bound t U i hi6))
      _ ≤ _ := by rw [mul_one]; exact h2
  · push Not at hex
    have hz : (fun l => resL N (d.X t) (At l)) = fun _ => 0 := by
      funext l
      funext e
      rw [resL_apply]
      exact hA0 l _ (fun h => hex e.1 h e.2)
    have : iteratedFDeriv ℝ i (chart (d.F t) (d.X t) U) 0 (fun _ => (0 : d.X t → Lie N)) = 0 := by
      haveI : Nonempty (Fin i) := ⟨⟨0, hi1⟩⟩
      exact ContinuousMultilinearMap.map_zero _
    rw [hz, this, norm_zero]
    exact hg0

end RowData

end YMFlow.M1.Pointwise
