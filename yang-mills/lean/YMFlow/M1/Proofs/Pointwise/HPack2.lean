module

public import YMFlow.M1.Proofs.Pointwise.HPack
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)] {α : Type} [MeasurableSpace α]

theorem exists_Bm (N j : ℕ) :
    ∃ Bm : ℝ, 1 ≤ Bm ∧ ∀ (V : SU N) (n : ℕ), n ≤ j → ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm := by
  have h : ∀ n : ℕ, ∃ B : ℝ, ∀ V : SU N, ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ B := fun n => by
    obtain ⟨B, hB⟩ := exists_bound_rrM (N := N) n
    exact ⟨B, fun V => hB V 0 (by simp)⟩
  choose B hB using h
  refine ⟨1 + ∑ n ∈ Finset.range (j + 1), |B n|, ?_, fun V n hn => ?_⟩
  · have := Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (j + 1)) => abs_nonneg (B n))
    linarith
  · have h1 : |B n| ≤ ∑ n ∈ Finset.range (j + 1), |B n| :=
      Finset.single_le_sum (f := fun n => |B n|) (fun n _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    linarith [hB n V, le_abs_self (B n)]

/-- The constant bounding the derivatives of `log Φ`. -/
noncomputable def Dlog (j : ℕ) (Bm : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (i.factorial : ℝ) *
    (∑ j' ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j' Real.log 1‖) * (i * (j * Bm * i)) ^ i

omit [DecidableEq R] in
theorem contDiffAt_logPhi (P : Measure α) [IsProbabilityMeasure P] (γ : ℝ) {W : α → LI R → SU N}
    (hW : AEStronglyMeasurable (matOf W) P) (n : ℕ) :
    ContDiffAt ℝ n (fun a => Real.log (Phi P γ (matOf W) a)) 0 := by
  have h0 : (0 : LI R → Lie N) ∈ Metric.ball (0 : LI R → Lie N) 1 := Metric.mem_ball_self one_pos
  have h1 : ContDiffAt ℝ n (Phi P γ (matOf W)) 0 :=
    ((Phi_smooth P γ hW (isSU_matOf W) n).1.contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  exact h1.log (Phi_pos P γ hW (isSU_matOf W) 0).ne'

theorem card_filter_range_le (j : ℕ) (es : Fin j → Link R) :
    (Finset.univ.filter fun e : LI R => e.1 ∈ Set.range es).card ≤ j := by
  classical
  have h : (Finset.univ.filter fun e : LI R => e.1 ∈ Set.range es).card ≤
      (Finset.univ.image es).card := by
    refine Finset.card_le_card_of_injOn (fun e => e.1) (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 he).2
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  exact h.trans (Finset.card_image_le.trans (by simp))

/-- The derivatives of `H` at `U` in the chart, in directions supported on the links `es`. -/
theorem H_derivX_bound {H : Field R (SU N) → ℝ} {K : ℝ} (hK : 0 < K) (P : Measure α)
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : 1 ≤ γ) {W : α → Link R → SU N}
    (hW : AEStronglyMeasurable (fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)) P)
    (hH : ∀ V, Real.exp (-H V) = K * Lib.Haar.Gabs P γ W V) {j : ℕ} (hj : 1 ≤ j) {Bm : ℝ} (hBm : 1 ≤ Bm)
    (hB : ∀ (V : SU N) (n : ℕ), n ≤ j → ‖iteratedFDeriv ℝ n (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (U : Field R (SU N)) (es : Fin j → Link R) {i : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (At : Fin i → LI R → Lie N) (hA : ∀ l e, ‖At l e‖ ≤ 1)
    (hA0 : ∀ l (e : LI R), e.1 ∉ Set.range es → At l e = 0) :
    |derivX H Finset.univ U i At| ≤ Dlog j Bm * γ ^ j := by
  classical
  have hM := aesm_matOf_Wu P hW U
  have hfd : ContDiffAt ℝ i (fun a => Real.log (Phi P γ (matOf (Wu W U)) a)) 0 :=
    contDiffAt_logPhi P γ hM i
  have e : chart H Finset.univ U =
      fun a => (-(Real.log (Phi P γ (matOf (Wu W U)) a))) + (-Real.log K) := by
    rw [chart_eq hK P hW hH U]; funext a; ring
  have e2 : derivX H Finset.univ U i =
      -iteratedFDeriv ℝ i (fun a => Real.log (Phi P γ (matOf (Wu W U)) a)) 0 := by
    unfold derivX
    rw [e, Lib.Taylor.iteratedFDeriv_add_const_at (by omega) hfd.neg]
    exact iteratedFDeriv_neg_apply
  have h1 := abs_iteratedFDeriv_log_Phi_le P hγ hBm (k := j) hj hM
    (fun V n hn => hB V n (hn.trans le_rfl)) At hA (Finset.univ.filter fun e : LI R => e.1 ∈ Set.range es)
    (card_filter_range_le j es) (fun l e he => hA0 l e (fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
    hi1 hij
  rw [e2, neg_apply, abs_neg]
  refine h1.trans ?_
  have hCl : 0 ≤ ∑ j' ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j' Real.log 1‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have e3 : ((i : ℝ) * (γ * j * Bm * i)) ^ i = γ ^ i * ((i : ℝ) * (j * Bm * i)) ^ i := by
    rw [← mul_pow]; ring_nf
  have hterm : (i.factorial : ℝ) * (∑ j' ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j' Real.log 1‖) *
      ((i : ℝ) * (j * Bm * i)) ^ i ≤ Dlog j Bm := by
    unfold Dlog
    exact Finset.single_le_sum (f := fun i : ℕ => (i.factorial : ℝ) *
      (∑ j' ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j' Real.log 1‖) * ((i : ℝ) * (j * Bm * i)) ^ i)
      (fun i _ => by
        have : (0 : ℝ) ≤ (i : ℝ) * (j * Bm * i) := by
          have : (0 : ℝ) ≤ Bm := by linarith
          positivity
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          (pow_nonneg this _))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hij))
  have hγi : γ ^ i ≤ γ ^ j := pow_le_pow_right₀ hγ hij
  have hnn : 0 ≤ (i.factorial : ℝ) * (∑ j' ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j' Real.log 1‖) *
      ((i : ℝ) * (j * Bm * i)) ^ i := by
    have : (0 : ℝ) ≤ (i : ℝ) * (j * Bm * i) := by
      have : (0 : ℝ) ≤ Bm := by linarith
      positivity
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCl) (pow_nonneg this _)
  rw [e3]
  calc (i.factorial : ℝ) * _ * (γ ^ i * ((i : ℝ) * (j * Bm * i)) ^ i)
      = γ ^ i * ((i.factorial : ℝ) * (∑ j' ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j' Real.log 1‖) *
        ((i : ℝ) * (j * Bm * i)) ^ i) := by ring
    _ ≤ γ ^ j * Dlog j Bm := mul_le_mul hγi hterm hnn (by positivity)
    _ = _ := mul_comm _ _

end YMFlow.M1.Pointwise
