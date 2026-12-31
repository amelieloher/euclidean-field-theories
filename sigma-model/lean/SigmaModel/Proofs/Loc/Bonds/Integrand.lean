module

public import SigmaModel.Statements.Loc.Bonds

/-! Bounded measurable chord tests for `LocBondMoment` and `LocBondTail` (L2805, L2808–L2812). -/

public section

open MeasureTheory

namespace SigmaModel.LocBonds

variable {G : Type} {n : ℕ}

theorem continuous_chord (x y : G) :
    Continuous (fun q : Config G n => ‖(q y : Amb n) - q x‖) :=
  (((continuous_subtype_val.comp (continuous_apply y)).sub
    (continuous_subtype_val.comp (continuous_apply x)))).norm

theorem chord_le_two (q : Config G n) (x y : G) : ‖(q y : Amb n) - q x‖ ≤ 2 := by
  calc
    _ ≤ ‖(q y : Amb n)‖ + ‖(q x : Amb n)‖ := norm_sub_le _ _
    _ = 2 := by
      have hx : ‖(q x : Amb n)‖ = 1 := by simp
      have hy : ‖(q y : Amb n)‖ = 1 := by simp
      rw [hx, hy]
      norm_num

theorem measurable_surrogate {Ω : Type*} [MeasurableSpace Ω] {r : Ω → ℝ}
    (hr : Measurable r) (c d u : ℝ) :
    Measurable (fun q => surrogate c d u (r q)) := by
  unfold surrogate
  exact Measurable.ite (measurableSet_le hr measurable_const)
    ((measurable_const.mul (hr.pow_const 2)).div_const 2) (measurable_const.mul hr)

theorem surrogate_nonneg {c d u r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hr : 0 ≤ r) : 0 ≤ surrogate c d u r := by
  unfold surrogate
  split <;> positivity

theorem surrogate_le_bound {c d u r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (hr₂ : r ≤ 2) : surrogate c d u r ≤ 2 * c + 2 * d * u := by
  unfold surrogate
  split
  · have hsq := pow_le_pow_left₀ hr hr₂ 2
    calc
      c * r ^ 2 / 2 ≤ c * (2 : ℝ) ^ 2 / 2 := by gcongr
      _ ≤ _ := by linarith [mul_nonneg hd hu]
  · have h := mul_le_mul_of_nonneg_left hr₂ (mul_nonneg hd hu)
    linarith

theorem measurable_chordMoment [Fintype G] [AddCommGroup G] (T : Periods G)
    (I : Finset (EdgeOf G)) (B c d u : ℝ) :
    Measurable (fun q : Config G n => Real.exp (B * ∑ e ∈ I, surrogate c d u ‖T.diff q e‖)) := by
  have hs (e : EdgeOf G) : Measurable (fun q : Config G n => surrogate c d u ‖T.diff q e‖) :=
    measurable_surrogate (continuous_chord (n := n) e.1 (T.tip e)).measurable c d u
  have hsum : Measurable (fun q : Config G n => ∑ e ∈ I, surrogate c d u ‖T.diff q e‖) :=
    Finset.measurable_sum I (fun e _ => hs e)
  exact (measurable_const.mul hsum).exp

theorem chordMoment_le_bound [AddCommGroup G] (T : Periods G) (I : Finset (EdgeOf G))
    {B c d u : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (q : Config G n) :
    Real.exp (B * ∑ e ∈ I, surrogate c d u ‖T.diff q e‖) ≤
      Real.exp (B * I.card * (2 * c + 2 * d * u)) := by
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  calc
    _ ≤ ∑ _e ∈ I, (2 * c + 2 * d * u) :=
      Finset.sum_le_sum fun e _ => surrogate_le_bound hc hd hu (norm_nonneg _)
        (chord_le_two q e.1 (T.tip e))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

end SigmaModel.LocBonds
