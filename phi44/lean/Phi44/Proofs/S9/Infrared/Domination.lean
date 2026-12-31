module

public import Phi44.Proofs.S9.Infrared.ReflectionGeometry
public import Phi44.Proofs.S9.Infrared.ShiftedPartition
import Phi44.Proofs.S9.Infrared.HalfPartition

/-! Gaussian domination on an even torus by minimizing the support of a maximizing shift. -/

public section

open MeasureTheory

namespace Phi44.Proofs.Infrared

theorem measurable_bondGradient {N : ℕ} :
    Measurable (fun (v : TorusField N) (b : Bond N) => Bond.gradient v b) := by
  apply Measurable.of_eval
  intro b
  unfold Bond.gradient
  exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- Gaussian domination for the partition with arbitrary positive-label bond shifts. -/
theorem shiftedPartition_le_zero {N : ℕ} [NeZero N]
    (hN : Even N) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : (Measure.pi fun _ : TorusSite N => ν) ≠ 0) {J : ℝ} (hJ : 0 < J)
    (k : Bond N → ℝ) :
    shiftedPartition (Measure.pi fun _ => ν)
        (fun (v : TorusField N) (b : Bond N) => Bond.gradient v b) J k ≤
      shiftedPartition (Measure.pi fun _ => ν)
          (fun (v : TorusField N) (b : Bond N) => Bond.gradient v b) J 0 := by
  let Z := shiftedPartition (Measure.pi fun _ : TorusSite N => ν)
    (fun v (b : Bond N) => Bond.gradient v b) J
  obtain ⟨h, hmax, hmin⟩ := exists_shiftedPartition_max_min_support
    (Measure.pi fun _ : TorusSite N => ν) hν _ measurable_bondGradient hJ
  have hpos (k : Bond N → ℝ) : 0 < Z k :=
    shiftedPartition_pos _ hν _ measurable_bondGradient hJ.le k
  have hz : h = 0 := by
    funext b
    by_contra hn
    obtain ⟨a, hb⟩ := exists_cross_cut b.1 b.2 hN
    obtain ⟨s, hs⟩ := exists_copyShift_support_lt b.2 a hN h hb hn
    have hr : (Z h)^2 ≤ Z (copyShift b.2 a true h) * Z (copyShift b.2 a false h) :=
      shiftedPartition_sq_le_copy b.2 a hN ν hJ h
    have hleft : Z h ≤ Z (copyShift b.2 a true h) := by
      by_contra! hh
      have hlt := mul_lt_mul_of_pos_right hh (hpos h)
      rw [← pow_two] at hlt
      exact (not_lt_of_ge hr) ((mul_le_mul_of_nonneg_left (hmax _) (hpos _).le).trans_lt hlt)
    have hright : Z h ≤ Z (copyShift b.2 a false h) := by
      by_contra! hh
      have hlt := mul_lt_mul_of_pos_left hh (hpos h)
      rw [← pow_two] at hlt
      exact (not_lt_of_ge hr) ((mul_le_mul_of_nonneg_right (hmax _) (hpos _).le).trans_lt hlt)
    have hc : Z h ≤ Z (copyShift b.2 a s h) := by cases s <;> assumption
    exact (not_lt_of_ge (hmin _ hc)) hs
  simpa only [hz] using hmax k

end Phi44.Proofs.Infrared
