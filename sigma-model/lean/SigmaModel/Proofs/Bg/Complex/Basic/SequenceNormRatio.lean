module

public import SigmaModel.Statements.Bg.Complex.SequenceNorms

/-! Normalized concentration ratio for trace doubling (L7249–L7256). -/

public section

open scoped BigOperators

namespace SigmaModel.Bg

theorem SequenceNormRatio.proof : SequenceNormRatio.Stmt := by
  intro ι t ev ht hev ⟨i₀, hi₀⟩ hs
  let a := fun i => (ev i) ^ t
  let z := ∑' i, a i
  have ha (i : ι) : 0 ≤ a i := Real.rpow_nonneg (hev i).1 _
  have ha1 (i : ι) : a i ≤ 1 := Real.rpow_le_one (hev i).1 (hev i).2 ht.le
  have hz : 0 < z := lt_of_lt_of_le (by simp [hi₀])
    (hs.le_tsum i₀ fun i _ => ha i)
  have hsq : Summable (fun i => a i ^ 2) :=
    hs.of_nonneg_of_le (fun i => sq_nonneg (a i)) (fun i => by nlinarith [ha i, ha1 i])
  have hdiv : Summable (fun i => (a i / z) ^ 2) := by
    simpa only [div_pow] using hsq.div_const (z ^ 2)
  have h2 : ∀ i, a i ^ 2 = (ev i) ^ (2 * t) := by
    intro i
    change ((ev i) ^ t) ^ 2 = (ev i) ^ (2 * t)
    rw [mul_comm, Real.rpow_mul (hev i).1, Real.rpow_two]
  refine ⟨hz, ?_, hdiv, ?_, ?_⟩
  · have hsum : HasSum a z := hs.hasSum
    have hscaled := hsum.div_const z
    rw [div_self hz.ne'] at hscaled
    exact hscaled
  · change (∑' i, (a i / z) ^ 2) = (∑' i, (ev i) ^ (2 * t)) / z ^ 2
    simp only [div_pow, tsum_div_const, h2]
  · change (∑' i, (a i / z) ^ 2) ≤ 1 / z
    simp only [div_pow, tsum_div_const]
    rw [div_le_div_iff₀ (sq_pos_of_pos hz) hz]
    have hle := hsq.tsum_le_tsum (fun i => by nlinarith [ha i, ha1 i]) hs
    exact (mul_le_mul_of_nonneg_right hle hz.le).trans (by simp [z, pow_two, a])

end SigmaModel.Bg
