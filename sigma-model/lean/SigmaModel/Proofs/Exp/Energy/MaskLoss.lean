module

public import SigmaModel.Proofs.Exp.Energy.MarkGains

/-! Counting the loss of disabled squares (EnergyLowerAt, L1277–L1281). -/

public section

namespace SigmaModel.EnergyLowerAt

open Classical in
/-- Sum the short part using the mask witness and the long part using kernel columns. -/
theorem disabled_loss {E : Type} [Fintype E] (S J : Finset E)
    (mask chord z X : E → ℝ) (K w : E → E → ℝ)
    (a b c u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hr : ∀ e, 0 ≤ chord e) (hz : ∀ e ∈ S, 0 ≤ z e ∧ z e ≤ a * u)
    (hX : ∀ e ∈ S, 0 ≤ X e ∧ X e ≤ b * u + ∑ f ∈ J, |K e f| * chord f)
    (hw : ∀ e f, 0 ≤ w e f)
    (hmask : ∀ e ∈ S, mask e = 0 → u ≤ ∑ f ∈ J, w e f * chord f)
    (hK : ∀ f ∈ J, ∑ e ∈ S, |K e f| ≤ b)
    (hw' : ∀ f ∈ J, ∑ e ∈ S, w e f ≤ c) :
    ∑ e ∈ S, (if mask e = 0 then z e * X e else 0) ≤
      a * u * (b * c + b) * ∑ f ∈ J, chord f := by
  have hpt (e : E) (he : e ∈ S) :
      (if mask e = 0 then z e * X e else 0) ≤
        a * u * ∑ f ∈ J, (b * w e f + |K e f|) * chord f := by
    have hnon : 0 ≤ ∑ f ∈ J, (b * w e f + |K e f|) * chord f :=
      Finset.sum_nonneg fun f _ => mul_nonneg
        (add_nonneg (mul_nonneg hb (hw e f)) (abs_nonneg _)) (hr f)
    by_cases hm : mask e = 0
    · rw [ite_eq_left hm]
      have hq := mul_le_mul_of_nonneg_left (hmask e he hm) hb
      have hh := (hX e he).2.trans (add_le_add hq le_rfl)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib] at hh
      have heq : (∑ f ∈ J, (b * (w e f * chord f) + |K e f| * chord f)) =
          ∑ f ∈ J, (b * w e f + |K e f|) * chord f := by
        apply Finset.sum_congr rfl
        intro f _
        ring
      rw [heq] at hh
      exact mul_le_mul (hz e he).2 hh (hX e he).1 (mul_nonneg ha hu)
    · rw [ite_eq_right hm]
      exact mul_nonneg (mul_nonneg ha hu) hnon
  calc
    _ ≤ ∑ e ∈ S, a * u * ∑ f ∈ J, (b * w e f + |K e f|) * chord f :=
      Finset.sum_le_sum hpt
    _ = a * u * ∑ f ∈ J, (b * ∑ e ∈ S, w e f) * chord f +
        a * u * ∑ f ∈ J, (∑ e ∈ S, |K e f|) * chord f := by
      simp only [Finset.mul_sum, Finset.sum_mul, add_mul, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := S) (t := J), Finset.sum_comm (s := S) (t := J)]
    _ ≤ _ := by
      have h₁ : (∑ f ∈ J, (b * ∑ e ∈ S, w e f) * chord f) ≤
          (b * c) * ∑ f ∈ J, chord f := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun f hf =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw' f hf) hb) (hr f)
      have h₂ : (∑ f ∈ J, (∑ e ∈ S, |K e f|) * chord f) ≤
          b * ∑ f ∈ J, chord f := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_right (hK f hf) (hr f)
      have hh := add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha hu))
        (mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha hu))
      convert hh using 1
      ring

end SigmaModel.EnergyLowerAt
