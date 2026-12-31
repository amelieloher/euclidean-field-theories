module

public import SigmaModel.Proofs.Pred.ReferenceVariance.PolarTail
public import SigmaModel.Proofs.Pred.ReferenceVariance.WeightedNumerator

/-! Uniform bounds on the truncated Fourier averages, P2:L5461–5463. -/

public section

namespace SigmaModel.Pred

open Bg Bg.TorusGreenLemmas Finset

theorem momentum_square_pos {t w : ℕ} [NeZero t] [NeZero w] (k : Site t w) (hk : k ≠ 0) :
    0 < ∑ j, torusMomentum k j ^ 2 := by
  obtain ⟨i, hi⟩ := momentum_ne_zero k hk
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

/-- Upper bound for the average of Fourier numerators divided by a positive symbol. -/
theorem frequency_average_bound (T : ℝ)
    (hpolar : ∀ (L R : ℕ) [NeZero R], 2 ≤ L → 4*L ≤ R →
      let q := fun k : Site R R => ∑ j, torusMomentum k j ^ 2
      |(∑ k ∈ univ.filter (fun k => 1 / (L : ℝ)^2 ≤ q k), (q k)⁻¹) / (R : ℝ)^2 -
        Real.log L / (2 * Real.pi)| ≤ T ∧
      ((univ.filter (fun k => q k < 1 / (L : ℝ)^2)).card : ℝ) *
        (L : ℝ)^2 / (R : ℝ)^2 ≤ T)
    {L R : ℕ} [NeZero R] (hL : 2 ≤ L) (hR : 4*L ≤ R)
    (d D E : ℝ) (hd : 0 < d) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (a N : Site R R → ℝ)
    (ha : ∀ k, k ≠ 0 → d * (∑ j, torusMomentum k j ^ 2) ≤ a k)
    (hb : ∀ k, k ≠ 0 → (a k)⁻¹ ≤
      (1+E)*(∑ j, torusMomentum k j ^ 2)⁻¹ + D)
    (hN : ∀ k, N k ≤ 1)
    (hsmall : ∀ k, N k ≤ 2 * (L : ℝ)^2 * ∑ j, torusMomentum k j ^ 2) :
    (∑ k ∈ univ.erase (0 : Site R R), N k / a k) / (R : ℝ)^2 ≤
      Real.log L / (2*Real.pi) + (T + D + 2*T/d) +
        E * (Real.log L / (2*Real.pi) + T) := by
  classical
  let q (k : Site R R) := ∑ j, torusMomentum k j ^ 2
  let S := univ.erase (0 : Site R R)
  let I := univ.filter (fun k : Site R R => 1 / (L : ℝ)^2 ≤ q k)
  let J := univ.filter (fun k : Site R R => q k < 1 / (L : ℝ)^2)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast NeZero.pos R
  have hq0 : q 0 = 0 := by simp [q, torusMomentum]
  have hI : I ⊆ S := by
    intro k hk
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro hz
    have hh := (mem_filter.mp hk).2
    rw [hz, hq0] at hh
    exact (not_le_of_gt (by positivity : 0 < 1 / (L : ℝ)^2)) hh
  have hJ : S \ I ⊆ J := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge (fun h =>
      (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
  have hapos (k : Site R R) (hk : k ∈ S) : 0 < a k :=
    (mul_pos hd (momentum_square_pos k (mem_erase.mp hk).1)).trans_le (ha k (mem_erase.mp hk).1)
  obtain ⟨hhigh, hlow⟩ := hpolar L R hL hR
  have hh : (∑ k ∈ I, (q k)⁻¹) / (R : ℝ)^2 ≤ Real.log L / (2*Real.pi) + T := by
    have := (abs_le.mp hhigh).2
    dsimp [I, q]
    linarith
  have hcard : (I.card : ℝ) ≤ (R : ℝ)^2 := by
    have h := card_le_univ I
    simp only [Fintype.card_prod, ZMod.card] at h
    exact_mod_cast (show I.card ≤ R^2 by simpa [pow_two] using h)
  have hi : (∑ k ∈ I, N k / a k) / (R : ℝ)^2 ≤
      (1+E)*(Real.log L / (2*Real.pi)+T)+D := by
    calc
      _ ≤ (∑ k ∈ I, ((1+E)*(q k)⁻¹+D)) / (R : ℝ)^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sum_le_sum
        intro k hk
        exact ((div_le_div_of_nonneg_right (hN k) (hapos k (hI hk)).le).trans_eq
          (one_div _)).trans (hb k (mem_erase.mp (hI hk)).1)
      _ = (1+E)*((∑ k ∈ I, (q k)⁻¹) / (R : ℝ)^2) +
          D*((I.card : ℝ)/(R : ℝ)^2) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hIcard : (I.card : ℝ)/(R : ℝ)^2 ≤ 1 := by
          rw [div_le_iff₀ (by positivity : 0 < (R : ℝ)^2), one_mul]
          exact hcard
        nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+E by positivity),
          mul_le_mul_of_nonneg_left hIcard hD]
  have hj : (∑ k ∈ S \ I, N k / a k) / (R : ℝ)^2 ≤ 2*T/d := by
    calc
      _ ≤ (∑ _k ∈ S \ I, 2*(L : ℝ)^2/d) / (R : ℝ)^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sum_le_sum
        intro k hk
        have hk' := (mem_sdiff.mp hk).1
        have hp := hapos k hk'
        rw [div_le_div_iff₀ hp hd]
        have h1 := mul_le_mul_of_nonneg_right (hsmall k) hd.le
        have h2 := mul_le_mul_of_nonneg_left (ha k (mem_erase.mp hk').1)
          (show 0 ≤ 2*(L : ℝ)^2 by positivity)
        nlinarith only [h1, h2]
      _ ≤ (J.card : ℝ) * (2*(L : ℝ)^2/d) / (R : ℝ)^2 := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
      _ ≤ _ := by
        have h : (J.card : ℝ)*(L : ℝ)^2/(R : ℝ)^2 ≤ T := hlow
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/d by positivity)
        convert h' using 1 <;> ring
  rw [← sum_sdiff (f := fun k => N k / a k) hI, add_div]
  linarith only [hi, hj]

end SigmaModel.Pred

