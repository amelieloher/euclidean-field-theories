module

public import SigmaModel.Statements.Gap.Summation

/-!
# Bounded windows for `GapNormalizeThree`

The clock increment bound and the gradient product comparison on a bounded window,
as used at P2:L6275–6278 and P2:L6308–6310.
-/

public section

namespace SigmaModel.GapNormalizeThree

/-- On at most `k` steps, both the stiffness change and the inverse gradient ratio
admit bounds independent of the stiffness threshold and chain length. -/
theorem window_bounds {n L J k : ℕ} {B H β D : ℝ} {b G : ℕ → ℝ}
    (hL : 1 ≤ L) (hB : 0 < B) (hH : 1 ≤ H) (hD : 0 ≤ D)
    (hscale : GapScaleControl n L J B H β b G)
    (hinc : ∀ j < J, |b (j+1) - b j| ≤ D)
    {l i : ℕ} (hli : l ≤ i) (hi : i ≤ J) (hk : i-l ≤ k) :
    |b l - b i| ≤ (k:ℝ)*D ∧ G l/G i ≤ B*(1+(k:ℝ)*D) := by
  obtain ⟨_, _, _, _, hlevel, hratio⟩ := hscale
  have hb : |b l - b i| ≤ (k:ℝ)*D := by
    have hsum := dist_le_Ico_sum_of_dist_le (f := b) (d := fun _ => D) hli
      (fun {j} _ hj => by
        rw [Real.dist_eq, abs_sub_comm]
        exact hinc j (hj.trans_le hi))
    rw [Real.dist_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hD)
  refine ⟨hb, ?_⟩
  have hbi := hH.trans (hlevel i hi).1
  have hbl : 0 < b l := zero_lt_one.trans_le (hH.trans (hlevel l (hli.trans hi)).1)
  have hGl := (hlevel l (hli.trans hi)).2.1
  have hGi := (hlevel i hi).2.1
  have hkD : 0 ≤ (k:ℝ)*D := by positivity
  have hwindow : 0 < 1+(k:ℝ)*D := by positivity
  have hcomp : b l ≤ (1+(k:ℝ)*D)*b i := calc
    b l ≤ b i+(k:ℝ)*D := by linarith [(le_abs_self (b l - b i)).trans hb]
    _ ≤ b i+(k:ℝ)*D*b i := by
      have := mul_le_mul_of_nonneg_left hbi hkD
      linarith
    _ = _ := by ring
  have hstiff : 1/(1+(k:ℝ)*D) ≤ b i/b l := by
    apply (div_le_div_iff₀ hwindow hbl).2
    simpa [mul_comm] using hcomp
  have hpow : 1 ≤ (L:ℝ)^(2*(i-l)) := one_le_pow₀ (by exact_mod_cast hL)
  have hpower : b i/b l ≤ (L:ℝ)^(2*(i-l))*(b i/b l) := by
    simpa using mul_le_mul_of_nonneg_right hpow (div_nonneg (by linarith) hbl.le)
  have hforward : 1/(B*(1+(k:ℝ)*D)) ≤ G i/G l := calc
    _ = (1/(1+(k:ℝ)*D))/B := by rw [div_div, mul_comm B]
    _ ≤ ((L:ℝ)^(2*(i-l))*(b i/b l))/B :=
      div_le_div_of_nonneg_right (hstiff.trans hpower) hB.le
    _ ≤ _ := (hratio l i hli hi).1
  apply (div_le_iff₀ hGi).2
  simpa [mul_comm] using (div_le_div_iff₀ (mul_pos hB hwindow) hGl).1 hforward

end SigmaModel.GapNormalizeThree
