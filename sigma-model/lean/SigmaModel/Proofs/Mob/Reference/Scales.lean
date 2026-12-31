module

public import SigmaModel.Proofs.Spin.Means.Scales
public import SigmaModel.Proofs.Spin.Grouped.Scales

/-! The two summations in e.mob.ref, L5178–L5182. -/

public section

namespace SigmaModel.MobReferenceProof

open SpinMeanProof SpinPredictionBounds

theorem square_geometric_sum {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ G : ℝ, 0 < G ∧ ∀ (b B : ℕ → ℝ) (r k : ℕ), r ≤ k →
      MeanScales n L r b B →
      (∑ m ∈ Finset.range r, (B m / B r)^spinNu n 1 *
        ((L : ℝ)^m / (L : ℝ)^k)) ≤ G / (L : ℝ)^(k-r) := by
  obtain ⟨G, hG, hs⟩ := geometric_sum (l := 1) hn hL
  refine ⟨G, hG, ?_⟩
  intro b B r k hr s
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hg := hs b B 0 r (by simpa using s)
  simp only [zero_add] at hg
  have hpow : (L : ℝ)^k = (L : ℝ)^r * (L : ℝ)^(k-r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hB : 0 < B r := by linarith [s.terminal]
  have hsum : (∑ m ∈ Finset.range r, (B m / B r)^spinNu n 1 *
        ((L : ℝ)^m / (L : ℝ)^r)) ≤ G := by
    refine le_trans (Finset.sum_le_sum fun m hm => ?_) hg
    have hm' := (Finset.mem_range.mp hm).le
    have hR : 0 ≤ (L : ℝ)^m / (L : ℝ)^r := by positivity
    have hR1 : (L : ℝ)^m / (L : ℝ)^r ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hm'
    have hsqrt : (L : ℝ)^m / (L : ℝ)^r ≤
        Real.sqrt ((L : ℝ)^m / (L : ℝ)^r) := by
      apply (Real.le_sqrt hR hR).mpr
      nlinarith [mul_nonneg hR (sub_nonneg.mpr hR1)]
    have hp : 0 ≤ (B m / B r)^spinNu n 1 :=
      Real.rpow_nonneg (div_nonneg (hB.le.trans (s.B_large hn hL hm')) hB.le) _
    calc
      _ ≤ (B m / B r)^spinNu n 1 * Real.sqrt ((L : ℝ)^m / (L : ℝ)^r) :=
        mul_le_mul_of_nonneg_left hsqrt hp
      _ ≤ _ := by
        have hh : (1 : ℝ) ≤ 1 + (r-m : ℕ) :=
          le_add_of_nonneg_right (Nat.cast_nonneg _)
        calc
          _ = 1 * (B m / B r)^spinNu n 1 * Real.sqrt ((L : ℝ)^m / (L : ℝ)^r) := by ring
          _ ≤ _ := by gcongr
  have he (m : ℕ) : (B m / B r)^spinNu n 1 * ((L : ℝ)^m / (L : ℝ)^k) =
      ((B m / B r)^spinNu n 1 * ((L : ℝ)^m / (L : ℝ)^r)) / (L : ℝ)^(k-r) := by
    rw [hpow, div_mul_eq_div_div, mul_div_assoc]
  simp_rw [he]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hsum (by positivity)

theorem noise_reference {n L r : ℕ} {b B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (s : MeanScales n L r b B) {m : ℕ} (hm : m ≤ r) :
    spinNoise (b m) ≤ 2 * (Real.sqrt (B r))⁻¹ := by
  have hB : 0 < B r := by linarith [s.terminal]
  have hb : 0 < b m := s.b_pos hm
  have hroot : Real.sqrt (B r) ≤ 2 * Real.sqrt (b m) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hb.le]
    linarith [s.compare m hm, s.B_large hn hL hm]
  unfold spinNoise
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hb)
    (Real.sqrt_pos.mpr hB)]
  simpa only [one_mul] using hroot

end SigmaModel.MobReferenceProof
