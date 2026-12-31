module

public import YMFlow.M2.Proofs.FixedField.S1.Step1b
public import YMFlow.M2.Proofs.FixedField.S1.Uniq

/-!
# l.fixedfield, Step 1: comparison with the block average on one torus

With `β = s⁻²`, `laplaceInt … β B = laplaceIntV … β (exp(sB))`; the expansion of `IsTorusBlockAverage` at `c' = r`
(`J = 2`) and `step1` give, by `coeff_unique`, `P₀(B) = g''(0)/2`, `P₁(B) = g'''(0)/6 + h'(0)`,
`P₂(B) = g''''(0)/24 + h''(0)/2` for `g = gfun B`, `h = hfun B`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ}

theorem rpow_inv_sq_half {s : ℝ} (hs : 0 < s) (x : ℝ) : ((s ^ 2)⁻¹) ^ (-x / 2) = s ^ x := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast s 2,
    ← Real.rpow_mul hs.le]
  congr 1
  push_cast
  ring

theorem laplaceInt_eq {s : ℝ} (hs : 0 < s) (c' : ℝ) (B : Field (Torus Lc) (Lie N)) :
    laplaceInt K W Lc c' ((s ^ 2)⁻¹) B = laplaceIntV K W Lc c' ((s ^ 2)⁻¹) (Vs B s) := by
  have h := rpow_inv_sq_half hs 1
  rw [Real.rpow_one] at h
  unfold laplaceInt laplaceIntV Vs
  rw [h]

theorem laplaceInt_zero_eq (c' β : ℝ) (B : Field (Torus Lc) (Lie N)) :
    laplaceInt K W Lc c' β 0 = laplaceIntV K W Lc c' β (Vs B 0) := by
  unfold laplaceInt laplaceIntV Vs
  rw [smul_zero, zero_smul]

/-- The expansion of the block average at `β = s⁻²`, `J = 2`. -/
theorem block_expand {P : ℕ → Field (Torus Lc) (Lie N) → ℝ} (B : Field (Torus Lc) (Lie N))
    (hP : ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      0 < laplaceInt K W Lc r β B ∧ 0 < laplaceInt K W Lc r β 0 ∧
      |(-Real.log (laplaceInt K W Lc r β B) + Real.log (laplaceInt K W Lc r β 0)) -
        ∑ j ∈ Finset.range (2 + 1), β ^ (-(j : ℝ) / 2) * P j B| ≤ C * β ^ (-((2 : ℕ) + 1 : ℝ) / 2)) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ →
      |(-Real.log (laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B s)) +
          Real.log (laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B 0))) -
        (P 0 B + s * P 1 B + s ^ 2 * P 2 B)| ≤ C * s ^ 3 := by
  obtain ⟨C, β₀, hβ₀, hb⟩ := hP
  refine ⟨C, 1 / Real.sqrt β₀, by positivity, fun s hs hsd => ?_⟩
  have hβ : β₀ ≤ (s ^ 2)⁻¹ := by
    have h1 : s * Real.sqrt β₀ < 1 := by rwa [lt_div_iff₀ (by positivity)] at hsd
    have h2 : s ^ 2 * β₀ < 1 := by
      have := Real.sq_sqrt hβ₀.le
      nlinarith [Real.sqrt_nonneg β₀, mul_nonneg hs.le (Real.sqrt_nonneg β₀)]
    rw [le_inv_comm₀ hβ₀ (by positivity), inv_eq_one_div, le_div_iff₀ hβ₀]
    linarith
  have h := (hb _ hβ).2.2
  rw [laplaceInt_eq hs, laplaceInt_zero_eq r _ B, rpow_inv_sq_half hs] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rpow_inv_sq_half hs, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Real.rpow_zero, Real.rpow_one, zero_add, one_mul] at h
  have h3 : s ^ ((2 : ℝ) + 1) = s ^ 3 := by norm_num
  have h2 : s ^ (2 : ℝ) = s ^ 2 := by norm_num
  rw [h3, h2] at h
  exact h

/-- **The coefficients of the block average on one torus.** -/
theorem ptor_coeffs (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hcH : 0 < cH) (hr : 0 < r) (hr' : 0 < r') (hrδ2 : 3 * C ^ 2 * r ≤ δ)
    {P : ℕ → Field (Torus Lc) (Lie N) → ℝ} (B : Field (Torus Lc) (Lie N))
    (hP : ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      0 < laplaceInt K W Lc r β B ∧ 0 < laplaceInt K W Lc r β 0 ∧
      |(-Real.log (laplaceInt K W Lc r β B) + Real.log (laplaceInt K W Lc r β 0)) -
        ∑ j ∈ Finset.range (2 + 1), β ^ (-(j : ℝ) / 2) * P j B| ≤ C * β ^ (-((2 : ℕ) + 1 : ℝ) / 2)) :
    deriv (gfun K W Ustar B) 0 = 0 ∧ P 0 B = iteratedDeriv 2 (gfun K W Ustar B) 0 / 2 ∧
      P 1 B = iteratedDeriv 3 (gfun K W Ustar B) 0 / 6 + deriv (hfun K W Ustar B) 0 ∧
      P 2 B = iteratedDeriv 4 (gfun K W Ustar B) 0 / 24 + iteratedDeriv 2 (hfun K W Ustar B) 0 / 2 := by
  have hrδ : 3 * C * r ≤ δ := by
    have := hR.one_le_C
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  obtain ⟨hh, -, -, -, hB⟩ := step1 (Ustar := Ustar) hN hR hT hcH hr hr' hrδ2 B
  exact coeff_unique ((contDiffAt_gfun hN hR hT hrδ hr').of_le (by norm_num)) hh (block_expand B hP) hB

end YMFlow.M2.Proofs.FixedField.S1
