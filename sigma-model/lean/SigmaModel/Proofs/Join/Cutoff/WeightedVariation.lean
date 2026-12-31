module

public import SigmaModel.Proofs.Join.Cutoff.TimeWeight

/-!
Discrete weighted variation bound for the two monotone arms of JoinLogCutoff,
L1 (P2:L4167–4169 replaced).
-/

public section

namespace SigmaModel.JoinCutoff

noncomputable section

private def primitive (s u : ℝ) : ℝ := s / (1 + s * u)

private theorem primitive_nonneg {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    0 ≤ primitive s u := div_nonneg hs (by positivity)

private theorem primitive_le {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    primitive s u ≤ s := by
  unfold primitive
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg s) hu]

private theorem primitive_anti {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (huv : u ≤ v) :
    primitive s v ≤ primitive s u := by
  unfold primitive
  have hv := hu.trans huv
  apply div_le_div_of_nonneg_left hs (by positivity)
  nlinarith [mul_nonneg hs (sub_nonneg.mpr huv)]

private theorem weight_majorant {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    joinTimeWeight u (s ^ 2) ≤ 4 * primitive s u ^ 2 := by
  obtain ⟨hw, hT, hi, _⟩ := JoinTimeWeight.proof u (s ^ 2) (sq_nonneg s)
  have hwu : joinTimeWeight u (s ^ 2) * u ^ 2 ≤ 1 := by
    by_cases h : u = 0
    · simp [h]
    · have hpos : 0 < u ^ 2 := by positivity
      have h' := hi h
      exact (le_div_iff₀ hpos).mp (by simpa [one_div] using h')
  have hd : 0 < 1 + s * u := by positivity
  unfold primitive
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  have h := mul_nonneg hw (sq_nonneg (1 - s * u))
  have h' := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hwu)
  nlinarith

private theorem primitive_diff {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    primitive s u - primitive s v = (v - u) * primitive s u * primitive s v := by
  unfold primitive
  have h₁ : 0 < 1 + s * u := by positivity
  have h₂ : 0 < 1 + s * v := by positivity
  field_simp
  ring

private theorem edge_bound {s D u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (huv : u ≤ v)
    (hd : v - u ≤ D) :
    (v - u) * (primitive s u ^ 2 + primitive s v ^ 2) ≤
      2 * (primitive s u - primitive s v) + D * (primitive s u ^ 2 - primitive s v ^ 2) := by
  have hv := hu.trans huv
  have h₁ := primitive_nonneg hs hv
  have h₂ := primitive_anti hs hu huv
  have h₃ : (v - u) * primitive s v ^ 2 ≤ primitive s u - primitive s v := by
    rw [primitive_diff hs hu hv]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) h₁) (sub_nonneg.mpr h₂)]
  have h₄ := pow_le_pow_left₀ h₁ h₂ 2
  have h₅ := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h₄)
  nlinarith

private theorem abs_edge_bound {s D u v : ℝ} (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : |v - u| ≤ D) :
    |v - u| * (primitive s u ^ 2 + primitive s v ^ 2) ≤
      |(2 * primitive s u + D * primitive s u ^ 2) -
        (2 * primitive s v + D * primitive s v ^ 2)| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    have h := edge_bound (D := D) hs hu huv
      (by simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using hd)
    exact h.trans (by
      apply le_trans _ (le_abs_self _)
      ring_nf
      rfl)
  · rw [abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]
    have h := edge_bound (D := D) hs hv hvu (by
      rw [abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)] at hd
      exact hd)
    rw [add_comm (primitive s u ^ 2), abs_sub_comm]
    exact h.trans (by
      apply le_trans _ (le_abs_self _)
      ring_nf
      rfl)

/-- Weighted variation of a nonnegative sequence with one maximum.
The mesh bound controls the quadrature error at either endpoint of each edge. -/
theorem weighted_variation (u : ℕ → ℝ) (b r : ℕ) (hr : r ≤ b) (s D : ℝ)
    (hs : 0 ≤ s) (hD : 0 ≤ D) (hu : ∀ n, 0 ≤ u n)
    (hm : ∀ n < r, u n ≤ u (n + 1)) (ha : ∀ n ≥ r, u (n + 1) ≤ u n)
    (hd : ∀ n, |u (n + 1) - u n| ≤ D) :
    ∑ n ∈ Finset.range b, |u (n + 1) - u n| *
        (joinTimeWeight (u n) (s ^ 2) + joinTimeWeight (u (n + 1)) (s ^ 2)) ≤
      16 * s + 8 * D * s ^ 2 := by
  let F n := 2 * primitive s (u n) + D * primitive s (u n) ^ 2
  have hF (n : ℕ) : 0 ≤ F n ∧ F n ≤ 2 * s + D * s ^ 2 := by
    have h := primitive_nonneg hs (hu n)
    have h' := primitive_le hs (hu n)
    have h'' := pow_le_pow_left₀ h h' 2
    dsimp [F]
    constructor
    · positivity
    · nlinarith [mul_nonneg hD (sub_nonneg.mpr h'')]
  have hAnti {n m : ℕ} (h : u n ≤ u m) : F m ≤ F n := by
    have he := primitive_anti hs (hu n) h
    have he' := pow_le_pow_left₀ (primitive_nonneg hs (hu m)) he 2
    dsimp [F]
    nlinarith [mul_nonneg hD (sub_nonneg.mpr he')]
  have hsum : ∑ n ∈ Finset.range b, |F n - F (n + 1)| =
      F 0 - F r + (F b - F r) := by
    have hleft : ∑ n ∈ Finset.range r, |F n - F (n + 1)| = F 0 - F r := by
      rw [← Finset.sum_range_sub' F r]
      apply Finset.sum_congr rfl
      intro n hn
      exact abs_of_nonneg (sub_nonneg.mpr (hAnti (hm n (Finset.mem_range.mp hn))))
    have hright : ∑ n ∈ Finset.Ico r b, |F n - F (n + 1)| = F b - F r := by
      rw [← Finset.sum_Ico_sub F hr]
      apply Finset.sum_congr rfl
      intro n hn
      exact abs_of_nonpos (sub_nonpos.mpr
        (hAnti (ha n (Finset.mem_Ico.mp hn).1))) |>.trans (by ring)
    rw [Finset.sum_Ico_eq_sub _ hr] at hright
    linarith
  calc
    _ ≤ ∑ n ∈ Finset.range b, 4 * |F n - F (n + 1)| := by
      apply Finset.sum_le_sum
      intro n _
      have h₁ := weight_majorant hs (hu n)
      have h₂ := weight_majorant hs (hu (n + 1))
      have h₃ := abs_edge_bound hs (hu n) (hu (n + 1)) (hd n)
      dsimp [F]
      nlinarith [mul_nonneg (abs_nonneg (u (n + 1) - u n)) (sub_nonneg.mpr h₁),
        mul_nonneg (abs_nonneg (u (n + 1) - u n)) (sub_nonneg.mpr h₂)]
    _ = 4 * (F 0 - F r + (F b - F r)) := by rw [← Finset.mul_sum, hsum]
    _ ≤ _ := by linarith [(hF 0).2, (hF b).2, (hF r).1]

end
end SigmaModel.JoinCutoff

