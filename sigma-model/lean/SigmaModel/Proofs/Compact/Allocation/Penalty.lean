module

public import SigmaModel.Proofs.Compact.Allocation.Jensen

/-!
# Penalty domination for CompactAllocationCoefficients (P2:L1130–1138)
-/

public section

open Finset

namespace SigmaModel.Compact.AllocationProof

structure PenaltyBounds (d : Tests) (c C A : ℝ) : Prop where
  pos : 0 < c
  upper_pos : 0 < C
  threshold_pos : 0 < A
  bound : ∀ s > 0, ∀ t ≥ 0, 0 ≤ d.B s t ∧
    d.B s t ≤ C * s ^ (-1 / 4 : ℝ) * t ^ p ∧
    (t ≤ Real.sqrt (2*s) → d.B s t = 0) ∧
    (A * Real.sqrt s ≤ t → c * s ^ (-1 / 4 : ℝ) * t ^ p ≤ d.B s t)

noncomputable def retained (A s t : ℝ) : ℝ :=
  if A * Real.sqrt s ≤ t then t else 0

theorem retained_bounds {A s t : ℝ} (ht : 0 ≤ t) :
    0 ≤ retained A s t ∧ t ≤ retained A s t + max 0 (A * Real.sqrt s) := by
  unfold retained
  split <;> constructor <;> linarith [le_max_left 0 (A * Real.sqrt s),
    le_max_right 0 (A * Real.sqrt s)]

theorem retained_sum {ι : Type*} [Fintype ι] {A s : ℝ} (hA : 0 < A)
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) :
    ∑ i, w i * t i ≤ (∑ i, w i * retained A s (t i)) +
      A * Real.sqrt s * ∑ i, w i := by
  calc
    _ ≤ ∑ i, w i * (retained A s (t i) + A * Real.sqrt s) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      simpa only [max_eq_right (show 0 ≤ A * Real.sqrt s by positivity)] using
        (retained_bounds (A := A) (s := s) (ht i)).2
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)

theorem retained_power {ι : Type*} [Fintype ι] {d : Tests} {c C A s : ℝ}
    (h : PenaltyBounds d c C A) (hs : 0 < s)
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, w i * retained A s (t i)) ^ p ≤
      (∑ i, w i) ^ (3/2 : ℝ) * (s ^ (1/4 : ℝ) / c * ∑ i, w i * d.B s (t i)) := by
  have hpt i : 0 ≤ retained A s (t i) := (retained_bounds (ht i)).1
  have hj := weighted_rpow w (fun i => retained A s (t i)) hw hpt
  unfold p
  refine hj.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sum_nonneg fun i _ => hw i) _)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  unfold retained
  split_ifs with hi
  · have hb := (h.bound s hs (t i) (ht i)).2.2.2 hi
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hs.le] at hb
    have hc := h.pos
    have hp : 0 < s ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hs _
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    -- Multiply the lower penalty bound by its positive scale.
    have hh := mul_le_mul_of_nonneg_left hb hp.le
    rw [show s ^ (1/4 : ℝ) * (c * (s ^ (1/4 : ℝ))⁻¹ * t i ^ p) =
      t i ^ p * c by field_simp] at hh
    unfold p at hh
    nlinarith
  · rw [Real.zero_rpow (by norm_num : (5/2 : ℝ) ≠ 0)]
    have := (h.bound s hs (t i) (ht i)).1
    have := h.pos
    positivity

theorem penalty_allocate {ι κ : Type*} [Fintype ι] [Fintype κ]
    {d : Tests} {c C A s k δ t : ℝ}
    (h : PenaltyBounds d c C A) (hs : 0 < s) (hk : 0 < k) (hδ : 0 < δ)
    (a : ι → ℝ) (b : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t)
    (htransfer : t ≤ (∑ i, a i * u i) + ∑ i, b i * v i)
    (hsmall : A * ((∑ i, a i) + Real.sqrt k * ∑ i, b i) ≤ Real.sqrt s / 2) :
    d.B (s*δ) t ≤
      (C * (2 ^ (5/2 : ℝ))^2 / c) * s ^ (-1/4 : ℝ) *
        ((∑ i, a i) ^ (3/2 : ℝ) * ∑ i, a i * d.B δ (u i) +
          k ^ (1/4 : ℝ) * (∑ i, b i) ^ (3/2 : ℝ) * ∑ i, b i * d.B (k*δ) (v i)) := by
  let U := ∑ i, a i * retained A δ (u i)
  let V := ∑ i, b i * retained A (k*δ) (v i)
  have hU : 0 ≤ U := sum_nonneg fun i _ => mul_nonneg (ha i) (retained_bounds (hu i)).1
  have hV : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hb i) (retained_bounds (hv i)).1
  have hC := h.upper_pos
  have hc := h.pos
  have ha' : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => ha i
  have hb' : 0 ≤ ∑ i, b i := sum_nonneg fun i _ => hb i
  have hBu : 0 ≤ ∑ i, a i * d.B δ (u i) :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (h.bound δ hδ _ (hu i)).1
  have hBv : 0 ≤ ∑ i, b i * d.B (k*δ) (v i) :=
    sum_nonneg fun i _ => mul_nonneg (hb i) (h.bound _ (mul_pos hk hδ) _ (hv i)).1
  by_cases hzero : t ≤ Real.sqrt (2*(s*δ))
  · rw [(h.bound _ (mul_pos hs hδ) _ ht).2.2.1 hzero]
    positivity
  have hdis := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg δ)
  have hsδ := Real.sqrt_mul hs.le δ
  have hr : t ≤ U + V + Real.sqrt (s*δ) / 2 := by
    have h₁ := retained_sum h.threshold_pos a u ha hu (s := δ)
    have h₂ := retained_sum h.threshold_pos b v hb hv (s := k*δ)
    rw [Real.sqrt_mul hk.le] at h₂
    change _ ≤ U + _ at h₁
    change _ ≤ V + _ at h₂
    nlinarith
  have hsqrt : Real.sqrt (s*δ) ≤ Real.sqrt (2*(s*δ)) := by
    apply Real.sqrt_le_sqrt
    linarith [mul_pos hs hδ]
  have ht' : t ≤ 2 * (U+V) := by linarith
  have hUp := retained_power h hδ a u ha hu
  have hVp := retained_power h (mul_pos hk hδ) b v hb hv
  change U ^ p ≤ _ at hUp
  change V ^ p ≤ _ at hVp
  have hpow : t ^ p ≤ 2 ^ p * (2 ^ p * (U ^ p + V ^ p)) := calc
    _ ≤ (2*(U+V)) ^ p := Real.rpow_le_rpow ht ht' (by norm_num [p])
    _ = 2 ^ p * (U+V)^p := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      gcongr
      exact add_rpow_bound U V hU hV
  calc
    _ ≤ C * (s*δ) ^ (-1/4 : ℝ) * t ^ p := (h.bound _ (mul_pos hs hδ) _ ht).2.1
    _ ≤ C * (s*δ) ^ (-1/4 : ℝ) * (2 ^ p * (2 ^ p * (U ^ p + V ^ p))) := by gcongr
    _ ≤ C * (s*δ) ^ (-1/4 : ℝ) * (2 ^ p * (2 ^ p *
          ((∑ i, a i) ^ (3/2 : ℝ) * (δ ^ (1/4 : ℝ) / c * ∑ i, a i * d.B δ (u i)) +
           (∑ i, b i) ^ (3/2 : ℝ) *
             ((k*δ) ^ (1/4 : ℝ) / c * ∑ i, b i * d.B (k*δ) (v i))))) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hs.le hδ.le, Real.mul_rpow hk.le hδ.le,
        show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hδ.le]
      unfold p
      have hp : δ ^ (1/4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
      field_simp

end SigmaModel.Compact.AllocationProof

