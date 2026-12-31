module

public import KPZ.Proofs.Sec06.ShortInitial.TestBounds

/-! Testing and truncating the long-initial expansion at a lower order. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.ShortInitial

public theorem series_bound (k : ℕ) {u M : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j ≤ k, |b j| ≤ M) :
    |∑ j ∈ Finset.range (k+1), u^j * b j| ≤ (k+1 : ℝ) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : (k+1 : ℝ) * M = ∑ _j ∈ Finset.range (k+1), M := by simp
  rw [he]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hu _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu hu')).trans
    (hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

public theorem scalar_remainder {m : ℕ} (k : ℕ) {u C M : ℝ} (hu : 0 ≤ u)
    (hC : 0 ≤ C) (hM : 0 ≤ M) {ν : PositionMeasures m} {A : ℕ → PositionMeasures m}
    (h : ExpansionError (weightedVariation 1) k C u ν A)
    {f : (Fin m → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ M) :
    |integrateSigned ν f - ∑ j ∈ Finset.range (k+1), u^j * integrateSigned (A j) f| ≤
      M * (C * u^(k+1)) := by
  rw [← poly_integral k u A hf hb, ← signed_sub _ _ hf hb]
  exact signed_bound_one (by positivity) hM h hb

public theorem truncate {m : ℕ} (k : ℕ) {u C M : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M) {ν : PositionMeasures m} {A : ℕ → PositionMeasures m}
    (h : ExpansionError (weightedVariation 1) (2*k+1) C u ν A)
    (hA : ∀ j ≤ 2*k+1, weightedVariation 1 (A j) ≤ ENNReal.ofReal C)
    {f : (Fin m → Plane) → ℝ} (hf : Measurable f) (hb : ∀ X, |f X| ≤ M) :
    |integrateSigned ν f - ∑ j ∈ Finset.range (k+1), u^j * integrateSigned (A j) f| ≤
      ((k : ℝ)+2) * M * C * u^(k+1) := by
  have hh := scalar_remainder _ hu hC hM h hf hb
  rw [show 2*k+1+1 = k+1+(k+1) by omega, Finset.sum_range_add] at hh
  have ht := series_bound k hu hu' (M := M*C)
    (fun j => integrateSigned (A (k+1+j)) f)
    (fun j hj => signed_bound_one hC hM (hA _ (by omega)) hb)
  have he : (∑ j ∈ Finset.range (k+1), u^(k+1+j) * integrateSigned (A (k+1+j)) f) =
      u^(k+1) * ∑ j ∈ Finset.range (k+1), u^j * integrateSigned (A (k+1+j)) f := by
    simp only [pow_add, Finset.mul_sum, mul_assoc]
  rw [he, ← sub_sub] at hh
  refine (abs_sub_le_iff.mp hh).elim ?_
  intro h₁ h₂
  have ht' := mul_le_mul_of_nonneg_left ht (pow_nonneg hu (k+1))
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hu hu' (show k+1 ≤ k+1+(k+1) by omega)) (mul_nonneg hM hC)
  have hu₁ := mul_le_mul_of_nonneg_left (le_abs_self
    (∑ j ∈ Finset.range (k+1), u^j * integrateSigned (A (k+1+j)) f)) (pow_nonneg hu (k+1))
  have hu₂ := mul_le_mul_of_nonneg_left (neg_le_abs
    (∑ j ∈ Finset.range (k+1), u^j * integrateSigned (A (k+1+j)) f)) (pow_nonneg hu (k+1))
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, ht', hp, hu₁, hu₂]

public theorem assemble_truncate {l : ℝ≥0∞} (hl : 1 ≤ l) {T : ℝ} (hT : T ∈ Set.Icc 0 1)
    (a : ObservationShape) (k n : ℕ) (ha : a.size ≤ n) {u C : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hC : 0 ≤ C)
    (ν : ∀ s, PositionMeasures (augmented a s).positions)
    (A : ∀ s, ℕ → PositionMeasures (augmented a s).positions)
    (h : ∀ s ∈ terms a k, ExpansionError (weightedVariation 1) (2*k+1) C u (ν s) (A s))
    (hA : ∀ s ∈ terms a k, ∀ j ≤ 2*k+1, weightedVariation 1 (A s j) ≤ ENNReal.ofReal C)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ X, |f X| ≤ 1) :
    |integrateSigned (assemble a k l T ν) f -
      integrateSigned (expansionPolynomial k u (fun j => assemble a k l T (fun s => A s j))) f| ≤
      coefficientSum k n * (((k : ℝ)+2) * 2^n * C) * u^(k+1) := by
  rw [poly_integral k u _ hf hb, assemble_integral a k hl T ν hf hb]
  simp_rw [fun j => assemble_integral a k hl T (fun s => A s j) hf hb, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (k+1)), ← Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (u^_) (scalar a k _), ← Finset.mul_sum, ← mul_sub]
  rw [mul_assoc (coefficientSum k n)]
  apply scalar_sum_bound a k n ha _ (by positivity)
  intro s hs
  obtain ⟨hm, _, hbf⟩ := lifted_test a s hl hT hf hp hb
  exact truncate k hu hu' hC (by positivity) (h s hs) (hA s hs) hm
    (fun X => (hbf X).trans (pow_le_pow_right₀ (by norm_num)
      (by unfold ObservationShape.size at ha; omega)))

end KPZ.ShortInitial
