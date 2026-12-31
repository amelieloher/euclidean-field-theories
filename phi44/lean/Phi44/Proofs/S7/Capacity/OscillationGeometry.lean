module

public import Phi44.Proofs.S7.Capacity.Envelope
public import Phi44.Proofs.S7.Capacity.BlockGeometry
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the center of an oscillation

Paper lines 1066–1076 and 1126. The oscillation shifts with an
exponential cost and its weighted sum is stable under convolution
by an envelope of twice the rate.
-/

open Matrix Finset

namespace Phi44.Proofs

public theorem capacity_oscillation_sq {N : ℕ} [NeZero N] (r : ℝ)
    (h : TorusField N) (x : TorusSite N) :
    capacityOscillation r h x ^ 2 = ∑ z, Real.exp (-r * torusDist x z) * (h z - h x) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- The oscillation contains the squared difference of any pair. -/
public theorem capacity_oscillation_diff_sq {N : ℕ} [NeZero N] (r : ℝ)
    (h : TorusField N) (x y : TorusSite N) :
    (h y - h x) ^ 2 ≤ Real.exp (r * torusDist x y) * capacityOscillation r h x ^ 2 := by
  rw [capacity_oscillation_sq]
  have h := single_le_sum (f := fun z => Real.exp (-r * torusDist x z) * (h z - h x) ^ 2)
    (fun z _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_univ y)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

/-- Oscillations at distinct centers differ by at most the exponential
translation cost in paper line 1076. -/
public theorem capacity_oscillation_shift_sq {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (h : TorusField N) (x y : TorusSite N),
      capacityOscillation r h y ^ 2 ≤
        B * Real.exp (r * torusDist x y) * capacityOscillation r h x ^ 2 := by
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass hr
  refine ⟨2 + 2 * K, by positivity, ?_⟩
  intro N _ h x y
  let A := Real.exp (r * torusDist x y)
  have he (z : TorusSite N) :
      Real.exp (-r * torusDist y z) ≤ A * Real.exp (-r * torusDist x z) := by
    dsimp only [A]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (coercive_dist_triangle x y z) hr.le]
  have ht (z : TorusSite N) :
      Real.exp (-r * torusDist y z) * (h z - h y) ^ 2 ≤
        2 * A * (Real.exp (-r * torusDist x z) * (h z - h x) ^ 2) +
          2 * (h y - h x) ^ 2 * Real.exp (-r * torusDist y z) := by
    have hh : (h z - h y) ^ 2 ≤ 2 * (h z - h x) ^ 2 + 2 * (h y - h x) ^ 2 := by
      nlinarith only [sq_nonneg (h z - h x + (h y - h x))]
    nlinarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (-r * torusDist y z)).le,
      mul_le_mul_of_nonneg_right (he z) (sq_nonneg (h z - h x))]
  rw [capacity_oscillation_sq r h y]
  refine (sum_le_sum fun z _ => ht z).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← capacity_oscillation_sq]
  have hh := mul_le_mul (capacity_oscillation_diff_sq r h x y) (hm N y)
    (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity : 0 ≤ A * capacityOscillation r h x ^ 2)
  change _ ≤ (2 + 2 * K) * A * capacityOscillation r h x ^ 2
  linarith only [hh]

/-- Comparison of the coarse block labels in terms of the fine distance. -/
public theorem capacity_coarse_block_distance_of (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) (x y : TorusSite (b * N)) :
    torusDist (capacityBlockIndex hT hb x) (capacityBlockIndex hT hb y) ≤
      4 + (torusDist1 x y : ℝ) / b := by
  let X := capacityBlockIndex hT hb x
  let Y := capacityBlockIndex hT hb y
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ := inBlock_dist1_lt X x (capacityBlockIndex_mem hT hb x)
  have h₂ := inBlock_dist1_lt Y y (capacityBlockIndex_mem hT hb y)
  have h₃ : (torusDist1 (scaleSite b X) (scaleSite b Y) : ℝ) ≤
      (torusDist1 (scaleSite b X) x : ℝ) + (torusDist1 x (scaleSite b Y) : ℝ) := by
    exact_mod_cast torusDist1_triangle (scaleSite b X) x (scaleSite b Y)
  have h₄ : (torusDist1 x (scaleSite b Y) : ℝ) ≤ (torusDist1 x y : ℝ) + (torusDist1 y (scaleSite b Y) : ℝ) := by
    exact_mod_cast torusDist1_triangle x y (scaleSite b Y)
  rw [torusDist1_symm (scaleSite b X) x, torusDist1_scaleSite, Nat.cast_mul] at h₃
  change torusDist X Y ≤ _
  apply le_of_mul_le_mul_left _ hb₀
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hb₀.ne']
  linarith only [mul_le_mul_of_nonneg_left (torusDist_le_dist1 X Y) hb₀.le, h₁, h₂, h₃, h₄]

/-- Weighted sums of squared oscillations can absorb a convolution
at twice the oscillation rate. -/
public theorem capacity_oscillation_envelope {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (h w : TorusField N), (∀ x, 0 ≤ w x) →
      ∑ y, env (2 * r) w ![y] * capacityOscillation r h y ^ 2 ≤
        C * ∑ x, w x * capacityOscillation r h x ^ 2 := by
  obtain ⟨B, hB, hs⟩ := capacity_oscillation_shift_sq hr
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass hr
  refine ⟨B * K, mul_pos hB hK, ?_⟩
  intro N _ h w hw
  simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero, sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, B * (w x * capacityOscillation r h x ^ 2) * Real.exp (-r * torusDist x y) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      refine (mul_le_mul_of_nonneg_left (hs N h x y)
        (mul_nonneg (hw x) (Real.exp_pos _).le)).trans_eq ?_
      have he : Real.exp (-(2 * r) * torusDist x y) * Real.exp (r * torusDist x y) =
          Real.exp (-r * torusDist x y) := by rw [← Real.exp_add]; congr 1; ring
      rw [← he]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hm N x) (mul_nonneg hB.le (mul_nonneg (hw x) (sq_nonneg _)))).trans_eq (by ring)

end Phi44.Proofs
