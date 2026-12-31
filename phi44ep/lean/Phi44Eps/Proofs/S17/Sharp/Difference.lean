module

public import Phi44Eps.Defs.S16.Sizes
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An even kernel acting on a smooth function

Paper `paper/phi44eps.tex`, lines 7258–7260: an even kernel `g ≥ 0` acts on `e^{tΔ} f` almost as the multiplication by its mass, with the error `C t⁻¹ ∑_y |y|² g(y)`. The paper uses this without a comment. Here: the kernel
`g * p_t - (∑ g) p_t` has the `ℓ¹` norm at most `C t⁻¹ ∑_y |y|² g(y)` on every torus with `t ≤ 2N²` (`exists_even_kernel_le`). The second difference `2p_t - p_t(·+y) - p_t(·-y)` is the convolution of two first differences of
`p_{t/2}`, and a first difference has the `ℓ¹` norm at most `C|y| t^{-1/2}` (`exists_shift_le`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.Sharp

variable {N : ℕ} [NeZero N]

/-- The `ℓ¹` norm of the difference of `f` and its translate. -/
private noncomputable def shiftNorm (f : TorusField N) (y : TorusSite N) : ℝ := ∑ x, |f (x + y) - f x|

private theorem shiftNorm_add (f : TorusField N) (y z : TorusSite N) : shiftNorm f (y + z) ≤ shiftNorm f y + shiftNorm f z := by
  have e : shiftNorm f y = ∑ x, |f (x + z + y) - f (x + z)| := (Equiv.sum_comp (Equiv.addRight z) fun x => |f (x + y) - f x|).symm
  rw [e, shiftNorm, shiftNorm, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [show x + (y + z) = x + z + y by abel]
  exact abs_sub_le _ _ _

private theorem shiftNorm_neg (f : TorusField N) (y : TorusSite N) : shiftNorm f (-y) = shiftNorm f y := by
  rw [shiftNorm, ← Equiv.sum_comp (Equiv.addRight y)]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.coe_addRight, add_neg_cancel_right, abs_sub_comm]

private theorem shiftNorm_zero (f : TorusField N) : shiftNorm f 0 = 0 := by simp [shiftNorm]

private theorem shiftNorm_nsmul (f : TorusField N) (y : TorusSite N) (n : ℕ) : shiftNorm f (n • y) ≤ n * shiftNorm f y := by
  induction n with
  | zero => simp [shiftNorm_zero]
  | succ n ih =>
    rw [succ_nsmul]
    refine (shiftNorm_add f _ _).trans ?_
    push_cast
    linarith

private theorem shiftNorm_zsmul (f : TorusField N) (y : TorusSite N) (n : ℤ) : shiftNorm f (n • y) ≤ |(n : ℝ)| * shiftNorm f y := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using shiftNorm_nsmul f y m
  · rw [neg_smul, shiftNorm_neg]
    simpa using shiftNorm_nsmul f y m

private theorem shiftNorm_le {f : TorusField N} {L : ℝ} (h : ∀ k : Fin 3, shiftNorm f (Pi.single k 1) ≤ L) (y : TorusSite N) : shiftNorm f y ≤ 3 * torusNorm y * L := by
  have e : y = ∑ k, torusRep y k • (Pi.single k 1 : TorusSite N) := by
    funext i
    have h1 := congrFun (torusProj_torusRep y) i
    simp only [torusProj] at h1
    simp [Finset.sum_apply, Pi.single_apply, h1]
  have h2 (s : Finset (Fin 3)) : shiftNorm f (∑ k ∈ s, torusRep y k • (Pi.single k 1 : TorusSite N)) ≤ ∑ k ∈ s, |(torusRep y k : ℝ)| * shiftNorm f (Pi.single k 1) := by
    induction s using Finset.induction_on with
    | empty => simp [shiftNorm_zero]
    | insert i t hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (shiftNorm_add f _ _).trans (add_le_add (shiftNorm_zsmul f _ _) ih)
  have hL : 0 ≤ L := (sum_nonneg fun _ _ => abs_nonneg _).trans (h 0)
  calc shiftNorm f y ≤ ∑ k, |(torusRep y k : ℝ)| * shiftNorm f (Pi.single k 1) := by
        conv_lhs => rw [e]
        exact h2 univ
    _ ≤ ∑ _k : Fin 3, torusNorm y * L := sum_le_sum fun k _ => mul_le_mul (KernelBounds.abs_coord_le_siteNorm _ k) (h k) (sum_nonneg fun _ _ => abs_nonneg _) (FiniteSet.torusNorm_nonneg y)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- A translate of the heat kernel: `∑ₓ |p_{s²}(x+y) - p_{s²}(x)| ≤ C|y|/s` for `1 ≤ s ≤ N`. -/
private theorem exists_shift_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (s : ℝ), 1 ≤ s → s ≤ N → ∀ y : TorusSite N, shiftNorm (torusHeatKernel N (s ^ 2)) y ≤ C * torusNorm y / s := by
  obtain ⟨c, W, D, h⟩ := ObsSize.exists_torusBounds
  have hD : 0 ≤ D 6 := (h 1).const_nonneg 6
  refine ⟨192 * D 6 + 1, by positivity, fun N _ s hs hsN y => ?_⟩
  have hs0 : 0 < s := by linarith
  have h1 (k : Fin 3) : shiftNorm (torusHeatKernel N (s ^ 2)) (Pi.single k 1) ≤ 64 * D 6 / s := by
    have h2 := (h N).riemann s hs
    have hn (x : TorusSite N) : 0 ≤ ((1 + torusNorm x / s) ^ 6)⁻¹ := by
      have := FiniteSet.torusNorm_nonneg x
      positivity
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hn x, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    calc shiftNorm (torusHeatKernel N (s ^ 2)) (Pi.single k 1) ≤ ∑ x : TorusSite N, D 6 * (s ^ 4)⁻¹ * ((1 + torusNorm x / s) ^ 6)⁻¹ :=
          sum_le_sum fun x _ => (h N).differences 6 [k] (by simp) s hs hsN x
      _ ≤ D 6 * (s ^ 4)⁻¹ * (64 * s ^ 3) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  refine (shiftNorm_le h1 y).trans ?_
  have h3 := FiniteSet.torusNorm_nonneg y
  rw [show 3 * torusNorm y * (64 * D 6 / s) = 192 * D 6 * torusNorm y / s by ring]
  gcongr
  linarith

private theorem sum_abs_conv_le (a b : TorusField N) : ∑ x, |∑ z, a (x - z) * b z| ≤ (∑ x, |a x|) * ∑ x, |b x| := by
  calc _ ≤ ∑ x, ∑ z, |a (x - z)| * |b z| := sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun z _ => abs_mul _ _)
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_mul]
        exact congrArg (· * |b z|) (Equiv.sum_comp (Equiv.subRight z) fun x => |a x|)

private theorem second_difference (s t : ℝ) (y x : TorusSite N) :
    ∑ z, (torusHeatKernel N s (x - z + y) - torusHeatKernel N s (x - z)) * (torusHeatKernel N t (z + -y) - torusHeatKernel N t z) =
      2 * torusHeatKernel N (s + t) x - torusHeatKernel N (s + t) (x + y) - torusHeatKernel N (s + t) (x - y) := by
  have h (x : TorusSite N) : ∑ z, torusHeatKernel N s (x - z) * torusHeatKernel N t z = torusHeatKernel N (s + t) x := by
    rw [← Kernels.torusHeatKernel_mul N s t x, ← Equiv.sum_comp (Equiv.subLeft x)]
    exact sum_congr rfl fun z _ => by rw [Equiv.subLeft_apply, sub_sub_cancel]
  have h' (x : TorusSite N) : ∑ z, torusHeatKernel N s (x - z) * torusHeatKernel N t (z - y) = torusHeatKernel N (s + t) (x - y) := by
    rw [← h (x - y), ← Equiv.sum_comp (Equiv.addRight y)]
    exact sum_congr rfl fun z _ => by rw [Equiv.coe_addRight, add_sub_cancel_right, sub_add_eq_sub_sub, sub_right_comm]
  have e1 (z : TorusSite N) : x - z + y = x + y - z := by abel
  simp only [e1, ← sub_eq_add_neg, sub_mul, mul_sub, sum_sub_distrib, h, h']
  rw [add_sub_cancel_right]
  ring

/-- **An even kernel acts on `e^{tΔ}` as its mass** (line 7258): `∑ₓ |(g * p_t)(x) - (∑ g) p_t(x)| ≤ C t⁻¹ ∑_y |y|² g(y)`. -/
theorem exists_even_kernel_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (t : ℝ), 2 ≤ t → t ≤ 2 * (N : ℝ) ^ 2 → ∀ g : TorusField N, (∀ y, 0 ≤ g y) → (∀ y, g (-y) = g y) →
    ∑ x, |∑ y, g y * torusHeatKernel N t (x - y) - (∑ y, g y) * torusHeatKernel N t x| ≤ C / t * ∑ y, g y * torusNorm y ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_shift_le
  refine ⟨C ^ 2, by positivity, fun N _ t ht htN g hg heven => ?_⟩
  set s := √(t / 2) with hs
  have hs2 : s ^ 2 = t / 2 := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
  have hs0 : 0 < s := by linarith
  have hsN : s ≤ N := by
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by linarith⟩
  have key (y : TorusSite N) : ∑ x, |2 * torusHeatKernel N t x - torusHeatKernel N t (x + y) - torusHeatKernel N t (x - y)| ≤ 2 * (C ^ 2 / t) * torusNorm y ^ 2 := by
    have h1 := sum_abs_conv_le (fun x => torusHeatKernel N (s ^ 2) (x + y) - torusHeatKernel N (s ^ 2) x) fun x => torusHeatKernel N (s ^ 2) (x + -y) - torusHeatKernel N (s ^ 2) x
    simp only [second_difference] at h1
    rw [hs2, add_halves, ← hs2] at h1
    refine h1.trans ((mul_le_mul (h N s hs1 hsN y) (h N s hs1 hsN (-y)) (sum_nonneg fun _ _ => abs_nonneg _) ?_).trans_eq ?_)
    · have := FiniteSet.torusNorm_nonneg y
      positivity
    · rw [ObsSize.torusNorm_neg, show C * torusNorm y / s * (C * torusNorm y / s) = C ^ 2 * torusNorm y ^ 2 / s ^ 2 by ring, hs2]
      field_simp
  have e (x : TorusSite N) : ∑ y, g y * torusHeatKernel N t (x - y) - (∑ y, g y) * torusHeatKernel N t x =
      -(1 / 2) * ∑ y, g y * (2 * torusHeatKernel N t x - torusHeatKernel N t (x + y) - torusHeatKernel N t (x - y)) := by
    have e1 : ∑ y, g y * torusHeatKernel N t (x + y) = ∑ y, g y * torusHeatKernel N t (x - y) := by
      rw [← Equiv.sum_comp (Equiv.neg _)]
      exact sum_congr rfl fun y _ => by rw [Equiv.neg_apply, heven, ← sub_eq_add_neg]
    simp only [mul_sub, sum_sub_distrib, e1]
    rw [← sum_mul]
    ring
  calc _ ≤ ∑ x, 1 / 2 * ∑ y, g y * |2 * torusHeatKernel N t x - torusHeatKernel N t (x + y) - torusHeatKernel N t (x - y)| := by
        refine sum_le_sum fun x _ => ?_
        rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => ?_)) (by norm_num)
        rw [abs_mul, abs_of_nonneg (hg y)]
    _ = 1 / 2 * ∑ y, g y * ∑ x, |2 * torusHeatKernel N t x - torusHeatKernel N t (x + y) - torusHeatKernel N t (x - y)| := by
        rw [← mul_sum, sum_comm]
        simp only [mul_sum]
    _ ≤ 1 / 2 * ∑ y, g y * (2 * (C ^ 2 / t) * torusNorm y ^ 2) := by
        gcongr with y
        · exact hg y
        · exact key y
    _ = _ := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun y _ => by ring

end Phi44Eps.Proofs.Sharp
