module

public import SigmaModel.Proofs.Drift.MapFolding.FiniteMapAlgebra
public import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth
import SigmaModel.Proofs.Drift.OneStep.TimePathPositivity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Combining time derivatives of the Schur term and Gaussian corrections

L2430–L2433. The two correction terms are multiplied by powers of
degree at most two, and the scalar term has the same exponential weight.
-/

public section

open Filter Finset
open scoped Matrix Topology

namespace SigmaModel.DriftMapFold

private theorem power_time_bound (p j : ℕ) (hp : p ≤ 2) {u : ℝ} (hu : |u| ≤ 1) :
    |iteratedDeriv j (fun t : ℝ => t ^ p) u| ≤ 2 := by
  by_cases hj : j ≤ 2
  · interval_cases p <;> interval_cases j <;>
      norm_num [iteratedDeriv_pow, iteratedDeriv_const, iteratedDeriv_fun_id,
        Nat.descFactorial, abs_mul, abs_pow] <;>
      nlinarith [abs_nonneg u, sq_abs u]
  · have h : p < j := by omega
    simp [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem weighted_time_power_product {f : ℝ → ℝ} {u W B : ℝ} {p n : ℕ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hp : p ≤ 2) (hu : |u| ≤ 1)
    (hf : ContDiffAt ℝ n f u)
    (hb : ∀ j ≤ n, W * |iteratedDeriv j f u| ≤ B) :
    ContDiffAt ℝ n (fun t => t ^ p * f t) u ∧
      ∀ j ≤ n, W * |iteratedDeriv j (fun t => t ^ p * f t) u| ≤
        2 * 2 ^ n * B := by
  have hpow : ContDiffAt ℝ n (fun t : ℝ => t ^ p) u := contDiffAt_id.pow p
  refine ⟨hpow.mul hf, fun j hj => ?_⟩
  rw [iteratedDeriv_fun_mul (hpow.of_le (by exact_mod_cast hj))
    (hf.of_le (by exact_mod_cast hj))]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hW).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ range (j + 1), (j.choose k : ℝ) * 2 * B := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have he : k ≤ j := by have := mem_range.mp hk; omega
      calc
        _ = (j.choose k : ℝ) * |iteratedDeriv k (fun t : ℝ => t ^ p) u| *
            (W * |iteratedDeriv (j - k) f u|) := by ring
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_left (power_time_bound p k hp hu) (Nat.cast_nonneg _))
          (hb _ (by omega)) (by positivity) (by positivity)
    _ = 2 * 2 ^ j * B := by
      rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := by gcongr; norm_num

private theorem weighted_time_add {f g : ℝ → ℝ} {u W B D : ℝ} {n : ℕ}
    (hW : 0 ≤ W) (hf : ContDiffAt ℝ n f u) (hg : ContDiffAt ℝ n g u)
    (hb : ∀ j ≤ n, W * |iteratedDeriv j f u| ≤ B)
    (hd : ∀ j ≤ n, W * |iteratedDeriv j g u| ≤ D) :
    ContDiffAt ℝ n (fun t => f t + g t) u ∧
      ∀ j ≤ n, W * |iteratedDeriv j (fun t => f t + g t) u| ≤ B + D := by
  refine ⟨hf.add hg, fun j hj => ?_⟩
  rw [iteratedDeriv_fun_add (hf.of_le (by exact_mod_cast hj))
    (hg.of_le (by exact_mod_cast hj))]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hW).trans
    (by rw [mul_add]; exact add_le_add (hb j hj) (hd j hj))

theorem finite_time_map_entry {d m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (V : ℝ → DriftTensors d X)
    (u : ℝ) (I : Fin m → Y) (w : Fin m → Amb d) :
    let C (t : ℝ) := (Matrix.of (V t).K + Qᵀ * Q)⁻¹
    let S (t : ℝ) : Matrix Y Y ℝ := 1 - Q * C t * Qᵀ
    let A (t : ℝ) := (driftFiniteCorrections Q (V t) m).1 I w
    let H (t : ℝ) := (driftFiniteCorrections Q (V t) m).2 I w
    (∀ y, (∑ x, Q y x) ≠ 0) →
    (∀ᶠ t in 𝓝 u,
      (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (V t).F I w = A w) ∧
      (∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (V t).G I w = A w) ∧
      (C t).PosSemidef) →
    (fun t => driftFiniteMap Q (V t) t m I w) =ᶠ[𝓝 u]
      (fun t => (if h : m = 2 then S t (I ⟨0, by omega⟩) (I ⟨1, by omega⟩) *
        inner ℝ (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) else 0) +
        (if m = 2 then t * A t else if m = 4 then A t else 0) +
        t ^ (3 - m / 2) * H t) := by
  intro C S A H hQ hlocal
  filter_upwards [hlocal] with t ht
  have hs := DriftPlaneMap.gaussian_terms_smooth (n := m) Q (V t) (C t) hQ ht.1 ht.2.1
  rw [finite_map_eq_corrections Q (V t) t m hs.1.contDiffAt hs.2.contDiffAt I w]
  by_cases hm : m = 2
  · subst m
    have hz := finite_map_eq_corrections Q (V t) 0 2 hs.1.contDiffAt hs.2.contDiffAt I w
    have hs' := zero_time_scalar_entry Q (V t)
      (DriftMapOneStepBounds.square_schur_symmetric Q (C t) ht.2.2) I w
    simp only [ite_true, Nat.reduceDiv, Nat.reduceSub, zero_mul,
      zero_pow (by decide : 2 ≠ 0), add_zero] at hz
    rw [hs'] at hz
    simp only [ite_true, Nat.reduceDiv, Nat.reduceSub]
    rw [← hz]
    simp [S, A, H, C]
  · simp [hm, A, H]

theorem weighted_time_map_entry {d m : ℕ} {Y : Type} (dist : Y → Y → ℝ)
    (I : Fin m → Y) (w : Fin m → Amb d)
    {f A H S : ℝ → ℝ} {u a B : ℝ} {n : ℕ}
    (hB : 0 ≤ B) (hu : |u| ≤ 1) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (he : f =ᶠ[𝓝 u] fun t => S t + (if m = 2 then t * A t else if m = 4 then A t else 0) +
      t ^ (3 - m / 2) * H t)
    (hs : ContDiffAt ℝ n S u) (ha : ContDiffAt ℝ n A u) (hh : ContDiffAt ℝ n H u)
    (hS : ∀ j ≤ n, Real.exp (a * ⨆ i, ⨆ l, dist (I i) (I l)) *
      |iteratedDeriv j S u| ≤ B)
    (hA : ∀ j ≤ n, Real.exp (a * ⨆ i, ⨆ l, dist (I i) (I l)) *
      |iteratedDeriv j A u| ≤ B)
    (hH : ∀ j ≤ n, Real.exp (a * ⨆ i, ⨆ l, dist (I i) (I l)) *
      |iteratedDeriv j H u| ≤ B) :
    ContDiffAt ℝ n f u ∧ ∀ j ≤ n, Real.exp (a * ⨆ i, ⨆ l, dist (I i) (I l)) *
      |iteratedDeriv j f u| ≤ (1 + 4 * 2 ^ n) * B := by
  let W := Real.exp (a * ⨆ i, ⨆ l, dist (I i) (I l))
  have hW : 0 ≤ W := Real.exp_nonneg _
  have hB' : B ≤ 2 * 2 ^ n * B := by
    have h : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hfirst : ContDiffAt ℝ n
      (fun t => if m = 2 then t * A t else if m = 4 then A t else 0) u ∧
      ∀ j ≤ n, W * |iteratedDeriv j
        (fun t => if m = 2 then t * A t else if m = 4 then A t else 0) u| ≤
        2 * 2 ^ n * B := by
    rcases hm with rfl | rfl | rfl
    · simpa only [ite_true, pow_one] using
        weighted_time_power_product hW hB (p := 1) (by decide) hu ha hA
    · refine ⟨by simpa using ha, fun j hj => ?_⟩
      simpa only [show (4 : ℕ) ≠ 2 by decide, ite_false, ite_true] using (hA j hj).trans hB'
    · refine ⟨by simp; exact contDiffAt_const, fun j hj => ?_⟩
      simp [show 0 ≤ 2 * 2 ^ n * B by positivity]
  have hsecond := weighted_time_power_product hW hB
    (show 3 - m / 2 ≤ 2 by omega) hu hh hH
  have h := weighted_time_add hW hs hfirst.1 hS hfirst.2
  have h' := weighted_time_add hW h.1 hsecond.1 h.2 hsecond.2
  refine ⟨h'.1.congr_of_eventuallyEq he, fun j hj => ?_⟩
  rw [he.iteratedDeriv_eq j]
  exact (h'.2 j hj).trans_eq (by ring)

end SigmaModel.DriftMapFold
