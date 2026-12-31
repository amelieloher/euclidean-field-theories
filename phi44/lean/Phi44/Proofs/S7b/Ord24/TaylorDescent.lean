module

public import Phi44.Defs.S7.Admissible
import Phi44.Proofs.S7b.Ord5.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# Taylor descent with the original spatial rate

The quartic average in paper line 1493 uses one Taylor step. Keeping
the spatial rate in this step allows column contraction at the rate
used by the one-sided quartic bound.
-/

open Finset Set
open scoped ContDiff

namespace Phi44.Proofs.Ord24

variable {N : ℕ} [NeZero N]

private theorem exp_product {a b n : ℝ} (hn : 0 ≤ n) :
    Real.exp (a + n * b) ≤ Real.exp ((n + 1) * a) + Real.exp ((n + 1) * b) := by
  rcases le_total a b with hab | hba
  · have hh : a + n * b ≤ (n + 1) * b := by linarith
    exact (Real.exp_le_exp.mpr hh).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  · have hh : a + n * b ≤ (n + 1) * a := by
      linarith only [mul_le_mul_of_nonneg_left hba hn]
    exact (Real.exp_le_exp.mpr hh).trans (le_add_of_nonneg_right (Real.exp_nonneg _))

private theorem growth_sum {r n M : ℝ} (hn : 0 ≤ n)
    (hM : ∀ x : TorusSite N, ∑ u, Real.exp (-r * torusDist x u) ≤ M)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) (z : TorusField N) {k : ℕ}
    (ys : Fin k → TorusSite N) :
    ∑ y, |z y| * envGrowth r w (Fin.cons y ys) (n • z) ≤
      (2 * M) * envGrowth r w ys ((n + 1) • z) := by
  let K (q : ℝ) (x y : TorusSite N) := Real.exp (-q * torusDist x y)
  let W (q : ℝ) (x : TorusSite N) := w x * Real.exp (-q * ∑ i, torusDist x (ys i))
  let Z (a : ℝ) (y : TorusSite N) := Real.exp (a * |z y|)
  have hW₀ (q : ℝ) (x : TorusSite N) : 0 ≤ W q x :=
    mul_nonneg (hw x) (Real.exp_nonneg _)
  have hK₀ (q : ℝ) (x y : TorusSite N) : 0 ≤ K q x y := Real.exp_nonneg _
  have hZ₀ (a : ℝ) (y : TorusSite N) : 0 ≤ Z a y := Real.exp_nonneg _
  have hnorm (n : ℝ) (hn : 0 ≤ n) (x y : TorusSite N) (q : ℝ) :
      Real.exp (-q * torusDist x y + |(n • z) y|) = K q x y * Z n y := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hn, Real.exp_add]
  calc
    _ = ∑ x, ∑ y, ∑ u, W r x * (K r x y * K r x u * (|z y| * Z n u)) := by
      unfold envGrowth
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, Real.exp_add,
        hnorm n hn, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
      dsimp [K, W, Z]
      rw [← mul_sum]
      ring
    _ ≤ ∑ x, ∑ y, ∑ u, W r x *
        (K r x y * K r x u * (Z (n + 1) y + Z (n + 1) u)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun u _ => ?_
      have hZu : |z y| * Z n u ≤ Z (n + 1) y + Z (n + 1) u := by
        calc
          _ ≤ Real.exp |z y| * Real.exp (n * |z u|) :=
            mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
              (Real.add_one_le_exp _)) (Real.exp_nonneg _)
          _ ≤ _ := by rw [← Real.exp_add]; exact exp_product hn
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hZu (mul_nonneg (hK₀ _ _ _) (hK₀ _ _ _))) (hW₀ _ _)
    _ = ∑ x, W r x *
        (2 * (∑ y, K r x y) * (∑ u, K r x u * Z (n + 1) u)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [two_mul]
      simp only [mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
      congr 1
      · exact sum_congr rfl fun y _ => sum_congr rfl fun u _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun u _ => by ring
    _ ≤ ∑ x, W r x * (2 * M * (∑ u, K r x u * Z (n + 1) u)) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hW₀ _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM x) (by norm_num))
        (sum_nonneg fun u _ => mul_nonneg (hK₀ _ _ _) (hZ₀ _ _))
    _ = _ := by
      unfold envGrowth
      simp only [hnorm (n + 1) (by linarith)]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by unfold W; ring

/-- The order-`k` entry between the origin and a displacement is
controlled by the order-`k+1` entries along the segment. -/
public theorem taylorDescent {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    {k : ℕ} {r n M B : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hM : ∀ x : TorusSite N, ∑ u, Real.exp (-r * torusDist x u) ≤ M)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (hnext : ∀ z ys, |derivEntry (k + 1) H z ys| ≤ B * envGrowth r w ys (n • z))
    (z : TorusField N) (ys : Fin k → TorusSite N) :
    |derivEntry k H z ys - derivEntry k H 0 ys| ≤
      B * (2 * M) * envGrowth r w ys ((n + 1) • z) := by
  let f := fun t : ℝ => derivEntry k H (t • z) ys
  let g := fun t : ℝ => ∑ y, z y * derivEntry (k + 1) H (t • z) (Fin.cons y ys)
  have hD (t : ℝ) : HasDerivAt f (g t) t := by
    have hd := (hH.differentiable_iteratedFDeriv (m := k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (t • z)
    have ht : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const z
    have hDD := hd.continuousMultilinear_apply_const (fun i => Pi.single (ys i) (1 : ℝ))
    have hcomp := hDD.hasFDerivAt.comp_hasDerivAt t ht
    let L := fderiv ℝ (fun x => derivEntry k H x ys) (t • z)
    change HasDerivAt f (L z) t at hcomp
    have hcoord (y : TorusSite N) :
        L (Pi.single y 1) = derivEntry (k + 1) H (t • z) (Fin.cons y ys) := by
      unfold L derivEntry
      rw [hd.iteratedFDeriv_succ_apply_left' (m := fun i => Pi.single (Fin.cons y ys i) 1)]
      simp only [Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
    have hsum : L z = g t := by
      rw [congrArg L (pi_eq_sum_univ' z)]
      simp only [map_sum, map_smul, smul_eq_mul, hcoord, g]
    exact hcomp.congr_deriv hsum
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖g t‖ ≤ B * (2 * M) * envGrowth r w ys ((n + 1) • z) := by
    have ht' (x : TorusSite N) : |(n • (t • z)) x| ≤ |(n • z) x| := by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) hn
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∑ y, |z y * derivEntry (k + 1) H (t • z) (Fin.cons y ys)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, B * (|z y| * envGrowth r w (Fin.cons y ys) (n • z)) := by
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((hnext _ _).trans
          (mul_le_mul_of_nonneg_left (ordFive_envGrowth_mono le_rfl hw _ ht') hB)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (growth_sum hn hM hw z ys) hB
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hD t).hasDerivWithinAt) (fun t ht => hg t ⟨ht.1, ht.2.le⟩)
  simpa only [Real.norm_eq_abs, f, zero_smul, one_smul] using h

end Phi44.Proofs.Ord24
