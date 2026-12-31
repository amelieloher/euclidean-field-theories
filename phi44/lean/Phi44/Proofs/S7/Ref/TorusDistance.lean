module

public import Phi44.Defs.Fnd.Defs
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Graph and Euclidean torus distances

The graph distance supplies the Lipschitz weight in the conjugated form of
paper lines 686–702. In four dimensions it differs from the Euclidean
distance by at most a factor of two.
-/

namespace Phi44.Proofs

/-- Circular distance is the absolute value of the shortest residue lift. -/
public theorem cdist_eq_valMinAbs {N : ℕ} [NeZero N] (x y : ZMod N) :
    cdist x y = (x - y).valMinAbs.natAbs := by
  let a := x - y
  have he : y - x = -a := by rw [neg_sub]
  rw [cdist, he, ZMod.valMinAbs_def_pos]
  change min a.val (-a).val = (if a.val ≤ N / 2 then (a.val : ℤ) else a.val - N).natAbs
  by_cases ha : a = 0
  · simp [ha]
  let _ : NeZero a := ⟨ha⟩
  rw [ZMod.val_neg_of_ne_zero]
  have hv := ZMod.val_lt a
  split_ifs with h
  · rw [Int.natAbs_natCast, min_eq_left (by omega)]
  · rw [min_eq_right (by omega)]
    omega

/-- Graph distance is the sum of absolute shortest coordinate lifts. -/
public theorem torusDist1_eq_l1_minLift {N : ℕ} [NeZero N] (x y : TorusSite N) :
    (torusDist1 x y : ℝ) = l1Site (fun j => (x j - y j).valMinAbs) := by
  simp only [torusDist1, l1Site, Nat.cast_sum, cdist_eq_valMinAbs, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]

/-- The triangle inequality for the graph distance. -/
public theorem torusDist1_triangle {N : ℕ} [NeZero N] (x y z : TorusSite N) :
    torusDist1 x z ≤ torusDist1 x y + torusDist1 y z := by
  simp only [torusDist1, ← Finset.sum_add_distrib, cdist_eq_valMinAbs]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show x j - z j = (x j - y j) + (y j - z j) by ring]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- Graph distance is symmetric. -/
public theorem torusDist1_symm {N : ℕ} (x y : TorusSite N) :
    torusDist1 x y = torusDist1 y x := by
  simp only [torusDist1, cdist, min_comm]

/-- The graph distance to a fixed site has Lipschitz constant one in graph distance. -/
public theorem abs_torusDist1_sub_le {N : ℕ} [NeZero N] (x y z : TorusSite N) :
    |(torusDist1 x z : ℝ) - torusDist1 y z| ≤ (torusDist1 x y : ℝ) := by
  have h₁ : (torusDist1 x z : ℝ) ≤ torusDist1 x y + torusDist1 y z := by
    exact_mod_cast torusDist1_triangle x y z
  have h₂ : (torusDist1 y z : ℝ) ≤ torusDist1 x y + torusDist1 x z := by
    rw [torusDist1_symm x y]
    exact_mod_cast torusDist1_triangle y x z
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Euclidean distance is at most graph distance. -/
public theorem torusDist_le_dist1 {N : ℕ} (x y : TorusSite N) :
    torusDist x y ≤ (torusDist1 x y : ℝ) := by
  simp only [torusDist, torusDist1, Nat.cast_sum]
  exact (Real.sqrt_le_iff).mpr ⟨Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _⟩

/-- In dimension four the graph distance is bounded by twice the Euclidean distance. -/
public theorem torusDist1_le_two_dist {N : ℕ} (x y : TorusSite N) :
    (torusDist1 x y : ℝ) ≤ 2 * torusDist x y := by
  let d (j : Fin 4) := (cdist (x j) (y j) : ℝ)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) d (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hc
  simp only [torusDist1, torusDist, Nat.cast_sum]
  change (∑ j, d j) ≤ 2 * Real.sqrt (∑ j, d j ^ 2)
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  nlinarith only [hc]

/-- The graph radius of a centered block is less than twice the block width. -/
public theorem inBlock_dist1_lt {s N : ℕ} (y : TorusSite N) (x : TorusSite (s * N))
    (h : inBlock s y x) : (torusDist1 x (scaleSite s y) : ℝ) < 2 * (s : ℝ) := by
  have hh (j : Fin 4) : (cdist (x j) (scaleSite s y j) : ℝ) < (s : ℝ) / 2 :=
    (Nat.cast_le.mpr (Finset.le_sup (f := fun j => cdist (x j) (scaleSite s y j))
      (Finset.mem_univ j))).trans_lt h
  rw [torusDist1, Nat.cast_sum]
  calc
    _ < ∑ _ : Fin 4, (s : ℝ) / 2 :=
      Finset.sum_lt_sum (fun j _ => (hh j).le) ⟨0, Finset.mem_univ _, hh 0⟩
    _ = _ := by simp; ring

end Phi44.Proofs
