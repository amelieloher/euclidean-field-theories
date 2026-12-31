module

public import Phi44.Defs.S7.Admissible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith

/-!
# Torus distances and sums for Proposition 7.4

These estimates give uniform exponential sums and the envelope decay used at paper lines 887–891.
-/

open scoped Matrix

namespace Phi44.Proofs

public theorem convex_cdist_eq {N : ℕ} [NeZero N] (x y : ZMod N) :
    cdist x y = Int.natAbs (ZMod.valMinAbs (x - y)) := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist, show y - x = -(x - y) by abel]
  by_cases h : x - y = 0
  · simp [h]
  · have : NeZero (x - y) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero (x - y)]

public theorem convex_dist_translate {N : ℕ} (a x y : TorusSite N) :
    torusDist (x + a) (y + a) = torusDist x y := by
  simp only [torusDist, cdist, Pi.add_apply, add_sub_add_right_eq_sub]

public theorem convex_dist_triangle {N : ℕ} [NeZero N] (x y z : TorusSite N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  let v (s t : TorusSite N) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun k => cdist (s k) (t k)
  have hv (s t : TorusSite N) : ‖v s t‖ = torusDist s t := by
    simp [v, torusDist, PiLp.norm_eq_of_L2]
  rw [← hv, ← hv, ← hv]
  refine le_trans ?_ (norm_add_le (v x y) (v y z))
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro k _
  simp only [PiLp.add_apply, v, Real.norm_eq_abs, sq_abs]
  apply pow_le_pow_left₀ (by positivity)
  have h : cdist (x k) (z k) ≤ cdist (x k) (y k) + cdist (y k) (z k) := by
    rw [convex_cdist_eq, convex_cdist_eq, convex_cdist_eq,
      show x k - z k = (x k - y k) + (y k - z k) by abel]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le ..)
  exact_mod_cast h

public theorem convex_dist1_le {N : ℕ} (x y : TorusSite N) :
    (torusDist1 x y : ℝ) ≤ 2 * torusDist x y := by
  let f : Fin 4 → ℝ := fun k => cdist (x k) (y k)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hc
  change (↑(∑ k, cdist (x k) (y k)) : ℝ) ≤ 2 * Real.sqrt (∑ k, f k ^ 2)
  rw [Nat.cast_sum]
  change ∑ k, f k ≤ _
  apply le_of_pow_le_pow_left₀ (n := 2) (by positivity)
  · norm_num
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [mul_comm, show (2 : ℝ) ^ 2 = 4 by norm_num] using hc

/-- A uniform upper bound for the mass of the exponential kernel of rate `r`. -/
public noncomputable def convexExpMass (r : ℝ) : ℝ := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4

public theorem convexExpMass_pos {r : ℝ} (hr : 0 < r) : 0 < convexExpMass r := by
  have h := Real.exp_lt_one_iff.mpr (show -(r / 2) < 0 by linarith)
  unfold convexExpMass
  positivity

private theorem sum_exp_cdist {N : ℕ} [NeZero N] (a : ℝ) (ha : 0 < a) (x : ZMod N) :
    ∑ y : ZMod N, Real.exp (-a * cdist x y) ≤ 2 * (1 - Real.exp (-a))⁻¹ := by
  let lift : ZMod N → ℕ × Bool := fun y =>
    ((x - y).valMinAbs.natAbs, decide (0 ≤ (x - y).valMinAbs))
  have hlift : Function.Injective lift := by
    intro y z h
    have habs : (x - y).valMinAbs.natAbs = (x - z).valMinAbs.natAbs := congrArg Prod.fst h
    have hsign : decide (0 ≤ (x - y).valMinAbs) = decide (0 ≤ (x - z).valMinAbs) := congrArg Prod.snd h
    have hval : (x - y).valMinAbs = (x - z).valMinAbs := by
      by_cases hy : 0 ≤ (x - y).valMinAbs
      · have hz : 0 ≤ (x - z).valMinAbs := by simpa [hy, eq_comm] using hsign
        omega
      · have hz : ¬ 0 ≤ (x - z).valMinAbs := by simpa [hy, eq_comm] using hsign
        omega
    exact sub_right_inj.mp (ZMod.injective_valMinAbs hval)
  have hexp : Summable (fun n : ℕ => Real.exp (-a * n)) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)
  classical
  calc
    _ = ∑ z ∈ Finset.univ.image lift, Real.exp (-a * z.1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hlift h)]
      simp only [lift, convex_cdist_eq]
    _ ≤ ∑ z ∈ (Finset.univ.image lift).image Prod.fst ×ˢ Finset.univ,
        Real.exp (-a * z.1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.exp_nonneg _)
      intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩
    _ = 2 * ∑ n ∈ (Finset.univ.image lift).image Prod.fst, Real.exp (-a * n) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rfl
    _ ≤ 2 * ∑' n : ℕ, Real.exp (-a * n) :=
      mul_le_mul_of_nonneg_left (hexp.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)) (by norm_num)
    _ = _ := by
      simp_rw [mul_comm (-a), Real.exp_nat_mul]
      rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))]

public theorem convex_sum_exp {N : ℕ} [NeZero N] (r : ℝ) (hr : 0 < r) (x : TorusSite N) :
    ∑ y, Real.exp (-r * torusDist x y) ≤ convexExpMass r := by
  calc
    _ ≤ ∑ y, Real.exp (-(r / 2) * (torusDist1 x y : ℝ)) := by
      apply Finset.sum_le_sum
      intro y _
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (convex_dist1_le x y) (show 0 ≤ r / 2 by positivity)
      linarith only [h]
    _ = ∏ k : Fin 4, ∑ y : ZMod N, Real.exp (-(r / 2) * cdist (x k) y) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [torusDist1, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ _ : Fin 4, 2 * (1 - Real.exp (-(r / 2)))⁻¹ :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => sum_exp_cdist _ (by positivity) (x k))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, convexExpMass]

end Phi44.Proofs
