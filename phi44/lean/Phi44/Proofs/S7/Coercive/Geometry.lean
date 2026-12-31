module

public import Phi44.Defs.S7.Capacity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith

/-! # Distance and summation estimates for the multiplier bounds in Lemma 7.6. -/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ}

public theorem coercive_dist_nonneg (x y : TorusSite N) : 0 ≤ torusDist x y :=
  Real.sqrt_nonneg _

public theorem coercive_dist_self (x : TorusSite N) : torusDist x x = 0 := by
  simp [torusDist, cdist]

public theorem coercive_dist_comm (x y : TorusSite N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cdist, min_comm]

private theorem coordinate_dist [NeZero N] (x y : ZMod N) :
    cdist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist, show y - x = -(x - y) by abel]
  by_cases h : x - y = 0
  · simp [h]
  · have : NeZero (x - y) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero (x - y)]

public theorem coercive_dist_triangle [NeZero N] (x y z : TorusSite N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  let v (s t : TorusSite N) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun k => cdist (s k) (t k)
  have hv (s t : TorusSite N) : ‖v s t‖ = torusDist s t := by
    simp [v, torusDist, PiLp.norm_eq_of_L2]
  rw [← hv, ← hv, ← hv]
  refine (le_trans ?_ (norm_add_le (v x y) (v y z)))
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro k _
  simp only [PiLp.add_apply, v, Real.norm_eq_abs, sq_abs]
  apply pow_le_pow_left₀ (by positivity)
  have h : cdist (x k) (z k) ≤ cdist (x k) (y k) + cdist (y k) (z k) := by
    rw [coordinate_dist, coordinate_dist, coordinate_dist,
      show x k - z k = (x k - y k) + (y k - z k) by abel]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le ..)
  exact_mod_cast h

public theorem coercive_dist_increment [NeZero N] (x y o : TorusSite N) :
    |torusDist x o - torusDist y o| ≤ torusDist x y := by
  rw [abs_sub_le_iff]
  constructor
  · linarith only [coercive_dist_triangle x y o]
  · linarith only [coercive_dist_triangle y x o, coercive_dist_comm y x]

public theorem coercive_block_radius {b N' : ℕ} (y : TorusSite N')
    (x : TorusSite (b * N')) (hx : inBlock b y x) : torusDist x (scaleSite b y) ≤ b := by
  have hb : (0 : ℝ) ≤ b := by positivity
  unfold torusDist
  apply (Real.sqrt_le_iff).2
  refine ⟨hb, ?_⟩
  have h (k : Fin 4) : (cdist (x k) (scaleSite b y k) : ℝ) ≤ (b : ℝ) / 2 := by
    refine le_trans (Nat.cast_le.mpr ?_) (le_of_lt hx)
    exact le_sup (f := fun k => cdist (x k) (scaleSite b y k)) (mem_univ k)
  calc
    _ ≤ ∑ _ : Fin 4, ((b : ℝ) / 2) ^ 2 :=
      sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) (h k) 2
    _ = _ := by simp; ring

private theorem sum_coordinate_exp [NeZero N] (a : ℝ) (ha : 0 < a) (x : ZMod N) :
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
    _ = ∑ z ∈ univ.image lift, Real.exp (-a * z.1) := by
      rw [sum_image (fun _ _ _ _ h => hlift h)]
      simp only [lift, coordinate_dist]
    _ ≤ ∑ z ∈ (univ.image lift).image Prod.fst ×ˢ univ, Real.exp (-a * z.1) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.exp_nonneg _)
      intro z hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩
    _ = 2 * ∑ n ∈ (univ.image lift).image Prod.fst, Real.exp (-a * n) := by
      rw [sum_product]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      rfl
    _ ≤ 2 * ∑' n : ℕ, Real.exp (-a * n) :=
      mul_le_mul_of_nonneg_left (hexp.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)) (by norm_num)
    _ = _ := by
      simp_rw [mul_comm (-a), Real.exp_nat_mul]
      rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))]

/-- A bound for the mass of the exponential kernel, uniform in the side of the torus. -/
@[expose] public noncomputable def coerciveExpMass (r : ℝ) : ℝ :=
  (2 * (1 - Real.exp (-(r / 4)))⁻¹) ^ 4

public theorem coerciveExpMass_pos {r : ℝ} (hr : 0 < r) : 0 < coerciveExpMass r := by
  have h := Real.exp_lt_one_iff.mpr (show -(r / 4) < 0 by linarith)
  unfold coerciveExpMass
  positivity

public theorem coercive_sum_exp [NeZero N] (r : ℝ) (hr : 0 < r) (x : TorusSite N) :
    ∑ y, Real.exp (-r * torusDist x y) ≤ coerciveExpMass r := by
  calc
    _ ≤ ∑ y : TorusSite N, Real.exp (-(r / 4) * ∑ k, (cdist (x k) (y k) : ℝ)) := by
      apply sum_le_sum
      intro y _
      have h (k : Fin 4) : (cdist (x k) (y k) : ℝ) ≤ torusDist x y := by
        unfold torusDist
        apply (Real.le_sqrt (by positivity) (by positivity)).mpr
        exact single_le_sum (f := fun i => (cdist (x i) (y i) : ℝ) ^ 2)
          (fun i _ => sq_nonneg _) (mem_univ k)
      have hs := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 4))) => h k
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hs (show 0 ≤ r / 4 by positivity)
      linarith only [this]
    _ = ∏ k : Fin 4, ∑ y : ZMod N, Real.exp (-(r / 4) * cdist (x k) y) := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun y _ => by rw [mul_sum, Real.exp_sum]
    _ ≤ ∏ _ : Fin 4, 2 * (1 - Real.exp (-(r / 4)))⁻¹ :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => sum_coordinate_exp _ (by positivity) (x k))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, coerciveExpMass]

end Phi44.Proofs
