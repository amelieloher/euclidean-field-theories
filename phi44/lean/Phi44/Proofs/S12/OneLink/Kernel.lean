module

public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith

/-!
# Geometry of the embedding of the coarse torus (Lemma 12.1)

For the one-link bounds the coarse site `y` of side `N'` sits at the fine site `b y` of side `b N'`
(`scaleSite`). This file proves that the embedding is injective and multiplies the distance by `b`, and gives the two
summation facts used throughout: a sum over coarse sites is at most the sum over fine sites, and the number of sites of a
block is bounded by a constant depending on `b` only (uniformly in the side).
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem oneLink_val_scale {b N' : ℕ} [NeZero b] [NeZero N'] (y y' : ZMod N') :
    ((((y.val * b : ℕ) : ZMod (b * N')) - ((y'.val * b : ℕ) : ZMod (b * N'))).val) = b * (y - y').val := by
  have hlt : b * (y - y').val < b * N' :=
    Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (Nat.pos_of_ne_zero (NeZero.ne b))
  have hmod : y.val ≡ y'.val + (y - y').val [MOD N'] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp
  have h2 : (((y.val * b : ℕ) : ZMod (b * N'))) = (((y'.val * b + b * (y - y').val : ℕ) : ZMod (b * N'))) := by
    rw [ZMod.natCast_eq_natCast_iff]
    have := Nat.ModEq.mul_left' b hmod
    simpa [mul_add, mul_comm] using this
  rw [h2, Nat.cast_add, add_sub_cancel_left]
  exact ZMod.val_natCast_of_lt hlt

theorem oneLink_cdist_scale {b N' : ℕ} [NeZero b] [NeZero N'] (y y' : ZMod N') :
    cdist (((y.val * b : ℕ) : ZMod (b * N'))) (((y'.val * b : ℕ) : ZMod (b * N'))) = b * cdist y y' := by
  unfold cdist
  rw [oneLink_val_scale y y', oneLink_val_scale y' y, Nat.mul_min_mul_left]

public theorem oneLink_dist_scale {b N' : ℕ} [NeZero b] [NeZero N'] (y y' : TorusSite N') :
    torusDist (scaleSite b y) (scaleSite b y') = b * torusDist y y' := by
  unfold torusDist scaleSite
  have h : ∀ k : Fin 4, ((cdist (((y k).val * b : ℕ) : ZMod (b * N')) (((y' k).val * b : ℕ) : ZMod (b * N')) : ℕ) : ℝ) ^ 2
      = (b : ℝ) ^ 2 * ((cdist (y k) (y' k) : ℕ) : ℝ) ^ 2 := by
    intro k
    rw [oneLink_cdist_scale]; push_cast; ring
  simp_rw [h, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]


public theorem oneLink_scale_injective {b N' : ℕ} [NeZero b] [NeZero N'] :
    Function.Injective (scaleSite (N := N') b) := by
  intro y y' h
  funext k
  have hk := congrFun h k
  unfold scaleSite at hk
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hlt : ∀ z : ZMod N', z.val * b < b * N' := fun z => by
    rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hb
  have := congrArg ZMod.val hk
  rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_natCast_of_lt (hlt _)] at this
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hb this)

public theorem oneLink_sum_scale_le {b N' : ℕ} [NeZero b] [NeZero N'] (f : TorusSite (b * N') → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ z : TorusSite N', f (scaleSite b z) ≤ ∑ x, f x := by
  rw [← Finset.sum_image (f := f) (g := scaleSite b) (fun a _ c _ h => oneLink_scale_injective h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

public theorem oneLink_block_card_le {b N' : ℕ} [NeZero b] [NeZero N'] (y : TorusSite N') :
    ∑ z : TorusSite (b * N'), (if inBlock b y z then (1 : ℝ) else 0) ≤
      Real.exp 1 * coerciveExpMass (1 / b) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  calc ∑ z : TorusSite (b * N'), (if inBlock b y z then (1 : ℝ) else 0)
      ≤ ∑ z : TorusSite (b * N'), Real.exp 1 * Real.exp (-(1 / (b : ℝ)) * torusDist (scaleSite b y) z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        split_ifs with h
        · have hd := coercive_block_radius y z h
          rw [← Real.exp_add, coercive_dist_comm]
          apply Real.one_le_exp
          have : torusDist z (scaleSite b y) / b ≤ 1 := by rw [div_le_one hb]; exact hd
          rw [neg_mul, one_div]; rw [div_eq_inv_mul] at this; linarith
        · positivity
    _ = Real.exp 1 * ∑ z : TorusSite (b * N'), Real.exp (-(1 / (b : ℝ)) * torusDist (scaleSite b y) z) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact coercive_sum_exp _ (by positivity) _

end Phi44.Proofs
