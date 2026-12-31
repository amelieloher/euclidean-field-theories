module

public import Phi44.Proofs.S12.OneLink.Kernel
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith

/-!
# Every fine site is within `2b` of a coarse site (Lemma 12.1)

The coarse sites `b z` form a net of the fine torus. With the scaling `d(b z, b z') = b d(z, z')` this gives the two facts used in the
growth estimate: `∑_z e^{-(s/b) d(w, b z)}` is bounded above uniformly in `b` and in the side, and below by `e^{-2s}`.
-/

open Finset

namespace Phi44.Proofs

private theorem oneLink_coord_near {b N' : ℕ} [NeZero b] [NeZero N'] (a : ZMod (b * N')) :
    ∃ q : ZMod N', ((cdist a (((q.val * b : ℕ) : ZMod (b * N'))) : ℕ) : ℝ) ≤ b := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : 0 < N' := Nat.pos_of_ne_zero (NeZero.ne N')
  set v := a.val with hv
  have hvlt : v < b * N' := ZMod.val_lt a
  have hq : v / b < N' := by
    rw [Nat.div_lt_iff_lt_mul hb, mul_comm]; exact hvlt
  refine ⟨((v / b : ℕ) : ZMod N'), ?_⟩
  rw [ZMod.val_natCast_of_lt hq]
  have hr : v % b < b := Nat.mod_lt _ hb
  have hbN : b ≤ b * N' := Nat.le_mul_of_pos_right b hN
  have hsub : a - (((v / b * b : ℕ) : ZMod (b * N'))) = ((v % b : ℕ) : ZMod (b * N')) := by
    have : a = ((v : ℕ) : ZMod (b * N')) := (ZMod.natCast_zmod_val a).symm
    rw [this]
    have e : v = v / b * b + v % b := by
      have := Nat.div_add_mod v b
      linarith [mul_comm b (v / b)]
    have h : ((v : ℕ) : ZMod (b * N')) = (((v / b * b : ℕ)) : ZMod (b * N')) + ((v % b : ℕ) : ZMod (b * N')) := by
      rw [← Nat.cast_add, ← e]
    rw [h]
    ring
  have hval : (a - (((v / b * b : ℕ) : ZMod (b * N')))).val = v % b := by
    rw [hsub, ZMod.val_natCast_of_lt (lt_of_lt_of_le hr hbN)]
  unfold cdist
  rw [hval]
  have : min (v % b) ((((v / b * b : ℕ) : ZMod (b * N')) - a).val) ≤ v % b := min_le_left _ _
  exact_mod_cast (this.trans hr.le)

/-- Every fine site is within `2b` of a coarse site `b z`. -/
public theorem oneLink_exists_near {b N' : ℕ} [NeZero b] [NeZero N'] (w : TorusSite (b * N')) :
    ∃ z : TorusSite N', torusDist w (scaleSite b z) ≤ 2 * b := by
  choose q hq using fun k : Fin 4 => oneLink_coord_near (b := b) (N' := N') (w k)
  refine ⟨q, ?_⟩
  unfold torusDist scaleSite
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have : ∑ k : Fin 4, ((cdist (w k) (((q k).val * b : ℕ) : ZMod (b * N')) : ℕ) : ℝ) ^ 2 ≤ ∑ k : Fin 4, (b : ℝ) ^ 2 :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hq k) 2
  calc Real.sqrt _ ≤ Real.sqrt (∑ k : Fin 4, (b : ℝ) ^ 2) := Real.sqrt_le_sqrt this
    _ = 2 * b := by
      rw [show ∑ k : Fin 4, (b : ℝ) ^ 2 = (2 * b) ^ 2 by simp; ring, Real.sqrt_sq (by positivity)]

/-- The sum over coarse sites of `e^{-(s/b) d(w, b z)}` is bounded uniformly in `b` and in the side. -/
public theorem oneLink_sum_coarse_le {b N' : ℕ} [NeZero b] [NeZero N'] {s : ℝ} (hs : 0 < s) (w : TorusSite (b * N')) :
    ∑ z : TorusSite N', Real.exp (-(s / b) * torusDist w (scaleSite b z)) ≤ Real.exp (2 * s) * coerciveExpMass s := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨z₀, hz₀⟩ := oneLink_exists_near w
  calc ∑ z : TorusSite N', Real.exp (-(s / b) * torusDist w (scaleSite b z))
      ≤ ∑ z : TorusSite N', Real.exp (2 * s) * Real.exp (-s * torusDist z₀ z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := coercive_dist_triangle (scaleSite b z₀) w (scaleSite b z)
        rw [oneLink_dist_scale, coercive_dist_comm (scaleSite b z₀) w] at h1
        have h2 : torusDist z₀ z ≤ (2 * b + torusDist w (scaleSite b z)) / b := by
          rw [le_div_iff₀ hb]; nlinarith
        have h3 : s * torusDist z₀ z ≤ s * ((2 * b + torusDist w (scaleSite b z)) / b) :=
          mul_le_mul_of_nonneg_left h2 hs.le
        have h4 : s * ((2 * b + torusDist w (scaleSite b z)) / b) = 2 * s + s / b * torusDist w (scaleSite b z) := by
          field_simp
        nlinarith
    _ = Real.exp (2 * s) * ∑ z : TorusSite N', Real.exp (-s * torusDist z₀ z) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (coercive_sum_exp s hs z₀) (Real.exp_nonneg _)

end Phi44.Proofs
