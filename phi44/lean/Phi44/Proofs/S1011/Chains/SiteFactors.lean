module

public import Phi44.Defs.S7b.LocalFactor
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.Periodization

/-! A coordinate is the contraction of the field with a one-entry matrix
at the centre of its odd block (paper line 3521). -/

open Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

public theorem chains_center_exists (hb : Odd b) (x : TorusSite (b * n)) :
    ∃ y : TorusSite n, inBlock b y x := by
  obtain ⟨r, hr⟩ := hb
  let z (i : Fin 4) := x i + (r : ZMod (b * n))
  let y (i : Fin 4) : ZMod n := ((z i).val / b : ℕ)
  have hy (i) : (y i).val = (z i).val / b :=
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by
      simpa only [Nat.mul_comm] using ZMod.val_lt (z i)))
  have hb₀ : 0 < b := NeZero.pos b
  have hcoord (i) : cdist (x i) (scaleSite b y i) ≤ r := by
    let d : ℤ := ((z i).val % b : ℕ) - (r : ℤ)
    have hd' : |d| ≤ (r : ℤ) := by
      have hh := Nat.mod_lt (z i).val hb₀
      dsimp only [d]
      exact abs_le.mpr ⟨by omega, by omega⟩
    have hd : |(d : ℝ)| ≤ r := by exact_mod_cast hd'
    have he : (d : ZMod (b * n)) = x i - scaleSite b y i := by
      have hh := congrArg (Nat.cast : ℕ → ZMod (b * n)) (Nat.div_add_mod (z i).val b)
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hh
      unfold scaleSite
      rw [hy, Nat.cast_mul]
      simp only [d, Int.cast_sub, Int.cast_natCast]
      dsimp only [z] at hh
      linear_combination hh
    have hh := (cdist_intCast_le d he).trans hd
    exact_mod_cast hh
  refine ⟨y, ?_⟩
  unfold inBlock torusDistInf
  have hbound : (univ.sup fun i => cdist (x i) (scaleSite b y i)) ≤ r :=
    Finset.sup_le fun i _ => hcoord i
  have hcast : ((univ.sup fun i => cdist (x i) (scaleSite b y i) : ℕ) : ℝ) ≤ r := by exact_mod_cast hbound
  have hb' : (b : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
  linarith only [hcast, hb']

/-- The selected coarse centre for a fine site. -/
@[expose] public noncomputable def chainsCentre (hb : Odd b) (x : TorusSite (b * n)) :
    TorusSite n := Classical.choose (chains_center_exists hb x)

/-- A matrix giving a single coordinate of the fine field after contraction. -/
@[expose] public noncomputable def chainsSiteMatrix (hb : Odd b) (c : ℝ) (x : TorusSite (b * n)) :
    Matrix (TorusSite (b * n)) (TorusSite n) ℝ :=
  fun v y => if v = x ∧ y = chainsCentre hb x then exp (-c) else 0

public theorem chains_siteMatrix_bound (hb : Odd b) {c : ℝ} (hc : 0 ≤ c)
    (x v : TorusSite (b * n)) (y : TorusSite n) :
    |chainsSiteMatrix hb c x v y| ≤ exp (-c * torusDist v (scaleSite b y) / b) := by
  unfold chainsSiteMatrix
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [abs_of_nonneg (exp_nonneg _)]
    apply exp_le_exp.mpr
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
    apply (le_div_iff₀ hb').mpr
    exact mul_le_mul_of_nonpos_left
      (coercive_block_radius _ _ (Classical.choose_spec (chains_center_exists hb _))) (neg_nonpos.mpr hc)
  · rw [abs_zero]
    exact exp_nonneg _

public theorem chains_siteMatrix_contract (hb : Odd b) (c : ℝ) (x : TorusSite (b * n))
    (φ : TorusField (b * n)) :
    φ x = exp c * ∑ v, φ v * chainsSiteMatrix hb c x v (chainsCentre hb x) := by
  simp only [chainsSiteMatrix, and_true, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

end Phi44.Proofs
