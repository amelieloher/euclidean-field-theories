module

public import Phi44.Proofs.S8b.Coef.ShortestLift
public import Phi44.Defs.S8a.Tensor
import Phi44.Proofs.S8b.Coef.BlockAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparing finite and lattice block averages

A uniform error on every lifted fine row also bounds the error between
the normalized torus average and the normalized lattice block average.
The common period of the lattice rows is the next-level block size
(paper lines 2148 and 2168).
-/

open Finset

namespace Phi44.Proofs

/-- Coordinatewise reduction is an equivalence on sites with coordinates
in the positive representative interval. -/
public def coef_finSiteEquiv (N : ℕ) [NeZero N] : (Fin 4 → Fin N) ≃ TorusSite N :=
  Equiv.piCongrRight fun _ => (ZMod.finEquiv N).toEquiv

/-- Comparing each normalized torus row to a lattice row gives an error
of the same size for the corresponding block averages. -/
public theorem coef_finite_block_moment {R L : ℕ} [NeZero R] [NeZero L]
    (F : TorusSite (R * L) → ℝ) (G : Site → ℝ) (E : ℝ)
    (hG : ∀ x w, G (x + (L : ℤ) • w) = G x)
    (hdiff : ∀ x, |F (coef_reduce (R * L) x) - G x| ≤ E) :
    |((R * L : ℕ) : ℝ)⁻¹ ^ 4 * (∑ x, F x) -
      (L : ℝ)⁻¹ ^ 4 * ∑ a : Fin 4 → Fin L, G (fun i => (a i : ℕ))| ≤ E := by
  let S := R * L
  have hS : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  have hval (n : ℕ) [NeZero n] (u : Fin n) : ((ZMod.finEquiv n) u).val = (u : ℕ) := by
    cases n with
    | zero => exact Fin.elim0 u
    | succ n => rfl
  have he (a : Fin 4 → Fin S) : coef_finSiteEquiv S a = coef_reduce S (fun i => (a i : ℕ)) := by
    funext j
    change ZMod.finEquiv S (a j) = (((a j : ℕ) : ℤ) : ZMod S)
    rw [Int.cast_natCast, ← hval S (a j), ZMod.natCast_zmod_val]
  have hsum : (∑ x, F x) =
      ∑ a : Fin 4 → Fin S, F (coef_reduce S (fun i => (a i : ℕ))) := by
    exact (Fintype.sum_equiv (coef_finSiteEquiv S) _ _ fun a => by rw [he]).symm
  have hGavg := coef_blockAverage_mul_period (NeZero.pos L) (NeZero.pos R) G hG
  rw [← hGavg, hsum, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun a _ => hdiff (fun i => (a i : ℕ)))) (by positivity)).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    prod_const, Nat.cast_pow]
  change (S : ℝ)⁻¹ ^ 4 * ((S : ℝ) ^ 4 * E) = E
  field_simp

end Phi44.Proofs
