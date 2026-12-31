module

public import Phi44.Defs.S8a.Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging the moments of a torus sandwich

Translation invariance permits averaging the first coarse index. In the
sandwich this leaves the displacement weight between its two coarse
indices (paper lines 2148–2152).
-/

open Matrix Finset

namespace Phi44.Proofs

/-- The weighted row sum of a translation-invariant sandwich is its
weighted total, averaged over the first coarse index. -/
public theorem coef_torus_sandwich_moment_average
    {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (H : Matrix ι (TorusSite N) ℝ) (D : Matrix ι ι ℝ)
    (hS : MatrixTranslationInvariant (Hᵀ * D * H)) (w : TorusSite N → ℝ) :
    (∑ z, w z * (Hᵀ * D * H) 0 z) =
      (N : ℝ)⁻¹ ^ 4 * ∑ x, ∑ y, D x y * (∑ u, ∑ v, H x u * H y v * w (v - u)) := by
  let S := Hᵀ * D * H
  have hr (u : TorusSite N) : (∑ v, w (v - u) * S u v) = ∑ z, w z * S 0 z := by
    refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun v => ?_
    have h := hS u 0 (v - u)
    simp only [zero_add, sub_add_cancel] at h
    change w (v - u) * S u v = w (v - u) * S 0 (v - u)
    rw [show S u v = S 0 (v - u) from h]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have he : (N : ℝ)⁻¹ ^ 4 * (∑ u, ∑ v, w (v - u) * S u v) = ∑ z, w z * S 0 z := by
    simp only [hr, sum_const, nsmul_eq_mul, Finset.card_univ, TorusSite, Fintype.card_pi,
      Fintype.card_fin, ZMod.card, Finset.prod_const, Nat.cast_pow]
    field_simp
  change _ = _
  rw [← he]
  congr 1
  simp only [S, Matrix.mul_apply, Matrix.transpose_apply, sum_mul, mul_sum]
  have hw (u v : TorusSite N) :
      ∑ y, ∑ x, w (v - u) * (H x u * D x y * H y v) =
        ∑ x, ∑ y, D x y * (H x u * H y v * w (v - u)) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [hw]
  let f (uv : TorusSite N × TorusSite N) (xy : ι × ι) :=
    D xy.1 xy.2 * (H xy.1 uv.1 * H xy.2 uv.2 * w (uv.2 - uv.1))
  calc
    _ = ∑ uv, ∑ xy, f uv xy := by simp only [f, Fintype.sum_prod_type]
    _ = ∑ xy, ∑ uv, f uv xy := sum_comm
    _ = _ := by simp only [f, Fintype.sum_prod_type]

end Phi44.Proofs
