module

public import SigmaModel.Proofs.Join.Variation.Variation

/-!
# JoinBondVariation (A2 and A4, P2:L4162–4171 replaced)
The bond calculation, using the proved A1.
-/

public section

namespace SigmaModel

open JoinVariationTools
open scoped ENat

private theorem bond_second {W Z : ℝ → Amb 3}
    (hW : ContDiff ℝ (↑(⊤ : ℕ∞)) W) (hZ : ContDiff ℝ (↑(⊤ : ℕ∞)) Z) :
    deriv (deriv (fun τ => joinBond (W τ) (Z τ))) 0 =
      -(inner ℝ (deriv (deriv W) 0) (Z 0) +
        2 * inner ℝ (deriv W 0) (deriv Z 0) +
        inner ℝ (W 0) (deriv (deriv Z) 0)) := by
  have dW := (contDiff_infty_iff_deriv.mp hW).1
  have dZ := (contDiff_infty_iff_deriv.mp hZ).1
  have dW' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hW).2).1
  have dZ' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hZ).2).1
  have hi : deriv (fun τ => joinBond (W τ) (Z τ)) =
      fun τ => -deriv (fun s => inner ℝ (W s) (Z s)) τ := by
    funext τ
    rw [show deriv (fun s => inner ℝ (W s) (Z s)) τ = _ from
      ((dW τ).hasDerivAt.inner ℝ (dZ τ).hasDerivAt).deriv]
    exact (((dW τ).hasDerivAt.inner ℝ (dZ τ).hasDerivAt).const_sub 1).deriv
  rw [hi]
  have h := deriv_inner_second dW dZ (dW' 0) (dZ' 0)
  have h' : DifferentiableAt ℝ (deriv (fun s => inner ℝ (W s) (Z s))) 0 :=
    (contDiff_infty_iff_deriv.mp (hW.inner ℝ hZ)).2.differentiable (by simp) 0
  rw [show deriv (fun τ => -deriv (fun s => inner ℝ (W s) (Z s)) τ) 0 =
    -deriv (deriv (fun s => inner ℝ (W s) (Z s))) 0 from h'.hasDerivAt.neg.deriv, h]

theorem JoinBondVariation.proof : JoinBondVariation.Stmt := by
  have hv := JoinVariation.proof
  intro c w z X Y hX hY s u v D
  have hw1 : inner ℝ (w : Amb 3) (w : Amb 3) = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hz1 : inner ℝ (z : Amb 3) (z : Amb 3) = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hcc : inner ℝ (c : Amb 3) (c : Amb 3) = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hsw : inner ℝ (w : Amb 3) (z : Amb 3) = 1 - s := by simp only [s, joinBond]; ring
  have huw : inner ℝ (c : Amb 3) (w : Amb 3) = 1 - u := by simp only [u, joinDefect, joinBond]; ring
  have hvz : inner ℝ (c : Amb 3) (z : Amb 3) = 1 - v := by simp only [v, joinDefect, joinBond]; ring
  have hD : D = -(inner ℝ (∑ a : Fin 3, deriv (deriv (joinCurve c w a X)) 0) (z : Amb 3) +
      2 * (X * Y * ∑ a : Fin 3, inner ℝ (joinVector c w a) (joinVector c z a)) +
      inner ℝ (w : Amb 3) (∑ a : Fin 3, deriv (deriv (joinCurve c z a Y)) 0)) := by
    simp only [D, joinSecond]
    rw [sum_inner, inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨w1, w2, w3, w4⟩ := (hv c w a).2.2.2.1 X
    obtain ⟨z1, z2, z3, z4⟩ := (hv c z a).2.2.2.1 Y
    rw [bond_second w1 z1, w2, z2, w3, z3, real_inner_smul_left, real_inner_smul_right]
    ring
  have hG := (hv c w 0).2.2.2.2.2.1 z
  rw [(hv c w 0).2.2.2.2.2.2 X, (hv c z 0).2.2.2.2.2.2 Y] at hD
  change ∑ j : Fin 3, inner ℝ (joinVector c w j) (joinVector c z j) =
    u * v + (u + v - s) * (1 - s) at hG
  rw [hG, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    hsw, hvz, real_inner_comm (c : Amb 3) (w : Amb 3), huw] at hD
  have id1 : D = -(X ^ 2 + Y ^ 2) * s ^ 2 - (X ^ 2 - Y ^ 2) * s * (u - v) +
      (X - Y) ^ 2 * (u * v + (u + v - s) * (1 - s)) := by
    rw [hD]; simp only [u, v]; ring
  have bnd : ∀ x y : Sph 3, 0 ≤ joinBond (x : Amb 3) y ∧ joinBond (x : Amb 3) y ≤ 2 := by
    intro x y
    rw [joinBond]
    have hx : ‖(x : Amb 3)‖ = 1 := by simp
    have hy : ‖(y : Amb 3)‖ = 1 := by simp
    have := abs_real_inner_le_norm (x : Amb 3) (y : Amb 3)
    rw [hx, hy, one_mul, abs_le] at this
    constructor <;> linarith [this.1, this.2]
  have hs := bnd w z
  have hu := bnd c w
  have hvv := bnd c z
  change 0 ≤ s ∧ s ≤ 2 at hs
  change 0 ≤ u ∧ u ≤ 2 at hu
  change 0 ≤ v ∧ v ≤ 2 at hvv
  -- s ≤ 2(u+v), (u-v)² ≤ 2s
  have h1 : s ≤ 2 * (u + v) := by
    have : 0 ≤ inner ℝ ((w : Amb 3) + (z : Amb 3) - (2:ℝ) • (c : Amb 3))
        ((w : Amb 3) + (z : Amb 3) - (2:ℝ) • (c : Amb 3)) := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] at this
    rw [real_inner_comm (w : Amb 3) (z : Amb 3), real_inner_comm (c : Amb 3) (w : Amb 3),
      real_inner_comm (c : Amb 3) (z : Amb 3), hw1, hz1, hcc, hsw, huw, hvz] at this
    linarith
  have h2 : (u - v) ^ 2 ≤ 2 * s := by
    have e : u - v = inner ℝ (c : Amb 3) ((z : Amb 3) - (w : Amb 3)) := by
      rw [inner_sub_right, huw, hvz]; ring
    have hc1 : ‖(c : Amb 3)‖ = 1 := by simp
    have := abs_real_inner_le_norm (c : Amb 3) ((z : Amb 3) - (w : Amb 3))
    rw [hc1, one_mul] at this
    have h3 : ‖(z : Amb 3) - (w : Amb 3)‖ ^ 2 = 2 * s := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (w : Amb 3) (z : Amb 3), hw1, hz1, hsw]; ring
    rw [e, ← h3, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  refine ⟨id1, ?_, ?_⟩
  · rw [id1]
    have a1 : 0 ≤ ((X + Y) * s / 2 + (X - Y) * (u - v)) ^ 2 := sq_nonneg _
    have a2 : 0 ≤ (X - Y) ^ 2 * (2 * s - (u - v) ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
    have a3 : 0 ≤ 6 * (u + v) - (u * v + (u + v - s) * (1 - s)) - 2 * s := by
      nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h1), mul_nonneg hs.1 (sub_nonneg.2 hs.2),
        mul_nonneg hu.1 (sub_nonneg.2 hvv.2), mul_nonneg hvv.1 (sub_nonneg.2 hu.2)]
    have a4 := mul_nonneg (sq_nonneg (X - Y)) a3
    have a5 : 0 ≤ ((X - Y) * s) ^ 2 := sq_nonneg _
    linarith
  · intro hzc
    have v0 : v = 0 := by simp only [v, joinDefect, joinBond, hzc, hcc]; ring
    have us : u = s := by
      simp only [u, s, joinDefect, joinBond, hzc]; rw [real_inner_comm]
    rw [id1, v0, us]; ring

end SigmaModel

