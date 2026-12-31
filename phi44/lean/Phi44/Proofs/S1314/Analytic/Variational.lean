module

public import Phi44.Proofs.S1314.Analytic.Resolvent
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Variational identification of the scalar resolvent

The minimum of the form on the mean-one affine slice equals the reciprocal
of the scalar resolvent. The same value is obtained on a dense linear
subspace of the energy space.
-/

public section

open scoped InnerProductSpace
open InnerProductSpace

namespace Phi44.Proofs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The inverse of the variational value is the scalar matrix element of the
weak resolvent. It suffices that the minimum be given on a dense subspace. -/
theorem inverse_variational_value_eq_pairing
    (A : V →L[ℂ] V) (hs : A.toLinearMap.IsSymmetric)
    {a : ℝ} (ha : 0 < a) (hc : ∀ x : V, a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re)
    (v : V) (D : Submodule ℂ V) (hD : Dense (D : Set V)) {m : ℝ}
    (hm : IsLeast {q : ℝ | ∃ x ∈ D, ⟪v, x⟫_ℂ = 1 ∧ q = (⟪x, A x⟫_ℂ).re} m) :
    ⟪v, Ring.inverse A v⟫_ℂ = (m : ℂ)⁻¹ := by
  obtain ⟨e, he⟩ := isUnit_of_complex_coercive A ha hc
  let w := Ring.inverse A v
  let L : V →L[ℂ] ℂ := innerSL ℂ v
  let Q (x : V) := (⟪x, A x⟫_ℂ).re
  have hw : A w = v := by
    change (A * Ring.inverse A) v = v
    rw [← he, Ring.inverse_unit, Units.mul_inv, one_apply_eq_self]
  obtain ⟨x₀, hx₀D, hx₀L, _⟩ := hm.1
  have hx₀ : L x₀ = 1 := hx₀L
  have hwne : w ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hw
    simp [← hw] at hx₀L
  have hpos : 0 < Q w := (mul_pos ha (pow_pos (norm_pos_iff.mpr hwne) 2)).trans_le (hc w)
  have hreal : L w = (Q w : ℂ) := by
    change ⟪v, w⟫_ℂ = _
    rw [← hw]
    have hsym : ⟪A w, w⟫_ℂ = ⟪w, A w⟫_ℂ := hs w w
    have him : (⟪w, A w⟫_ℂ).im = 0 := by
      have hh := congrArg Complex.im ((inner_conj_symm (A w) w).trans hsym)
      change -(⟪w, A w⟫_ℂ).im = (⟪w, A w⟫_ℂ).im at hh
      linarith
    rw [hsym]
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using him)
  let w₀ := (L w)⁻¹ • w
  have hLw : L w ≠ 0 := by rw [hreal]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hw₀ : L w₀ = 1 := by
    rw [show w₀ = (L w)⁻¹ • w from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hLw]
  have hw₀A : A w₀ = (L w)⁻¹ • v := by rw [show w₀ = (L w)⁻¹ • w from rfl, map_smul, hw]
  have hval : Q w₀ = (Q w)⁻¹ := by
    have hinner : ⟪v, w₀⟫_ℂ = 1 := hw₀
    change (⟪w₀, A w₀⟫_ℂ).re = _
    rw [hw₀A, inner_smul_right, ← inner_conj_symm, hinner, map_one, mul_one, hreal,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  have hmin (x : V) (hx : L x = 1) : Q w₀ ≤ Q x := by
    let d := x - w₀
    have hd : ⟪v, d⟫_ℂ = 0 := by change L (x - w₀) = 0; rw [map_sub, hx, hw₀, sub_self]
    have hcross : ⟪d, A w₀⟫_ℂ = 0 := by
      rw [hw₀A, inner_smul_right, ← inner_conj_symm, hd, map_zero, mul_zero]
    have hcross' : ⟪w₀, A d⟫_ℂ = 0 := by
      have hs' : ⟪A d, w₀⟫_ℂ = ⟪d, A w₀⟫_ℂ := hs d w₀
      rw [← inner_conj_symm, hs', hcross, map_zero]
    have hsplit : Q x = Q w₀ + Q d := by
      have heq : x = w₀ + d := by dsimp [d]; abel
      conv_lhs => rw [heq]
      simp only [Q, map_add, inner_add_left, inner_add_right, hcross, hcross', add_zero,
        zero_add, Complex.add_re]
    rw [hsplit]
    exact le_add_of_nonneg_right ((mul_nonneg ha.le (sq_nonneg ‖d‖)).trans (hc d))
  have hle : Q w₀ ≤ m := by
    obtain ⟨x, _, hx, rfl⟩ := hm.1
    exact hmin x hx
  let N (x : V) := x + (1 - L x) • x₀
  have hN (x : V) : L (N x) = 1 := by
    simp only [N, map_add, map_smul, smul_eq_mul, hx₀, mul_one, add_sub_cancel]
  have hclosed : IsClosed {x | m ≤ Q (N x)} := isClosed_le continuous_const (by fun_prop)
  have hsub : (D : Set V) ⊆ {x | m ≤ Q (N x)} := by
    intro x hx
    exact hm.2 ⟨N x, D.add_mem hx (D.smul_mem _ hx₀D), hN x, rfl⟩
  have hge : m ≤ Q w₀ := by
    have hh := closure_minimal hsub hclosed (hD w₀)
    change m ≤ Q (N w₀) at hh
    simpa only [N, hw₀, sub_self, zero_smul, add_zero] using hh
  have hm' : m = (Q w)⁻¹ := (le_antisymm hge hle).trans hval
  change L w = (m : ℂ)⁻¹
  rw [hreal, hm', Complex.ofReal_inv, inv_inv]

/-- The normalized scalar form of the weak-resolvent norm estimate. -/
theorem norm_weak_resolvent_pairing_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : V →L[ℂ] V) (J : V →L[ℂ] H) (Jstar : H →L[ℂ] V)
    (hJ : ∀ f x, ⟪x, Jstar f⟫_ℂ = ⟪J x, f⟫_ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : ∀ x : V, a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re)
    (hB : ∀ x : V, b * ‖J x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re)
    (e : H) (he : ‖e‖ = 1) :
    ‖⟪e, J (Ring.inverse A (Jstar e))⟫_ℂ‖ ≤ b⁻¹ := by
  let T := J.comp ((Ring.inverse A).comp Jstar)
  have hT : ‖T‖ ≤ b⁻¹ := norm_weak_resolvent_le A J Jstar hJ ha hb hA hB
  change ‖⟪e, T e⟫_ℂ‖ ≤ b⁻¹
  calc
    _ ≤ ‖e‖ * ‖T e‖ := norm_inner_le_norm _ _
    _ ≤ ‖e‖ * (‖T‖ * ‖e‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ ≤ b⁻¹ := by simpa only [he, one_mul, mul_one] using hT

end Phi44.Proofs
