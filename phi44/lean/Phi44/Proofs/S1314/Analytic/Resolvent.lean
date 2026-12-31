module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Inversion of coercive operators for Lemma 13.8

The form of the shifted torus operator is represented by a bounded operator on
its energy space. Coercivity on that space gives a unit in the algebra of
bounded operators, so analytic dependence passes to the inverse.
-/

public section

open scoped InnerProductSpace
open InnerProductSpace

namespace Phi44.Proofs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem coercive_bounded_below (A : V →L[ℂ] V) {a : ℝ}
    (hA : ∀ x : V, a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) (x : V) :
    a * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  apply (mul_le_mul_iff_right₀ hx').mp
  calc
    ‖x‖ * (a * ‖x‖) = a * ‖x‖ ^ 2 := by ring
    _ ≤ (⟪x, A x⟫_ℂ).re := hA x
    _ ≤ ‖⟪x, A x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm x (A x)

variable [CompleteSpace V]

/-- A bounded coercive operator on a complex Hilbert space is invertible. -/
theorem isUnit_of_complex_coercive (A : V →L[ℂ] V) {a : ℝ} (ha : 0 < a)
    (hA : ∀ x : V, a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) : IsUnit A := by
  have hb : AntilipschitzWith (Real.toNNReal a⁻¹) A := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr ha.le), ← div_eq_inv_mul, le_div_iff₀ ha]
    exact (mul_comm _ _).trans_le (coercive_bounded_below A hA x)
  have hclosed : IsClosed (A.range : Set V) := hb.isClosed_range A.uniformContinuous
  have : CompleteSpace A.range := hclosed.completeSpace_coe
  have hrange : A.range = ⊤ := by
    rw [← A.range.orthogonal_orthogonal, Submodule.eq_top_iff']
    intro x y hy
    have hz : ⟪A y, y⟫_ℂ = 0 := hy _ ⟨y, rfl⟩
    have hz' : ⟪y, A y⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hz, map_zero]
    have h := hA y
    rw [hz', Complex.zero_re] at h
    have hy' : y = 0 := by
      by_contra hne
      exact (not_le_of_gt (mul_pos ha (pow_pos (norm_pos_iff.mpr hne) 2))) h
    rw [hy', inner_zero_left]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hb.injective, LinearMap.range_eq_top.mp hrange⟩

/-- In a complex analytic family of coercive operators, the inverse is analytic
at every point of coercivity. -/
theorem analyticAt_inverse_of_complex_coercive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E → V →L[ℂ] V)
    {z : E} (hA : AnalyticAt ℂ A z) {a : ℝ} (ha : 0 < a)
    (hcoercive : ∀ x : V, a * ‖x‖ ^ 2 ≤ (⟪x, A z x⟫_ℂ).re) :
    AnalyticAt ℂ (fun w => Ring.inverse (A w)) z := by
  obtain ⟨u, hu⟩ := isUnit_of_complex_coercive (A z) ha hcoercive
  have hinv : AnalyticAt ℂ Ring.inverse (A z) := by
    rw [← hu]
    exact analyticAt_inverse u
  exact hinv.comp hA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If the coercive form also dominates the ambient Hilbert norm through
the energy-space inclusion, the ambient resolvent has the corresponding bound. -/
theorem norm_weak_resolvent_le (A : V →L[ℂ] V) (J : V →L[ℂ] H)
    (Jstar : H →L[ℂ] V) (hJ : ∀ f x, ⟪x, Jstar f⟫_ℂ = ⟪J x, f⟫_ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : ∀ x : V, a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re)
    (hB : ∀ x : V, b * ‖J x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) :
    ‖J.comp ((Ring.inverse A).comp Jstar)‖ ≤ b⁻¹ := by
  obtain ⟨u, rfl⟩ := isUnit_of_complex_coercive A ha hA
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hb.le)
  intro f
  let x := Ring.inverse (u : V →L[ℂ] V) (Jstar f)
  change ‖J x‖ ≤ b⁻¹ * ‖f‖
  by_cases hx : J x = 0
  · rw [hx, norm_zero]
    positivity
  have heq : (u : V →L[ℂ] V) x = Jstar f := by
    change ((u : V →L[ℂ] V) * Ring.inverse (u : V →L[ℂ] V)) (Jstar f) = _
    rw [Ring.inverse_unit, Units.mul_inv, one_apply_eq_self]
  have hnorm : 0 < ‖J x‖ := norm_pos_iff.mpr hx
  rw [← div_eq_inv_mul, le_div_iff₀ hb, mul_comm ‖J x‖ b]
  apply (mul_le_mul_iff_right₀ hnorm).mp
  calc
    ‖J x‖ * (b * ‖J x‖) = b * ‖J x‖ ^ 2 := by ring
    _ ≤ (⟪x, (u : V →L[ℂ] V) x⟫_ℂ).re := hB x
    _ = (⟪J x, f⟫_ℂ).re := by rw [heq, hJ]
    _ ≤ ‖⟪J x, f⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖J x‖ * ‖f‖ := norm_inner_le_norm _ _

/-- Scalar matrix elements of the weak resolvent are analytic. -/
theorem analyticAt_weak_resolvent_pairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E → V →L[ℂ] V)
    (J : V →L[ℂ] H) (u : H) (v : V) {z : E} (hA : AnalyticAt ℂ A z)
    {a : ℝ} (ha : 0 < a) (hcoercive : ∀ x : V, a * ‖x‖ ^ 2 ≤ (⟪x, A z x⟫_ℂ).re) :
    AnalyticAt ℂ (fun w => ⟪u, J (Ring.inverse (A w) v)⟫_ℂ) z := by
  let L := ((innerSL ℂ u).comp J).comp (ContinuousLinearMap.apply ℂ V v)
  have hL : AnalyticAt ℂ L (Ring.inverse (A z)) := L.analyticAt _
  exact hL.comp (f := fun w => Ring.inverse (A w))
    (analyticAt_inverse_of_complex_coercive A hA ha hcoercive)

end Phi44.Proofs
