module

public import SigmaModel.Statements.Join.Variation
public import SigmaModel.Proofs.Join.Variation.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# JoinVariation (A1, P2:L4162–4171 replaced)
Tangency, normalization and its first two derivatives, and the Gram sum.
-/

public section

namespace SigmaModel

open JoinVariationTools
open scoped ENat

namespace JoinVariation

private theorem spin_inner_self (w : Sph 3) :
    inner ℝ (w : Amb 3) (w : Amb 3) = 1 := by
  rw [real_inner_self_eq_norm_sq]
  simp

private theorem vector_tangent (c w : Sph 3) (a : Fin 3) :
    inner ℝ (w : Amb 3) (joinVector c w a) = 0 := by
  simp only [joinVector, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, spin_inner_self, one_mul]
  rw [real_inner_comm (c : Amb 3) (w : Amb 3)]
  unfold joinDefect joinBond
  ring

private theorem drift_tangent (c w : Sph 3) :
    inner ℝ (w : Amb 3) (joinDrift c w) = 0 := by
  simp only [joinDrift, real_inner_smul_right, inner_sub_right, spin_inner_self, mul_one]
  rw [real_inner_comm (c : Amb 3) (w : Amb 3), sub_self, mul_zero]

private theorem raw_ne (c w : Sph 3) (a : Fin 3) (χ τ : ℝ) :
    joinRaw c w a χ τ ≠ 0 := by
  have h : inner ℝ (w : Amb 3) (joinRaw c w a χ τ) = 1 := by
    simp [joinRaw, inner_add_right, real_inner_smul_right, vector_tangent, drift_tangent]
  intro hz
  rw [hz, inner_zero_right] at h
  norm_num at h

private theorem curve_norm (c w : Sph 3) (a : Fin 3) (χ τ : ℝ) :
    ‖joinCurve c w a χ τ‖ = 1 := by
  have hp := norm_pos_iff.mpr (raw_ne c w a χ τ)
  simp [joinCurve, Compact.hat, norm_smul, ne_of_gt hp]

private theorem raw_smooth (c w : Sph 3) (a : Fin 3) (χ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (joinRaw c w a χ) := by
  unfold joinRaw
  fun_prop

private theorem raw_deriv (c w : Sph 3) (a : Fin 3) (χ : ℝ) :
    deriv (joinRaw c w a χ) =
      fun τ => χ • joinVector c w a + (τ * χ ^ 2) • joinDrift c w := by
  funext τ
  have h1 := ((hasDerivAt_id τ).mul_const χ).smul_const (joinVector c w a)
  have h2 := ((((hasDerivAt_pow 2 τ).mul_const (χ ^ 2)).div_const 2)).smul_const
    (joinDrift c w)
  have h : deriv (joinRaw c w a χ) τ = _ := ((h1.const_add (w : Amb 3)).add h2).deriv
  simpa only [joinRaw, id_eq, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    show ∀ t : ℝ, 2 * t * χ ^ 2 / 2 = t * χ ^ 2 by intro t; ring] using h

private theorem raw_deriv_zero (c w : Sph 3) (a : Fin 3) (χ : ℝ) :
    deriv (joinRaw c w a χ) 0 = χ • joinVector c w a := by
  simp [raw_deriv]

private theorem raw_second (c w : Sph 3) (a : Fin 3) (χ : ℝ) :
    deriv (deriv (joinRaw c w a χ)) 0 = χ ^ 2 • joinDrift c w := by
  rw [raw_deriv]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (χ ^ 2)).smul_const
    (joinDrift c w)).const_add (χ • joinVector c w a)
  simpa using h.deriv

private theorem curve_derivatives (c w : Sph 3) (a : Fin 3) (χ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (joinCurve c w a χ) ∧
      joinCurve c w a χ 0 = w ∧
      deriv (joinCurve c w a χ) 0 = χ • joinVector c w a ∧
      deriv (deriv (joinCurve c w a χ)) 0 =
        χ ^ 2 • (joinDrift c w - ‖joinVector c w a‖ ^ 2 • (w : Amb 3)) := by
  have hr0 : joinRaw c w a χ 0 = w := by simp [joinRaw]
  have hn0 : ‖joinRaw c w a χ 0‖ = 1 := by rw [hr0]; simp
  have ht : inner ℝ (joinRaw c w a χ 0) (deriv (joinRaw c w a χ) 0) = 0 := by
    rw [hr0, raw_deriv_zero, real_inner_smul_right, vector_tangent, mul_zero]
  obtain ⟨hs, h0, h1, h2⟩ := normalized_derivatives (raw_smooth c w a χ)
    (raw_ne c w a χ) hn0 ht
  refine ⟨hs, h0.trans hr0, h1.trans (raw_deriv_zero c w a χ), ?_⟩
  change deriv (deriv (joinCurve c w a χ)) 0 = _ at h2
  rw [h2, hr0, raw_deriv_zero, raw_second, real_inner_smul_right, drift_tangent,
    mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_sub,
    smul_smul]

private theorem fixed_curves (c w : Sph 3) (a : Fin 3) (χ τ : ℝ) :
    joinCurve c c a χ τ = c ∧ joinCurve c w a 0 τ = w := by
  have hc : joinDefect c c = 0 := by simp [joinDefect, joinBond]
  constructor
  · simp [joinCurve, Compact.hat, joinRaw, joinVector, joinDrift, hc]
  · simp [joinCurve, Compact.hat, joinRaw]

private theorem coord_inner (w z : Amb 3) :
    ∑ j : Fin 3, w j * z j = inner ℝ w z := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem gram_term (c w z : Sph 3) (j : Fin 3) :
    inner ℝ (joinVector c w j) (joinVector c z j) =
      joinDefect c w * joinDefect c z -
        joinDefect c w * ((z : Amb 3) j * ((z : Amb 3) j - (c : Amb 3) j)) -
        joinDefect c z * ((w : Amb 3) j * ((w : Amb 3) j - (c : Amb 3) j)) +
        ((w : Amb 3) j * (z : Amb 3) j) *
          (joinDefect c w + joinDefect c z - joinBond w z) := by
  simp only [joinVector, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, ite_true, one_mul, mul_one,
    spin_inner_self]
  rw [real_inner_comm (c : Amb 3) (w : Amb 3)]
  simp only [joinDefect, joinBond]
  ring

private theorem coord_defect (c w : Sph 3) :
    ∑ j : Fin 3, (w : Amb 3) j * ((w : Amb 3) j - (c : Amb 3) j) =
      joinDefect c w := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, coord_inner, spin_inner_self]
  rw [real_inner_comm (c : Amb 3) (w : Amb 3)]
  rfl

private theorem gram_sum (c w z : Sph 3) :
    ∑ j : Fin 3, inner ℝ (joinVector c w j) (joinVector c z j) =
      joinDefect c w * joinDefect c z +
        (joinDefect c w + joinDefect c z - joinBond w z) * (1 - joinBond w z) := by
  simp only [gram_term, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    coord_defect, coord_defect, coord_inner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, joinBond]
  ring

private theorem second_sum (c w : Sph 3) (χ : ℝ) :
    ∑ j : Fin 3, deriv (deriv (joinCurve c w j χ)) 0 =
      χ ^ 2 • ((-(1 + 2 * joinDefect c w)) • (w : Amb 3) +
        (1 + joinDefect c w) • (c : Amb 3)) := by
  have h := gram_sum c w w
  have hww : joinBond (w : Amb 3) w = 0 := by simp [joinBond]
  rw [hww] at h
  simp only [real_inner_self_eq_norm_sq, sub_zero] at h
  have hder (j : Fin 3) := (curve_derivatives c w j χ).2.2.2
  simp only [hder]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [h]
  unfold joinDrift
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_sub, smul_smul, Nat.cast_ofNat, smul_add]
  have hcw : inner ℝ (c : Amb 3) (w : Amb 3) = 1 - joinDefect c w := by
    simp [joinDefect, joinBond]
  rw [hcw]
  module

end JoinVariation

open JoinVariation in
theorem JoinVariation.proof : JoinVariation.Stmt := by
  intro c w a
  exact ⟨vector_tangent c w a, drift_tangent c w, fun χ τ =>
    ⟨raw_ne c w a χ τ, curve_norm c w a χ τ⟩, curve_derivatives c w a,
    fixed_curves c w a, gram_sum c w, second_sum c w⟩

end SigmaModel
