module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepA.Quadratic

/-!
# Reading the Hessian of the second-order expansion

The Gaussian average of the expansion gives the identity at paper line
2053. The integrability of every component is used in splitting the
integral.
-/

open Matrix MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

/-- Assemble the averaged Hessian at the original stiffness. -/
public theorem stepA_hessian_readout (Q : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hQ : Qᵀ = Q) (H P R V E : TorusField N → ℝ) (c : ℝ)
    (he : H = fun φ => (1 / 2 : ℝ) * (φ ⬝ᵥ (Q *ᵥ φ)) + P φ +
      R φ - (1 / 2) * V φ + E φ + c)
    (hP : ContDiff ℝ 2 P) (hR : ContDiff ℝ 2 R) (hV : ContDiff ℝ 2 V) (hE : ContDiff ℝ 2 E)
    (hi : ∀ x y, Integrable (fun φ => hessian P φ x y) (refLaw b m N ν t) ∧
        Integrable (fun φ => hessian R φ x y) (refLaw b m N ν t) ∧
        Integrable (fun φ => hessian V φ x y) (refLaw b m N ν t) ∧
        Integrable (fun φ => hessian E φ x y) (refLaw b m N ν t)) :
    (∀ x y, Integrable (fun φ => hessian H φ x y) (refLaw b m N ν t)) ∧
    refAvgHessian b m N ν t H = Q + refAvgHessian b m N ν t P +
      refAvgHessian b m N ν t R - (1 / 2 : ℝ) • refAvgHessian b m N ν t V +
      refAvgHessian b m N ν t E := by
  let q : TorusField N → ℝ := fun φ => (1 / 2 : ℝ) * (φ ⬝ᵥ (Q *ᵥ φ))
  let d : TorusField N → ℝ := fun _ => c
  have he' : H = q + P + R - (1 / 2 : ℝ) • V + E + d := he
  have hq : ContDiff ℝ 2 q := (stepA_quad_smooth Q).of_le (by simp)
  have hc : ContDiff ℝ 2 d := contDiff_const
  have hmv : ContDiff ℝ 2 ((1 / 2 : ℝ) • V) := hV.const_smul (1 / 2 : ℝ)
  have hqp : ContDiff ℝ 2 (q + P) := hq.add hP
  have hx : ContDiff ℝ 2 (q + P + R) := hqp.add hR
  have hy : ContDiff ℝ 2 (q + P + R - (1 / 2 : ℝ) • V) := hx.sub hmv
  have hz : ContDiff ℝ 2 (q + P + R - (1 / 2 : ℝ) • V + E) := hy.add hE
  have hd0 : iteratedFDeriv ℝ 2 d = 0 := iteratedFDeriv_const_of_ne (by decide) _
  have heq (φ : TorusField N) (x y : TorusSite N) :
      hessian H φ x y =
        Q x y + hessian P φ x y + hessian R φ x y -
          (1 / 2) * hessian V φ x y + hessian E φ x y := by
    have hh := congrFun (congrFun (stepA_quad_hessian Q hQ φ) x) y
    simp only [hessian, Matrix.of_apply, derivEntry] at hh ⊢
    rw [he', iteratedFDeriv_add_apply hz.contDiffAt hc.contDiffAt,
      iteratedFDeriv_add_apply hy.contDiffAt hE.contDiffAt, iteratedFDeriv_sub_apply hx.contDiffAt hmv.contDiffAt,
      iteratedFDeriv_add_apply hqp.contDiffAt hR.contDiffAt,
      iteratedFDeriv_add_apply hq.contDiffAt hP.contDiffAt,
      iteratedFDeriv_const_smul_apply hV.contDiffAt, hd0]
    simp only [Pi.zero_apply, add_zero, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul]
    rw [show q = _ from rfl, hh]
  have : IsProbabilityMeasure (refLaw b m N ν t) := by unfold refLaw; infer_instance
  constructor
  · intro x y
    obtain ⟨hp, hr, hv, he⟩ := hi x y
    simp_rw [heq]
    exact (((integrable_const (Q x y)).add hp).add hr).sub (hv.const_mul _) |>.add he
  · ext x y
    obtain ⟨hp, hr, hv, he⟩ := hi x y
    simp only [refAvgHessian, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp_rw [heq]
    have hqp : Integrable (fun φ => Q x y + hessian P φ x y) (refLaw b m N ν t) :=
      (integrable_const (Q x y)).add hp
    have hqpr : Integrable (fun φ => Q x y + hessian P φ x y + hessian R φ x y)
        (refLaw b m N ν t) := hqp.add hr
    have hv' : Integrable (fun φ => (1 / 2 : ℝ) * hessian V φ x y) (refLaw b m N ν t) :=
      hv.const_mul _
    have hqprv : Integrable (fun φ => Q x y + hessian P φ x y + hessian R φ x y -
        1 / 2 * hessian V φ x y) (refLaw b m N ν t) := hqpr.sub hv'
    rw [integral_add hqprv he, integral_sub hqpr hv', integral_add hqp hr,
      integral_add (integrable_const (Q x y)) hp, integral_const_mul]
    simp

end Phi44.Proofs
