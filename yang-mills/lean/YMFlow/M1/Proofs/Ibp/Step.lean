module

public import YMFlow.M1.Proofs.Ibp.Haar

public section

noncomputable section

open Filter Topology MeasureTheory

namespace YMFlow.M1.Ibp

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem integral_density (c : ℝ) (H : Field (Torus L) (SU N) → ℝ) (hH : Continuous H)
    (g : Field (Torus L) (SU N) → ℝ) :
    ∫ U, g U ∂((haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (c - H U))) =
      ∫ U, Real.exp (c - H U) * g U ∂(haarField L) := by
  have hm : Measurable (fun U : Field (Torus L) (SU N) => ENNReal.ofReal (Real.exp (c - H U))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.sub hH)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext U
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

/-- The identity of integration by parts: `E[(∂u)²] = E[u (∂u ∂H - ∂∂u)]`. -/
theorem ibp_identity (hInv : Facts.Haar.InvStmt N) (c : ℝ) (A : Field (Torus L) (Lie N))
    (H u u1 u2 h : Field (Torus L) (SU N) → ℝ) (hH : Continuous H) (hu : Continuous u)
    (hu1 : Continuous u1) (hu2 : Continuous u2) (hh : Continuous h)
    (du : ∀ V, HasDerivAt (fun t : ℝ => u (expMul (t • A) V)) (u1 V) 0)
    (du1 : ∀ V, HasDerivAt (fun t : ℝ => u1 (expMul (t • A) V)) (u2 V) 0)
    (dH : ∀ V, HasDerivAt (fun t : ℝ => H (expMul (t • A) V)) (h V) 0) :
    ∫ U, u1 U ^ 2 ∂((haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (c - H U))) =
      ∫ U, u U * (u1 U * h U - u2 U)
        ∂((haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (c - H U))) := by
  haveI := isProbabilityMeasure_haarField (N := N) L
  have hE : Continuous (fun U : Field (Torus L) (SU N) => Real.exp (c - H U)) :=
    Real.continuous_exp.comp (continuous_const.sub hH)
  have h0 := integral_deriv_eq_zero hInv A
    (fun U => u U * u1 U * Real.exp (c - H U))
    (fun U => (u1 U ^ 2 + u U * u2 U - u U * u1 U * h U) * Real.exp (c - H U))
    ((hu.mul hu1).mul hE)
    ((((hu1.pow 2).add (hu.mul hu2)).sub ((hu.mul hu1).mul hh)).mul hE)
    (fun V => by
      have e1 := ((du V).mul (du1 V)).mul (((dH V).const_sub c).exp)
      refine e1.congr_deriv ?_
      have e0 := expMul_zero A V
      simp only [Pi.mul_apply, e0]
      ring)
  rw [integral_density c H hH, integral_density c H hH]
  have hint : ∀ g : Field (Torus L) (SU N) → ℝ, Continuous g →
      Integrable (fun U => Real.exp (c - H U) * g U) (haarField L) := fun g hg =>
    (hE.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 := hint (fun U => u1 U ^ 2) (hu1.pow 2)
  have i2 := hint (fun U => u U * (u1 U * h U - u2 U)) (hu.mul ((hu1.mul hh).sub hu2))
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  rw [← h0]
  congr 1
  funext U
  ring

end YMFlow.M1.Ibp
