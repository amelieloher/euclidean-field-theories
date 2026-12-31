module

public import SigmaModel.Statements.Drift.FiniteParts
import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Product Gaussian reference for DriftFiniteJointLaplace, L2217–2224
-/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.DriftFiniteJoint

noncomputable section

theorem product_gaussian_density {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℝ} {B : Matrix J J ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ k : ℝ, 0 < k ∧
      (Bg.gaussianCoords 0 A⁻¹).prod (Bg.gaussianCoords 0 B⁻¹) =
        (volume : Measure ((I → ℝ) × (J → ℝ))).withDensity (fun z =>
          ENNReal.ofReal (k * Real.exp
            (-(z.1 ⬝ᵥ (A *ᵥ z.1)) / 2 - (z.2 ⬝ᵥ (B *ᵥ z.2)) / 2))) := by
  let kA := (Real.sqrt (A⁻¹).det * (2 * Real.pi) ^ ((Fintype.card I : ℝ) / 2))⁻¹
  let kB := (Real.sqrt (B⁻¹).det * (2 * Real.pi) ^ ((Fintype.card J : ℝ) / 2))⁻¹
  have hka : 0 < kA := by unfold kA; positivity [hA.inv.det_pos]
  have hkb : 0 < kB := by unfold kB; positivity [hB.inv.det_pos]
  let a (z : I → ℝ) := kA * Real.exp (-(z ⬝ᵥ (A *ᵥ z)) / 2)
  let b (z : J → ℝ) := kB * Real.exp (-(z ⬝ᵥ (B *ᵥ z)) / 2)
  have ha : Bg.gaussianCoords 0 A⁻¹ = volume.withDensity (fun z => ENNReal.ofReal (a z)) := by
    simpa only [a, kA, Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), sub_zero] using
      Bg.GaussianDensity.proof 0 A⁻¹ hA.inv
  have hb : Bg.gaussianCoords 0 B⁻¹ = volume.withDensity (fun z => ENNReal.ofReal (b z)) := by
    simpa only [b, kB, Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), sub_zero] using
      Bg.GaussianDensity.proof 0 B⁻¹ hB.inv
  have hma : Measurable (fun z => ENNReal.ofReal (a z)) := by
    unfold a dotProduct Matrix.mulVec
    fun_prop
  have hmb : Measurable (fun z => ENNReal.ofReal (b z)) := by
    unfold b dotProduct Matrix.mulVec
    fun_prop
  refine ⟨kA * kB, mul_pos hka hkb, ?_⟩
  rw [ha, hb, prod_withDensity hma hmb]
  congr 1
  funext z
  rw [← ENNReal.ofReal_mul (by unfold a; positivity)]
  congr 1
  unfold a b
  rw [sub_eq_add_neg, Real.exp_add, ← neg_div]
  ring

theorem gaussian_density_integral {E : Type} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure ν] {p : E → ℝ} {k : ℝ} (hk : 0 < k)
    (hp : Measurable p) (hp₀ : ∀ z, 0 ≤ p z)
    (hν : ν = μ.withDensity (fun z => ENNReal.ofReal (k * p z))) :
    (∫ z, p z ∂μ) = k⁻¹ ∧
      (∀ f : E → ℝ, (∫ z, f z * p z ∂μ) = k⁻¹ * ∫ z, f z ∂ν) ∧
      (∀ f : E → ℝ, Integrable (fun z => f z * p z) μ → Integrable f ν) := by
  have hm : Measurable (fun z => ENNReal.ofReal (k * p z)) :=
    (measurable_const.mul hp).ennreal_ofReal
  have hfin : ∀ᵐ z ∂μ, ENNReal.ofReal (k * p z) < ⊤ := ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top
  have h (f : E → ℝ) : (∫ z, f z ∂ν) = k * ∫ z, f z * p z ∂μ := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hm hfin, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg hk.le (hp₀ z)), smul_eq_mul]
    ring
  have hn : (∫ z, p z ∂μ) = k⁻¹ := by
    have h₁ := h (fun _ => 1)
    simp only [integral_const, probReal_univ, one_smul, one_mul] at h₁
    rw [inv_eq_one_div]
    apply (eq_div_iff hk.ne').mpr
    linarith only [h₁, mul_comm k (∫ z, p z ∂μ)]
  refine ⟨hn, ?_, ?_⟩
  · intro f
    rw [h f, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  · intro f hf
    rw [hν, integrable_withDensity_iff_integrable_smul' hm hfin]
    refine (hf.const_mul k).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg hk.le (hp₀ z)), smul_eq_mul]
    ring

end

end SigmaModel.DriftFiniteJoint
