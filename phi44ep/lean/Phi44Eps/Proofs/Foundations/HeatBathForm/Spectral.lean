module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The spectral measure of a bounded positive operator, with the weight `x`

Paper `paper/phi44eps.tex`, lines 9407–9410. For a bounded positive operator `A` on a complex Hilbert space and a vector `v` the functional `g ↦ ⟨v, A g(A) v⟩` on the continuous functions on the
spectrum is positive. The theorem of Riesz, Markov and Kakutani gives a measure `ϱ` on `[0,∞)` of the mass `⟨v, A v⟩` with `⟨v, v - F⟩ = ∫ (κ + x)⁻¹ ϱ(dx)` for the solution `F` of `F + κ⁻¹ A F = v`.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace CompactlySupported

namespace Phi44Eps.Proofs.HeatBathForm

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : K →L[ℂ] K}

private theorem spectrum_nonneg_of_isPositive (hA : A.IsPositive) (x : spectrum ℝ A) : 0 ≤ (x : ℝ) :=
  spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hA) x.2

/-- The functional `g ↦ ⟨v, A g(A) v⟩`. -/
private noncomputable def weightedFunctional (hA : A.IsPositive) (v : K) : C_c(spectrum ℝ A, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun g => (⟪v, cfcHom hA.isSelfAdjoint ((ContinuousMap.restrict (spectrum ℝ A) (.id ℝ)) * g.toContinuousMap) v⟫_ℂ).re
      map_add' := fun g h => by
        change (⟪v, cfcHom hA.isSelfAdjoint (_ * (g.toContinuousMap + h.toContinuousMap)) v⟫_ℂ).re = _
        rw [mul_add, map_add, _root_.add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c g => by
        change (⟪v, cfcHom hA.isSelfAdjoint (_ * (c • g.toContinuousMap)) v⟫_ℂ).re = _
        rw [mul_smul_comm, map_smul, _root_.smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
        rfl }
    fun g hg => by
      have h : 0 ≤ cfcHom hA.isSelfAdjoint ((ContinuousMap.restrict (spectrum ℝ A) (.id ℝ)) * g.toContinuousMap) :=
        cfcHom_nonneg_iff hA.isSelfAdjoint |>.2 fun x => mul_nonneg (spectrum_nonneg_of_isPositive hA x) (hg x)
      exact (ContinuousLinearMap.nonneg_iff_isPositive.1 h).re_inner_nonneg_right v

/-- `v - F = A (κ + A)⁻¹ v`, with the functional calculus. -/
private theorem sub_resolvent_eq (hA : A.IsPositive) {κ : ℝ} (hκ : κ ≠ 0) {v F : K} (hF : F + κ⁻¹ • A F = v) {g : C(spectrum ℝ A, ℝ)} (hpos : ∀ x : spectrum ℝ A, κ + (x : ℝ) ≠ 0)
    (hg : ∀ x, g x = (κ + (x : ℝ))⁻¹) : v - F = cfcHom (R := ℝ) hA.isSelfAdjoint (ContinuousMap.restrict (spectrum ℝ A) (.id ℝ) * g) v := by
  let i : C(spectrum ℝ A, ℝ) := ContinuousMap.restrict (spectrum ℝ A) (.id ℝ)
  let Φ := cfcHom (R := ℝ) hA.isSelfAdjoint
  have hi : Φ i = A := cfcHom_id hA.isSelfAdjoint
  have hc : g * (κ • 1 + i) = 1 := by
    ext x
    change g x * (κ * 1 + (x : ℝ)) = 1
    rw [hg, mul_one, inv_mul_cancel₀ (hpos x)]
  have h1 : Φ g (κ • F + A F) = F := by
    have h := congrArg (fun T => Φ T F) hc
    simp only [map_mul, map_add, map_smul, map_one, hi] at h
    exact h
  have h2 : v = κ⁻¹ • (κ • F + A F) := by rw [smul_add, smul_smul, inv_mul_cancel₀ hκ, one_smul, hF]
  have h3 : Φ g v = κ⁻¹ • F := by rw [h2, ContinuousLinearMap.map_smul_of_tower, h1]
  change v - F = Φ (i * g) v
  rw [map_mul, hi, mul_apply_eq_comp, h3, ContinuousLinearMap.map_smul_of_tower, ← hF, add_sub_cancel_left]

/-- **The weighted spectral measure.** -/
theorem exists_weighted_spectral_measure (hA : A.IsPositive) (v : K) :
    ∃ ϱ : Measure ℝ, IsFiniteMeasure ϱ ∧ ϱ (Iio 0) = 0 ∧ ϱ.real univ = (⟪v, A v⟫_ℂ).re ∧
      ∀ κ : ℝ, 0 < κ → ∀ F : K, F + κ⁻¹ • A F = v → (⟪v, v - F⟫_ℂ).re = ∫ x, (κ + x)⁻¹ ∂ϱ := by
  let Λ := weightedFunctional hA v
  let i : C(spectrum ℝ A, ℝ) := ContinuousMap.restrict (spectrum ℝ A) (.id ℝ)
  let Φ := cfcHom (R := ℝ) hA.isSelfAdjoint
  have hi : Φ i = A := cfcHom_id hA.isSelfAdjoint
  let σ : Measure (spectrum ℝ A) := RealRMK.rieszMeasure Λ
  have hfin : IsFiniteMeasure σ := ⟨isCompact_univ.measure_lt_top⟩
  have hσ (g : C(spectrum ℝ A, ℝ)) : ∫ x, g x ∂σ = (⟪v, Φ (i * g) v⟫_ℂ).re :=
    RealRMK.integral_rieszMeasure Λ ⟨g, HasCompactSupport.of_compactSpace g⟩
  have hm : Measurable ((↑) : spectrum ℝ A → ℝ) := measurable_subtype_coe
  refine ⟨σ.map (↑), inferInstance, ?_, ?_, fun κ hκ F hF => ?_⟩
  · rw [Measure.map_apply hm measurableSet_Iio]
    have h : ((↑) : spectrum ℝ A → ℝ) ⁻¹' Iio 0 = ∅ := eq_empty_of_forall_notMem fun x hx => not_lt.2 (spectrum_nonneg_of_isPositive hA x) hx
    rw [h, measure_empty]
  · have h := hσ 1
    rw [mul_one, hi] at h
    rw [← h, map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    simp
  · have hpos (x : spectrum ℝ A) : κ + (x : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hκ (spectrum_nonneg_of_isPositive hA x)).ne'
    let g : C(spectrum ℝ A, ℝ) := ⟨fun x => (κ + (x : ℝ))⁻¹, (continuous_const.add continuous_subtype_val).inv₀ hpos⟩
    have h2 : v - F = Φ (i * g) v := sub_resolvent_eq hA hκ.ne' hF (g := g) hpos fun x => rfl
    rw [integral_map hm.aemeasurable (by fun_prop), h2, ← hσ g]
    rfl

end Phi44Eps.Proofs.HeatBathForm
