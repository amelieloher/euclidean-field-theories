module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Periodic
import KPZ.Proofs.Common.Cell

/-!
# Cylinder observables in (2.4)

Integration against a smooth periodic spatial test is a continuous linear functional.
The derivative of a cylinder observable is obtained by the Fréchet chain rule.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.HelfferSjostrand.Equation

variable {l : ℝ≥0∞} {m : ℕ}

/-- A continuous spatial test is integrable over the fundamental cell. -/
public theorem integrable_weight (hl : 0 < l) (hlt : l < ⊤)
    {e : Plane → ℝ} (he : Continuous e) : IntegrableOn e (cell l) :=
  (he.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)).mono_set
    (cell_subset_ball hl hlt)

private theorem integrable_weighted (g : PeriodicHeight l) {e : Plane → ℝ}
    (he : IntegrableOn e (cell l)) :
    IntegrableOn (fun x => g.1 x * e x) (cell l) :=
  he.bdd_mul g.1.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (PeriodicHeight.abs_apply_le_norm g x))

private noncomputable def weightedFunctional (e : Plane → ℝ) (he : IntegrableOn e (cell l)) :
    PeriodicHeight l →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x in cell l, g.1 x * e x
      map_add' := fun g h => by
        change (∫ x in cell l, (g.1 x + h.1 x) * e x) =
          (∫ x in cell l, g.1 x * e x) + ∫ x in cell l, h.1 x * e x
        simp_rw [add_mul]
        exact integral_add (integrable_weighted g he) (integrable_weighted h he)
      map_smul' := fun c g => by
        change (∫ x in cell l, (c * g.1 x) * e x) = c * ∫ x in cell l, g.1 x * e x
        simp_rw [mul_assoc]
        exact integral_const_mul _ _ }
    (∫ x in cell l, ‖e x‖) (fun g => by
      calc
        ‖∫ x in cell l, g.1 x * e x‖ ≤ ∫ x in cell l, ‖g.1 x * e x‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ x in cell l, ‖g‖ * ‖e x‖ := by
          apply integral_mono (integrable_weighted g he).norm (he.norm.const_mul _)
          intro x
          change ‖g.1 x * e x‖ ≤ ‖g‖ * ‖e x‖
          rw [norm_mul, Real.norm_eq_abs (g.1 x)]
          exact mul_le_mul_of_nonneg_right (PeriodicHeight.abs_apply_le_norm g x)
            (norm_nonneg _)
        _ = (∫ x in cell l, ‖e x‖) * ‖g‖ := by rw [integral_const_mul, mul_comm])

/-- The tuple of tested spatial coefficients of a height. -/
public noncomputable def cylinderReadout (hl : 0 < l) (hlt : l < ⊤)
    (e : Fin m → Plane → ℝ) (he : ∀ i, Continuous (e i)) :
    PeriodicHeight l →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => weightedFunctional (e i) (integrable_weight hl hlt (he i))

@[simp] public theorem cylinderReadout_apply (hl : 0 < l) (hlt : l < ⊤)
    (e : Fin m → Plane → ℝ) (he : ∀ i, Continuous (e i))
    (g : PeriodicHeight l) (i : Fin m) :
    cylinderReadout hl hlt e he g i = ∫ x in cell l, g.1 x * e i x := by
  unfold cylinderReadout weightedFunctional
  rfl

/-- Smoothness and polynomial growth of the cylinder derivative in (2.4). -/
public theorem cylinder_contDiff_growth (L : PeriodicHeight l →L[ℝ] (Fin m → ℝ))
    {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbound : ∃ C N : ℝ, ∀ y, ‖iteratedFDeriv ℝ 1 φ y‖ ≤ C * (1 + ‖y‖) ^ N) :
    ContDiff ℝ 1 (φ ∘ L) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ g, ‖fderiv ℝ (φ ∘ L) g‖ ≤ C * (1 + ‖g‖) ^ N := by
  refine ⟨hφ.comp L.contDiff, ?_⟩
  obtain ⟨C, N, hC⟩ := hbound
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge N
  let K := 1 + ‖L‖
  have hK : 0 ≤ K := by positivity
  refine ⟨‖L‖ * max C 0 * K ^ n, n, fun g => ?_⟩
  have hd := ((hφ.differentiable one_ne_zero (L g)).hasFDerivAt.comp g L.hasFDerivAt)
  rw [hd.fderiv]
  have hb : 1 + ‖L g‖ ≤ K * (1 + ‖g‖) := by
    have H := L.le_opNorm g
    dsimp only [K]
    nlinarith only [H, norm_nonneg L, norm_nonneg g]
  have hpow : (1 + ‖L g‖) ^ N ≤ (K * (1 + ‖g‖)) ^ n := by
    rw [← Real.rpow_natCast]
    calc
      _ ≤ (1 + ‖L g‖) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) hn
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hb (by positivity)
  have he := hC (L g)
  rw [norm_iteratedFDeriv_one] at he
  calc
    ‖(fderiv ℝ φ (L g)).comp L‖ ≤ ‖fderiv ℝ φ (L g)‖ * ‖L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (max C 0 * (K * (1 + ‖g‖)) ^ n) * ‖L‖ :=
      mul_le_mul_of_nonneg_right (he.trans (mul_le_mul (le_max_left _ _) hpow
        (by positivity) (le_max_right _ _))) (norm_nonneg _)
    _ = _ := by rw [mul_pow]; ring

end KPZ.HelfferSjostrand.Equation
