module

public import KPZ.Proofs.Sec05.Gauss.Config
public import KPZ.Proofs.Sec05.Gauss.Lattice
import KPZ.Proofs.Foundations.Split.Density
import Mathlib.MeasureTheory.Constructions.Pi

/-!
Integration in one position while holding the others fixed. In Step 4, every
pair other than the conditioned pair has at least one such free position.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

@[expose] public noncomputable def gaussPlanarMeasure : Measure Plane :=
  volume.withDensity (fun y => ENNReal.ofReal (heatKernel 1 y))

private theorem gaussPlanarMeasure_probability : IsProbabilityMeasure gaussPlanarMeasure := by
  have H := (Foundations.split_gaussian_density (0 : Plane) 1 one_ne_zero).symm
  simp only [NNReal.coe_one, Real.sqrt_one, zero_add, one_smul, sub_zero] at H
  change gaussPlanarMeasure = _ at H
  rw [H.trans Measure.map_id]
  infer_instance

/-- A uniform conditional integral in one freely varying position can be used
under a weight independent of that position. -/
public theorem gauss_fiber_integral_le {n : ℕ} (i : Fin n)
    {A F : (Fin n → Plane) → ℝ≥0∞} (hA : Measurable A) (hF : Measurable F)
    (hfix : ∀ X y, A (Function.update X i y) = A X) {C : ℝ≥0∞}
    (hbound : ∀ X, (∫⁻ y, F (Function.update X i y) ∂gaussPlanarMeasure) ≤ C) :
    (∫⁻ X, A X * F X ∂stdGaussianConfig n) ≤ C * ∫⁻ X, A X ∂stdGaussianConfig n := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let := gaussPlanarMeasure_probability
    let ν : Measure (Fin n → Plane) := Measure.pi (fun _ => gaussPlanarMeasure)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Plane) i).symm
    have he : MeasurePreserving e (gaussPlanarMeasure.prod ν) (stdGaussianConfig (n + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => gaussPlanarMeasure) i).symm
    have hX (z : Plane) (X : Fin n → Plane) :
        e (z, X) = Function.update (e (0, X)) i z := by
      funext j
      refine i.succAboveCases ?_ (fun k => ?_) j
      · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
          Function.update_self]
      · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_succAbove,
          Function.update_of_ne (Fin.succAbove_ne _ _)]
    have hmeas : Measurable (fun p : Plane × (Fin n → Plane) => A (e p) * F (e p)) :=
      (hA.comp e.measurable).mul (hF.comp e.measurable)
    have hAmeas : Measurable (fun p : Plane × (Fin n → Plane) => A (e p)) :=
      hA.comp e.measurable
    have hAF : Measurable (fun x => A x * F x) := hA.mul hF
    rw [← he.map_eq, lintegral_map hAF e.measurable, lintegral_map hA e.measurable,
      lintegral_prod_symm _ hmeas.aemeasurable, lintegral_prod_symm _ hAmeas.aemeasurable]
    have hcon (y : Plane) (X : Fin n → Plane) : A (e (y, X)) = A (e (0, X)) := by
      rw [hX, hfix]
    simp_rw [hcon]
    simp only [lintegral_const, measure_univ, mul_one]
    have hMA : Measurable (fun X => A (e (0, X))) :=
      (hA.comp e.measurable).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul C hMA]
    apply lintegral_mono
    intro X
    have hMF : Measurable (fun y => F (e (y, X))) :=
      (hF.comp e.measurable).comp (measurable_id.prodMk measurable_const)
    change (∫⁻ y, A (e (0, X)) * F (e (y, X)) ∂gaussPlanarMeasure) ≤ C * A (e (0, X))
    rw [lintegral_const_mul _ hMF, mul_comm C]
    gcongr
    have heq : (fun y => F (e (y, X))) = fun y => F (Function.update (e (0, X)) i y) :=
      funext (fun y => congrArg F (hX y X))
    rw [heq]
    exact hbound (e (0, X))

/-- On one planar Gaussian coordinate, translated periodizations are controlled
by a constant times the Lebesgue integral of the unperiodized weight. -/
public theorem gauss_fiber_periodic_bound :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → ∀ a : Plane,
      ∀ {F : Plane → ℝ≥0∞}, Measurable F →
        (∫⁻ y, ∑' β : lattice l, F (a + y - β) ∂gaussPlanarMeasure) ≤ C * ∫⁻ w, F w := by
  obtain ⟨C, _, hC⟩ := gauss_periodized_heat_bound (by norm_num : (0 : ℝ) < 1)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  intro l hl a F hF
  unfold gaussPlanarMeasure
  rw [gauss_lintegral_periodized (by norm_num : (0 : ℝ) < 1) hl a hF,
    ← lintegral_const_mul _ hF]
  apply lintegral_mono
  intro p
  change ENNReal.ofReal (periodize l (heatKernel 1) (p - a)) * F p ≤ ENNReal.ofReal C * F p
  gcongr
  exact (hC l hl (p - a)).2

end KPZ
