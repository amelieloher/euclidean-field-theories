module

import KPZ.Proofs.Common.ProductMeasures
import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Statements.Sec05.Comparison
import KPZ.Proofs.Sec05.CountableTests
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Integral

/-!
# Product measures and comparison observables

The bounded signed multiplier can be integrated against probability products,
and the countable tests give measurable comparison defects.
-/

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Comparison

/-- The signed weight in the comparison integrals. -/
@[expose] public noncomputable def weight (η : Mollifier) (d v D : ℝ) (l : ℝ≥0∞)
    (x : Plane) : ℝ :=
  torusPotential η d v l x - periodize l (referenceMultiplier η d v D) x

public theorem continuous_weight (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hD : 0 < D) (hl : 0 < l) (hlt : l < ⊤) :
    Continuous (weight η d v D l) :=
  (moments_continuous_periodized_pairPotential η hd hl).sub
    (Trial.continuous_multiplier η hd hD hl hlt)

public theorem bounded_weight (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hD : 0 < D) (hl : 0 < l) (hlt : l < ⊤)
    (hdl : ENNReal.ofReal d ≤ l) :
    ∃ B, ∀ x, |weight η d v D l x| ≤ B := by
  obtain ⟨B,hB⟩ := Trial.bounded_multiplier (v := v) η hd hD hl hlt
  refine ⟨v * rescale d η.autocorr 0 + B, fun x => ?_⟩
  unfold weight
  have hw := moments_periodized_pairPotential_bounds η hd hv hl hdl x
  exact (abs_sub _ _).trans (add_le_add (by simpa only [torusPotential, abs_of_nonneg hw.1] using hw.2) (hB x))

public theorem star_abs_le {l : ℝ≥0∞} {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : f ∈ starTests l n) (X : Fin n → Plane) : |f X| ≤ 1 := by
  have H := (le_iSup (fun X => ‖f X‖ₑ) X).trans
    ((le_self_add (α := ℝ≥0∞)).trans hf.2.2)
  simpa only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] using H

/-- The absolute integral of the signed multiplier against the two-position marginal. -/
@[expose] public noncomputable def absoluteMass (W : Plane → ℝ) (A : Measure Plane) : ℝ≥0∞ :=
  ∫⁻ y : Plane × Plane, ENNReal.ofReal |W (y.1 - y.2)| ∂A.prod A

public theorem lintegral_firstPair (n : ℕ) {W : Plane → ℝ} (hW : Measurable W)
    (A : Measure Plane) [IsProbabilityMeasure A] :
    (∫⁻ X : Fin (n + 2) → Plane, ENNReal.ofReal |W (X 0 - X 1)| ∂Measure.pi fun _ => A) =
      absoluteMass W A :=
  (KPZ.measurePreserving_firstPair n A).lintegral_comp
    ((hW.comp (measurable_fst.sub measurable_snd)).norm.ennreal_ofReal)

public theorem comparisonDefect_le_absoluteMass {η : Mollifier} {d v D : ℝ} {l : ℝ≥0∞}
    (hW : Measurable (weight η d v D l)) (n : ℕ) (A : Measure Plane) [IsProbabilityMeasure A] :
    comparisonDefect η d v l D n A ≤ absoluteMass (weight η d v D l) A := by
  unfold comparisonDefect
  refine iSup₂_le fun f hf => ?_
  rw [← lintegral_firstPair n hW A]
  have h := enorm_integral_le_lintegral_enorm
    (f := multiplierChange η d v l D f) (μ := Measure.pi fun _ => A)
  refine h.trans (lintegral_mono fun X => ?_)
  rw [multiplierChange, Real.enorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (abs_nonneg _) (star_abs_le hf X))

/-- Product of copies of a Markov kernel, all with the same argument. -/
public theorem measurable_probability_pi {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (κ : Kernel A E) [IsMarkovKernel κ] (n : ℕ) :
    Measurable (fun a => Measure.pi (fun _ : Fin n => κ a)) := by
  let C := Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set E | MeasurableSet s})
  have hC : generateFrom C = (inferInstance : MeasurableSpace (Fin n → E)) :=
    generateFrom_eq_pi (fun _ => generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hC.symm
    (IsPiSystem.pi fun _ : Fin n => isPiSystem_measurableSet)
  intro s hs
  obtain ⟨S,hS,rfl⟩ := hs
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => κ.measurable_coe (hS i (mem_univ i))

public theorem measurable_defect_kernel {η : Mollifier} {d v D : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (n : ℕ) (κ : Kernel Height Plane) [IsMarkovKernel κ]
    (hW : Measurable (weight η d v D l)) {B : ℝ} (hB : ∀ x, |weight η d v D l x| ≤ B) :
    Measurable (fun h => comparisonDefect η d v l D n (κ h)) := by
  let V := fun X : Fin (n + 2) → Plane => weight η d v D l (X 0 - X 1)
  have hV : Measurable V := hW.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  obtain ⟨F, hF, he⟩ := (countableTests l (n + 2) hl hlt).2
  let K : Kernel Height (Fin (n + 2) → Plane) :=
    ⟨fun h => Measure.pi (fun _ => κ h), measurable_probability_pi κ (n + 2)⟩
  have heq (h : Height) :
      comparisonDefect η d v l D n (κ h) = ⨆ k, ‖∫ X, F k X * V X ∂K h‖ₑ :=
    he _ inferInstance V hV ⟨B, fun X => hB _⟩
  simp_rw [heq]
  exact Measurable.iSup fun k => (((hF k).1.continuous.measurable.mul hV).stronglyMeasurable
    |>.integral_kernel (κ := K)).measurable.enorm

end KPZ.Comparison
