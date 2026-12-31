module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Norm

/-! # Bounded measurable tests for HistoryInverseEnergy (P2:L2082–2107) -/

public section

open MeasureTheory

namespace SigmaModel.HistoryInverseEnergy

/-- Measurable tests with a pointwise uniform norm bound. -/
structure BoundedMeasurable {A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [Norm V] (f : A → V) : Prop where
  measurable : Measurable f
  bound : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C

namespace BoundedMeasurable

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem comp {V : Type*} [MeasurableSpace V] [Norm V] {f : B → V} {g : A → B}
    (hf : BoundedMeasurable f) (hg : Measurable g) : BoundedMeasurable (f ∘ g) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨hf.measurable.comp hg, C, fun x => hC (g x)⟩

theorem const {V : Type*} [MeasurableSpace V] [Norm V] (c : V) :
    BoundedMeasurable (fun _ : A => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem integrable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [OpensMeasurableSpace V] [SecondCountableTopology V] {f : A → V}
    (hf : BoundedMeasurable f) (μ : Measure A) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (.of_forall hC)

theorem sub {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [MeasurableSub₂ V]
    {f g : A → V} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun a => f a - g a) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.measurable.sub hg.measurable, C + D, fun x =>
    (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul {V : Type*} [NormedRing V] [MeasurableSpace V] [MeasurableMul₂ V]
    {f g : A → V} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun a => f a * g a) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  refine ⟨hf.measurable.mul hg.measurable, max C 0 * max D 0, fun x =>
    (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul (le_max_of_le_left (hC x)) (le_max_of_le_left (hD x))
    (norm_nonneg _) (le_max_right _ _)

theorem norm {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {f : A → V} (hf : BoundedMeasurable f) : BoundedMeasurable (fun a => ‖f a‖) := by
  exact ⟨hf.measurable.norm, by simpa only [Real.norm_eq_abs, abs_norm] using hf.bound⟩

theorem abs {f : A → ℝ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun a => |f a|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

theorem sq {f : A → ℝ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun a => f a ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem ofReal {f : A → ℝ} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun a => (f a : ℂ)) :=
  ⟨Complex.continuous_ofReal.measurable.comp hf.measurable,
    by simpa only [Complex.norm_real] using hf.bound⟩

theorem range_finite {V : Type*} [MeasurableSpace V] [SeminormedAddGroup V] {f : A → V}
    (hf : Measurable f) (h : (Set.range f).Finite) : BoundedMeasurable f := by
  classical
  exact ⟨hf, ∑ x ∈ h.toFinset, ‖x‖, fun a =>
    Finset.single_le_sum (fun i _ => norm_nonneg i) (h.mem_toFinset.mpr (Set.mem_range_self a))⟩

theorem integral_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : A × B → V} (hf : BoundedMeasurable f) (ν : Measure B) [IsFiniteMeasure ν] :
    BoundedMeasurable (fun a => ∫ b, f (a, b) ∂ν) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hf.measurable.stronglyMeasurable.integral_prod_right'.measurable,
    C * ν.real Set.univ, fun a => ?_⟩
  exact norm_integral_le_of_norm_le_const (.of_forall fun b => hC (a, b))

end BoundedMeasurable

/-- The real part of the complex inner product in antilinear-first convention. -/
@[expose] def pairing (a b : ℂ) : ℝ := ((starRingEnd ℂ) a * b).re

theorem pairing_self (a : ℂ) : pairing a a = ‖a‖ ^ 2 := by
  rw [pairing, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem pairing_sub (a b c : ℂ) : pairing a (b - c) = pairing a b - pairing a c := by
  simp [pairing, mul_sub, Complex.sub_re]

theorem pairing_sub_left (a b c : ℂ) : pairing (a - b) c = pairing a c - pairing b c := by
  simp [pairing, sub_mul, Complex.sub_re]

theorem pairing_comm (a b : ℂ) : pairing a b = pairing b a := by
  simp only [pairing, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem pairing_le_norm (a b : ℂ) : |pairing a b| ≤ ‖a‖ * ‖b‖ := by
  simpa [pairing, norm_mul] using Complex.abs_re_le_norm ((starRingEnd ℂ) a * b)

theorem pairing_young (a b : ℂ) : pairing a b ≤ ‖a‖ ^ 2 / 4 + ‖b‖ ^ 2 := by
  have h := (le_abs_self (pairing a b)).trans (pairing_le_norm a b)
  nlinarith [sq_nonneg (‖a‖ / 2 - ‖b‖)]

theorem BoundedMeasurable.pairing {A : Type*} [MeasurableSpace A] {f g : A → ℂ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun a => pairing (f a) (g a)) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  refine ⟨Complex.continuous_re.measurable.comp
    ((Complex.continuous_conj.measurable.comp hf.measurable).mul hg.measurable),
    max C 0 * max D 0, fun a => ?_⟩
  rw [Real.norm_eq_abs]
  exact (pairing_le_norm _ _).trans (mul_le_mul
    (le_max_of_le_left (hC a)) (le_max_of_le_left (hD a)) (norm_nonneg _) (le_max_right _ _))

end SigmaModel.HistoryInverseEnergy


