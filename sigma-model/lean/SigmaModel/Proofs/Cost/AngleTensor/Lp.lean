module

public import SigmaModel.Defs.Spin.Prediction
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Finite moment calculus for prediction tests
The sums and pointwise bounds in L5020–L5032.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.SpinLpLe

variable {Ω E F ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedAddCommGroup F] {μ : Measure Ω} {p : ℝ≥0} {f g : Ω → E} {A B : ℝ}

/-- Enlarging a moment budget preserves the bound. -/
theorem mono (hf : SpinLpLe μ p f A) (h : A ≤ B) : SpinLpLe μ p f B :=
  ⟨hf.1, hf.2.trans (ENNReal.ofReal_le_ofReal h)⟩

/-- The triangle inequality for measurable functions with a finite moment budget. -/
theorem add (hp : 1 ≤ p) (hf : SpinLpLe μ p f A) (hg : SpinLpLe μ p g B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : SpinLpLe μ p (f + g) (A + B) := by
  refine ⟨hf.1.add hg.1, (eLpNorm_add_le (by exact_mod_cast hp)).trans ?_⟩
  rw [ENNReal.ofReal_add hA hB]
  exact add_le_add hf.2 hg.2

theorem neg (hf : SpinLpLe μ p f A) : SpinLpLe μ p (-f) A := by
  exact ⟨hf.1.neg, by simpa using hf.2⟩

theorem sub (hp : 1 ≤ p) (hf : SpinLpLe μ p f A) (hg : SpinLpLe μ p g B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : SpinLpLe μ p (f - g) (A + B) := by
  simpa [sub_eq_add_neg] using hf.add hp hg.neg hA hB

theorem zero (μ : Measure Ω) (p : ℝ≥0) : SpinLpLe μ p (0 : Ω → E) 0 := by
  exact ⟨stronglyMeasurable_const, by simp⟩

theorem smul [NormedSpace ℝ E] (hf : SpinLpLe μ p f A) (a : ℝ) :
    SpinLpLe μ p (a • f) (|a| * A) := by
  refine ⟨hf.1.const_smul a, ?_⟩
  rw [eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg _)]
  have he : ‖a‖ₑ = ENNReal.ofReal |a| := by simp [← ofReal_norm, Real.norm_eq_abs]
  rw [he]
  gcongr
  exact hf.2

/-- Finite summation at a moment of order at least one. -/
theorem sum (hp : 1 ≤ p) (S : Finset ι) (f : ι → Ω → E) (A : ι → ℝ)
    (hf : ∀ i ∈ S, SpinLpLe μ p (f i) (A i)) (hA : ∀ i ∈ S, 0 ≤ A i) :
    SpinLpLe μ p (∑ i ∈ S, f i) (∑ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (E := E) μ p)
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact add hp (hf x (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hA i (Finset.mem_insert_of_mem hi)))
      (hA x (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun i hi => hA i (Finset.mem_insert_of_mem hi))

theorem norm (hf : SpinLpLe μ p f A) : SpinLpLe μ p (fun x => ‖f x‖) A :=
  ⟨hf.1.norm, by rw [eLpNorm_norm _ hf.1.aestronglyMeasurable]; exact hf.2⟩

theorem norm_sq (hf : SpinLpLe μ (2 * p) f A) (hA : 0 ≤ A) :
    SpinLpLe μ p (fun x => ‖f x‖ ^ 2) (A ^ 2) := by
  refine ⟨by simpa only [pow_two, Pi.mul_def] using hf.1.norm.mul hf.1.norm, ?_⟩
  have hpow : eLpNorm (fun x => ‖f x‖ ^ (2 : ℕ)) (p : ℝ≥0∞) μ =
      eLpNorm f ((2 * p : ℝ≥0) : ℝ≥0∞) μ ^ 2 := by
    simpa only [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat,
      ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm] using
      (eLpNorm_norm_rpow f hf.1.aestronglyMeasurable (show (0 : ℝ) < 2 by norm_num) :
        eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) (p : ℝ≥0∞) μ = _)
  rw [hpow, ENNReal.ofReal_pow hA]
  gcongr
  exact hf.2

theorem of_pointwise {g : Ω → F} (hf : SpinLpLe μ p f A)
    (hg : StronglyMeasurable g) (hle : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    SpinLpLe μ p g A :=
  ⟨hg, (eLpNorm_mono_ae hg.aestronglyMeasurable (ae_of_all _ hle)).trans hf.2⟩

theorem uniform [IsProbabilityMeasure μ] (hf : StronglyMeasurable f)
    (h : ∀ x, ‖f x‖ ≤ A) : SpinLpLe μ p f A := by
  refine ⟨hf, ?_⟩
  simpa using eLpNorm_le_of_ae_bound (p := (p : ℝ≥0∞)) (μ := μ)
    hf.aestronglyMeasurable (ae_of_all _ h)

/-- Pullback under a measure-preserving map. -/
theorem pullback {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    (hf : SpinLpLe μ p f A) {r : Ω' → Ω} (hr : MeasurePreserving r μ' μ) :
    SpinLpLe μ' p (f ∘ r) A := by
  refine ⟨hf.1.comp_measurable hr.measurable, ?_⟩
  have hmeas : AEStronglyMeasurable f (μ'.map r) := hf.1.aestronglyMeasurable
  calc
    _ = eLpNorm f (p : ℝ≥0∞) (μ'.map r) :=
      (eLpNorm_map_measure hmeas hr.measurable.aemeasurable).symm
    _ ≤ _ := by rw [hr.map_eq]; exact hf.2

end SigmaModel.SpinLpLe
