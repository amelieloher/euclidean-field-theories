module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import YMFlow.Lib.Misc.XR1

/-!
# x.rootcomparisons: `L^p` bounds

Hölder `L³ ≤ L⁶ · L⁶` (the instance `YMFlow.Lib.Misc.holder663`, `YMFlow.Lib.Misc.XR1`), Minkowski along a list,
comparison of exponents for a probability measure, constants.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder: `‖fg‖₃ ≤ ‖f‖₆ ‖g‖₆`. -/
theorem eLpNorm_mul_le_66 {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 3 μ ≤ eLpNorm f 6 μ * eLpNorm g 6 μ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 6) (q := 6) (r := 3) hf hg (fun a b => a * b) 1
    (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  simpa using h

/-- Minkowski along a list, with a common bound. -/
theorem eLpNorm_list_sum_le {ι : Type} {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ι → Ω → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {B : ℝ≥0∞} (hB : ∀ i, eLpNorm (f i) p μ ≤ B) :
    ∀ l : List ι, AEStronglyMeasurable (fun x => (l.map fun i => f i x).sum) μ ∧
      eLpNorm (fun x => (l.map fun i => f i x).sum) p μ ≤ l.length * B
  | [] => by simp [aestronglyMeasurable_const]
  | i :: l => by
    obtain ⟨h1, h2⟩ := eLpNorm_list_sum_le hp f hf hB l
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨(hf i).add h1, ?_⟩
    have h3 := eLpNorm_add_le (hf i) h1 hp
    refine h3.trans ?_
    push_cast
    calc eLpNorm (f i) p μ + eLpNorm (fun x => (l.map fun i => f i x).sum) p μ ≤ B + l.length * B :=
          add_le_add (hB i) h2
      _ = (l.length + 1) * B := by ring

/-- An `L^p` bound by a pointwise bound. -/
theorem eLpNorm_le_of_le {p : ℝ≥0∞} {f g : Ω → ℝ} (h : ∀ x, |f x| ≤ g x) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_real fun x => by rw [Real.norm_eq_abs]; exact h x

/-- A constant multiple. -/
theorem eLpNorm_const_mul_le {p : ℝ≥0∞} (c : ℝ) (f : Ω → ℝ) :
    eLpNorm (fun x => c * f x) p μ ≤ ENNReal.ofReal |c| * eLpNorm f p μ := by
  have h := eLpNorm_const_smul_le (p := p) (μ := μ) (c := c) (f := f)
  rw [← Real.enorm_eq_ofReal_abs]
  exact h

/-- `L^p ≤ L^q` for `p ≤ q` and a probability measure. -/
theorem eLpNorm_le_of_exp_le [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hpq : p ≤ q) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f p μ ≤ eLpNorm f q μ :=
  eLpNorm_le_eLpNorm_of_exponent_le hpq hf

/-- Minkowski over a finite type, with a common bound. -/
theorem eLpNorm_fsum_le {ι : Type} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ι → Ω → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {B : ℝ≥0∞} (hB : ∀ i, eLpNorm (f i) p μ ≤ B) :
    AEStronglyMeasurable (fun x => ∑ i, f i x) μ ∧
      eLpNorm (fun x => ∑ i, f i x) p μ ≤ Fintype.card ι * B := by
  have h := eLpNorm_list_sum_le hp f hf hB (Finset.univ : Finset ι).toList
  simp only [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at h
  exact h

end YMFlow.M456.Proofs.RootComparisons
