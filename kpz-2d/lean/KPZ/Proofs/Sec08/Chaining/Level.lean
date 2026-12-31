module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# One level of the chaining lemma

For a finite family `X k` of `ℝ≥0∞`-valued functions with `‖X k‖_q ≤ b`, the pointwise maximum
satisfies `‖max_k X k‖_q ≤ |s|^{1/q} b`, since `max_k X_k^q ≤ ∑_k X_k^q`
(first step of the proof of Lemma 8.8).
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Chaining

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A finite pointwise supremum of a.e.-measurable `ℝ≥0∞`-valued functions is a.e.-measurable. -/
public theorem aemeasurable_finset_sup (s : Finset ι) (X : ι → Ω → ℝ≥0∞)
    (hX : ∀ k ∈ s, AEMeasurable (X k) P) :
    AEMeasurable (fun ω => s.sup fun k => X k ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sup_insert]
    exact (hX a (Finset.mem_insert_self a s)).sup
      (ih fun k hk => hX k (Finset.mem_insert_of_mem hk))

private theorem sup_rpow_le_sum (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (s.sup f) ^ q ≤ ∑ k ∈ s, f k ^ q := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hq]
  · obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_eq_sup s hs f
    rw [hk']
    exact Finset.single_le_sum (f := fun k => f k ^ q) (fun _ _ => zero_le) hk

/-- One level: the `L^q` norm of the maximum of finitely many variables. -/
public theorem eLpNorm_sup_le (s : Finset ι) (X : ι → Ω → ℝ≥0∞)
    (hX : ∀ k ∈ s, AEMeasurable (X k) P) {q : ℝ} (hq : 0 < q) {b : ℝ≥0∞}
    (hb : ∀ k ∈ s, eLpNorm (X k) (ENNReal.ofReal q) P ≤ b) :
    eLpNorm (fun ω => s.sup fun k => X k ω) (ENNReal.ofReal q) P ≤ (s.card : ℝ≥0∞) ^ (1 / q) * b := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hqt : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have htr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hAE := aemeasurable_finset_sup s X hX
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hAE.aestronglyMeasurable, htr]
  simp only [enorm_eq_self]
  have h1 : ∫⁻ ω, (s.sup fun k => X k ω) ^ q ∂P ≤ (s.card : ℝ≥0∞) * b ^ q := by
    calc ∫⁻ ω, (s.sup fun k => X k ω) ^ q ∂P ≤ ∫⁻ ω, ∑ k ∈ s, X k ω ^ q ∂P :=
          lintegral_mono fun ω => sup_rpow_le_sum s (fun k => X k ω) hq
      _ = ∑ k ∈ s, ∫⁻ ω, X k ω ^ q ∂P :=
          lintegral_finsetSum' s fun k hk => (hX k hk).pow_const q
      _ ≤ ∑ k ∈ s, b ^ q := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := hb k hk
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt (hX k hk).aestronglyMeasurable,
            htr] at this
          simp only [enorm_eq_self] at this
          have h2 := ENNReal.rpow_le_rpow this hq.le
          rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h2
      _ = (s.card : ℝ≥0∞) * b ^ q := by simp
  calc (∫⁻ ω, (s.sup fun k => X k ω) ^ q ∂P) ^ (1 / q)
      ≤ ((s.card : ℝ≥0∞) * b ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow h1 (by positivity)
    _ = (s.card : ℝ≥0∞) ^ (1 / q) * b := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
          ENNReal.rpow_one]

end KPZ.Chaining
