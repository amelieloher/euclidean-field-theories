module

public import SigmaModel.Proofs.Tools.SphereBasics.Moments
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The moment split and summation in L4558–L4569. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.Tools

private theorem constant_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p A : ℝ} (hp0 : 0 < p) (hA : 0 ≤ A) :
    eLpNorm (fun _ : Ω => A) (ENNReal.ofReal p) μ = ENNReal.ofReal A := by
  rw [eLpNorm_const _ (by simp [hp0]) (IsProbabilityMeasure.ne_zero μ)]
  simp [Real.enorm_eq_ofReal hA]

private theorem exceptional_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p B Q : ℝ} (hp0 : 0 < p) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    {bad : Set Ω} (hbad : MeasurableSet bad) (hμ : μ bad ≤ ENNReal.ofReal Q) :
    eLpNorm (bad.indicator (fun _ => B)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (B * Q ^ (1 / p)) := by
  rw [eLpNorm_indicator_const hbad.nullMeasurableSet (by simp [hp0])
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, Real.enorm_eq_ofReal hB,
    ENNReal.ofReal_mul hB, ← ENNReal.ofReal_rpow_of_nonneg hQ (by positivity)]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hμ (by positivity)) _

/-- A measurable residual with an additive good-event majorant and a bounded
exceptional part. The additive majorant need only have a finite moment. -/
theorem residual_moment {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p A B Q R : ℝ}
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    {bad : Set Ω} (hbad : MeasurableSet bad) {f : Ω → V} {u : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hu : ∀ q, 0 ≤ u q)
    (hμ : μ bad ≤ ENNReal.ofReal Q)
    (hgood : ∀ q ∉ bad, ‖f q‖ ≤ A + u q)
    (hexception : ∀ q ∈ bad, ‖f q‖ ≤ B)
    (hU : eLpNorm u (ENNReal.ofReal p) μ ≤ ENNReal.ofReal R) :
    MemLp f (ENNReal.ofReal p) μ ∧
      eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A + R + B * Q ^ (1 / p)) := by
  have hp0 := zero_lt_one.trans_le hp
  let t : Ω → ℝ := bad.indicator (fun _ => B)
  let m : Ω → ℝ := (fun _ => A) + u + t
  have hdom (q : Ω) : ‖f q‖ ≤ ‖m q‖ := by
    by_cases hq : q ∈ bad
    · change ‖f q‖ ≤ ‖A + u q + t q‖
      rw [show t q = B from Set.indicator_of_mem hq _]
      rw [Real.norm_of_nonneg (by linarith [hu q])]
      exact (hexception q hq).trans (by linarith [hu q])
    · change ‖f q‖ ≤ ‖A + u q + t q‖
      rw [show t q = 0 from Set.indicator_of_notMem hq _,
        add_zero, Real.norm_of_nonneg (add_nonneg hA (hu q))]
      exact hgood q hq
  have hconst := constant_norm (Ω := Ω) (μ := μ) hp0 hA
  have ht := exceptional_norm hp0 hB hQ hbad hμ
  let P := ENNReal.ofReal p
  have hP : 1 ≤ P := ENNReal.one_le_ofReal.mpr hp
  have h₁ : eLpNorm f P μ ≤ eLpNorm m P μ := eLpNorm_mono hf hdom
  have h₂ : eLpNorm m P μ ≤
      eLpNorm ((fun _ : Ω => A) + u) P μ + eLpNorm t P μ :=
    eLpNorm_add_le (f := (fun _ : Ω => A) + u) (g := t) hP
  have h₃ : eLpNorm ((fun _ : Ω => A) + u) P μ ≤
      ENNReal.ofReal A + ENNReal.ofReal R := by
    refine (eLpNorm_add_le (f := fun _ : Ω => A) (g := u) (μ := μ) hP).trans ?_
    exact add_le_add hconst.le hU
  have h₄ : eLpNorm m P μ ≤ ENNReal.ofReal (A + R + B * Q ^ (1 / p)) := by
    rw [ENNReal.ofReal_add (add_nonneg hA hR) (by positivity), ENNReal.ofReal_add hA hR]
    exact h₂.trans (add_le_add h₃ ht)
  exact ⟨(h₁.trans h₄).trans_lt ENNReal.ofReal_lt_top, h₁.trans h₄⟩

/-- A finite source sum with a logarithmic support budget. -/
theorem sum_residual_moments {Ω I V : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup V] (μ : Measure Ω) (p : ℝ≥0∞) (S : Finset I)
    (r : I → Ω → V) (A N : ℝ) (hA : 0 ≤ A) (hcard : (S.card : ℝ) ≤ N)
    (hzero : ∀ i ∉ S, ∀ q, r i q = 0)
    (h : ∀ i ∈ S, eLpNorm (r i) p μ ≤ ENNReal.ofReal A) :
    (∑ i, eLpNorm (r i) p μ) ≤ ENNReal.ofReal (N * A) := by
  classical
  have he : (∑ i, eLpNorm (r i) p μ) = ∑ i ∈ S, eLpNorm (r i) p μ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have hz : r i = 0 := funext (hzero i hi)
    rw [hz, eLpNorm_zero]
  rw [he]
  calc
    _ ≤ ∑ _i ∈ S, ENNReal.ofReal A := Finset.sum_le_sum h
    _ = ENNReal.ofReal ((S.card : ℝ) * A) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hA)

end SigmaModel.Tools

