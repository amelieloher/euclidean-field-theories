module

public import YMFlow.M456.Statements.Common
public import YMFlow.M456.Proofs.RootComparisons.Lp

/-!
# x.rootcomparisons: the calculus of `LpLe`

Sums, nonnegative multiples, pointwise domination, larger bounds and smaller exponents (probability
measures), bounded functions.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456 MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

theorem LpLe.mono_bound {f : Ω → ℝ} {a b : ℝ} (h : LpLe μ p f a) (hab : a ≤ b) : LpLe μ p f b :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem LpLe.add (hp : 1 ≤ p) {f g : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : LpLe μ p f a)
    (hg : LpLe μ p g b) : LpLe μ p (fun x => f x + g x) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  refine (eLpNorm_add_le hf.1 hg.1 hp).trans ?_
  rw [ENNReal.ofReal_add ha hb]
  exact add_le_add hf.2 hg.2

theorem LpLe.const_mul {f : Ω → ℝ} {a : ℝ} (c : ℝ) (hc : 0 ≤ c) (hf : LpLe μ p f a) :
    LpLe μ p (fun x => c * f x) (c * a) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  refine (eLpNorm_const_mul_le c f).trans ?_
  rw [abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hf.2 _

theorem LpLe.of_le {f g : Ω → ℝ} {a : ℝ} (hf : AEStronglyMeasurable f μ) (hfg : ∀ x, |f x| ≤ g x)
    (hg : LpLe μ p g a) : LpLe μ p f a :=
  ⟨hf, (eLpNorm_le_of_le hfg).trans hg.2⟩

theorem LpLe.exp_le [IsProbabilityMeasure μ] {q : ℝ≥0∞} (hpq : p ≤ q) {f : Ω → ℝ} {a : ℝ}
    (hf : LpLe μ q f a) : LpLe μ p f a :=
  ⟨hf.1, (eLpNorm_le_of_exp_le hpq hf.1).trans hf.2⟩

theorem LpLe.of_bound [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, |f x| ≤ C) : LpLe μ p f C := by
  refine ⟨hf, ?_⟩
  refine (eLpNorm_le_of_ae_bound (C := C) (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact h x)).trans ?_
  simp

theorem LpLe.fsum (hp : 1 ≤ p) {ι : Type} (s : Finset ι) {f : ι → Ω → ℝ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i ∈ s, LpLe μ p (f i) (a i)) :
    LpLe μ p (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨aestronglyMeasurable_const, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact LpLe.add hp (ha i) (Finset.sum_nonneg fun j _ => ha j) (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end YMFlow.M456.Proofs.RootComparisons
