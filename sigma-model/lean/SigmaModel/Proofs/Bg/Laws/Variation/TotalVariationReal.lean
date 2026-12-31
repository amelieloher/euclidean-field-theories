module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Real-valued total variation estimates

`TotalVariationReal` relates the convention at L303 to event bounds at L7295–L7308
and bounded tests at L7656–L7661.


-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg
namespace TotalVariationReal

private theorem abs_real_eq {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set X) : (μ A - ν A) + (ν A - μ A) = ENNReal.ofReal |μ.real A - ν.real A| := by
  have h1 : μ A = ENNReal.ofReal (μ.real A) := (ofReal_measureReal).symm
  have h2 : ν A = ENNReal.ofReal (ν.real A) := (ofReal_measureReal).symm
  have p1 : 0 ≤ μ.real A := measureReal_nonneg
  have p2 : 0 ≤ ν.real A := measureReal_nonneg
  rw [h1, h2, ← ENNReal.ofReal_sub _ p2, ← ENNReal.ofReal_sub _ p1]
  rcases le_total (μ.real A) (ν.real A) with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_add,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]

end TotalVariationReal

open TotalVariationReal in
theorem TotalVariationReal.proof : TotalVariationReal.Stmt := by
  intro X _ μ ν δ hδ
  have iff1 : tv (X := X) μ ν ≤ ENNReal.ofReal δ ↔
      ∀ A : Set X, MeasurableSet A → |(μ : Measure X).real A - (ν : Measure X).real A| ≤ δ := by
    unfold tv
    simp only [iSup_le_iff, abs_real_eq]
    refine forall₂_congr fun A _ => ENNReal.ofReal_le_ofReal_iff hδ
  refine ⟨iff1, fun h E _ _ f M hf hM => ?_⟩
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral, hE, dite_false, sub_self, norm_zero]
    have : 0 ≤ M := by
      obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (μ : Measure X)
      exact (norm_nonneg _).trans (hM x)
    positivity
  have h' := iff1.mp h
  set m : Measure X := μ.toMeasure
  set k : Measure X := ν.toMeasure
  obtain ⟨s, hs, h1, h2⟩ := hahn_decomposition m k
  have fi (r : Measure X) [IsFiniteMeasure r] : Integrable f r :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
  -- on a set where `b ≤ a`, the difference of the integrals is an integral over `a - b`
  have piece (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
      (t : Set X) (ht : MeasurableSet t)
      (hle : ∀ u, MeasurableSet u → u ⊆ t → b u ≤ a u) :
      ‖(∫ x in t, f x ∂a) - ∫ x in t, f x ∂b‖ ≤ M * (a.real t - b.real t) := by
    have le : b.restrict t ≤ a.restrict t := by
      refine Measure.le_iff.mpr fun u hu => ?_
      rw [Measure.restrict_apply hu, Measure.restrict_apply hu]
      exact hle _ (hu.inter ht) Set.inter_subset_right
    have dec : a.restrict t = (a.restrict t - b.restrict t) + b.restrict t :=
      (Measure.sub_add_cancel_of_le le).symm
    have e1 : ∫ x in t, f x ∂a =
        (∫ x, f x ∂(a.restrict t - b.restrict t)) + ∫ x in t, f x ∂b := by
      conv_lhs => rw [dec]
      exact integral_add_measure (fi _) (fi _)
    have e2 : a.real t = (a.restrict t - b.restrict t).real Set.univ + b.real t := by
      have := congrArg (fun q : Measure X => q.real Set.univ) dec
      simpa [measureReal_add_apply] using this
    rw [e1, add_sub_cancel_right, e2, add_sub_cancel_right]
    calc _ ≤ M * (a.restrict t - b.restrict t).real Set.univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ hM)
      _ = _ := rfl
  have p1 := piece m k s hs h1
  have p2 := piece k m sᶜ hs.compl h2
  have q1 := h' s hs
  have q2 := h' sᶜ hs.compl
  have M0 : 0 ≤ M := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (μ : Measure X)
    exact (norm_nonneg _).trans (hM x)
  have split : (∫ x, f x ∂m) - ∫ x, f x ∂k =
      ((∫ x in s, f x ∂m) - ∫ x in s, f x ∂k) -
        ((∫ x in sᶜ, f x ∂k) - ∫ x in sᶜ, f x ∂m) := by
    rw [← integral_add_compl hs (fi m), ← integral_add_compl hs (fi k)]; abel
  rw [split]
  refine (norm_sub_le _ _).trans ?_
  have r1 : m.real s - k.real s ≤ δ := (le_abs_self _).trans q1
  have r2 : k.real sᶜ - m.real sᶜ ≤ δ := by
    have := (neg_abs_le _).trans' (neg_le_neg q2); linarith
  nlinarith [mul_le_mul_of_nonneg_left r1 M0, mul_le_mul_of_nonneg_left r2 M0]

end SigmaModel.Bg
