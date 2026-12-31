module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# General lemmas used for u.hist.prefixmeasure (P2:L1947)

Measurability on a product with a disjoint union, Fubini for the first factor of a finite
product of measures, a finite sum of lower integrals, and the splitting of a sum over finite
sequences at the first entry. None of them uses the hypotheses of the paper.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistorySelectedMarks

/-- A function on a product with a disjoint union is measurable if it is so on both parts. -/
theorem measurable_of_sum {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : α × (β ⊕ γ) → δ}
    (hl : Measurable fun p : α × β => f (p.1, Sum.inl p.2))
    (hr : Measurable fun p : α × γ => f (p.1, Sum.inr p.2)) : Measurable f :=
  (MeasurableEquiv.prodSumDistrib α β γ).symm.measurable_comp_iff.1
    (measurable_fun_sum hl hr)

/-- Fubini for the first coordinate of a finite product. -/
theorem lintegral_pi_cons {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : Fin (m + 1)) → Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (G : ((i : Fin (m + 1)) → α i) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ v, G v ∂Measure.pi μ =
      ∫⁻ z, ∫⁻ w, G (Fin.cons z w) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  rw [← h.lintegral_comp hG, lintegral_prod]
  swap
  · exact (hG.comp (MeasurableEquiv.measurable _)).aemeasurable
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
  rfl

/-- A finite sum of lower integrals is at most the integral of the sum. -/
theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- Split the sum over sequences of length `m + 1` at the first entry. -/
theorem sum_ofFn_succ {α M : Type*} [Fintype α] [AddCommMonoid M] (m : ℕ) (f : List α → M) :
    ∑ s : Fin (m + 1) → α, f (List.ofFn s) =
      ∑ a : α, ∑ s : Fin m → α, f (a :: List.ofFn s) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.consEquiv]

end SigmaModel.HistorySelectedMarks
