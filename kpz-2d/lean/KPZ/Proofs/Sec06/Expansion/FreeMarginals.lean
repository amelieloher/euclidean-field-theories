module

public import KPZ.Proofs.Sec06.Expansion.FreeLaw
import Mathlib.MeasureTheory.Constructions.Pi

/-! Marginals of product heat laws for the finite-insertion comparison. -/

open MeasureTheory Set

namespace KPZ.Expansion

public theorem product_sample_marginal {E : Type} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {m n : ℕ} (e : Fin m ↪ Fin n) :
    (Measure.pi (fun _ : Fin n => P)).map (fun X => X ∘ e) = Measure.pi (fun _ : Fin m => P) := by
  classical
  have he : Measurable (fun X : Fin n → E => X ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  refine (Measure.pi_eq (fun S hS => ?_)).symm
  let R (j : Fin n) : Set E := if hj : ∃ i, e i = j then S (Classical.choose hj) else univ
  have hR (i : Fin m) : R (e i) = S i := by
    let hi : ∃ k, e k = e i := ⟨i, rfl⟩
    change (if hj : ∃ k, e k = e i then S (Classical.choose hj) else univ) = _
    rw [dite_eq_left hi, e.injective (Classical.choose_spec hi)]
  have he' : (fun X : Fin n → E => X ∘ e) ⁻¹' univ.pi S = univ.pi R := by
    ext X
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j
      by_cases hj : ∃ i, e i = j
      · rw [← Classical.choose_spec hj, hR]
        exact h _
      · simp only [R, dite_eq_right hj, mem_univ]
    · intro h i
      exact hR i ▸ h (e i)
  rw [Measure.map_apply he (MeasurableSet.univ_pi hS), he', Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))
    (f := fun j => P (R j))]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => congrArg P (hR i)
  · intro j _ hj
    have hj' : ¬∃ i, e i = j := by
      simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hj
    simp only [R, dite_eq_right hj', measure_univ]

end KPZ.Expansion
