module

public import Mathlib.Probability.ProductMeasure

/-!
# Fresh coordinates after a finite restriction
P2:L5670–5677. Finite rectangles and their restricted fresh marginal.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ProbRejectionTools

variable {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]

/-- A constant finite prefix restriction has the product mass. -/
theorem prefix_mass (R : Set Y) (hR : MeasurableSet R) (k : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ρ) {z | ∀ j < k, z j ∈ R} = ρ R ^ k := by
  classical
  have he : {z : ℕ → Y | ∀ j < k, z j ∈ R} =
      Set.pi (↑(Finset.range k) : Set ℕ) (fun _ => R) := by
    ext z
    simp [Set.mem_pi]
  rw [he, Measure.infinitePi_pi _ (fun _ _ => hR)]
  simp

/-- The fresh coordinate has its original law scaled by the prefix mass. -/
theorem prefix_map_eval (R : Set Y) (hR : MeasurableSet R) (k : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ => ρ)).restrict {z | ∀ j < k, z j ∈ R}).map
        (fun z => z k) = (ρ R ^ k) • ρ := by
  classical
  ext B hB
  rw [Measure.map_apply (measurable_pi_apply k) hB,
    Measure.restrict_apply ((measurable_pi_apply k) hB), Measure.smul_apply]
  let T : ℕ → Set Y := fun j => if j = k then B else R
  have he : (fun z : ℕ → Y => z k) ⁻¹' B ∩ {z | ∀ j < k, z j ∈ R} =
      Set.pi (↑(insert k (Finset.range k)) : Set ℕ) T := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi,
      Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨h, hr⟩ j (rfl | hj)
      · simpa [T] using h
      · simpa [T, ne_of_lt hj] using hr j hj
    · intro h
      exact ⟨by simpa [T] using h k (Or.inl rfl), fun j hj => by
        simpa [T, ne_of_lt hj] using h j (Or.inr hj)⟩
  rw [he, Measure.infinitePi_pi _ (fun j _ => by
    by_cases hj : j = k <;> simp [T, hj, hB, hR]), Finset.prod_insert (by simp)]
  simp only [T, ite_eq_left rfl, smul_eq_mul]
  rw [mul_comm]
  congr 1
  calc
    ∏ j ∈ Finset.range k, ρ (T j) = ∏ _j ∈ Finset.range k, ρ R := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [T, ne_of_lt (Finset.mem_range.mp hj)]
    _ = ρ R ^ k := by simp

end SigmaModel.ProbRejectionTools
