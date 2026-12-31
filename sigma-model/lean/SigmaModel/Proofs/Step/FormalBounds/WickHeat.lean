module

public import SigmaModel.Defs.Step.Formal
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-!
# Linear finite heat expansion for the Wick estimates (L1930–L1932, L1960, L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open MvPolynomial

variable {X X' : Type}

abbrev WickPolynomial (X X' : Type) := MvPolynomial (Sym2 (Leg X X')) ℝ

private theorem derivative_vars_subset {α : Type} (s : α) (p : MvPolynomial α ℝ) :
    (pderiv s p).vars ⊆ p.vars := by
  classical
  intro t ht
  obtain ⟨m, hm, htm⟩ := (mem_vars_iff_mem_support t).mp ht
  apply (mem_vars_iff_mem_support t).mpr
  refine ⟨m + Finsupp.single s 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (mul_ne_zero_iff.mp hm).1
  · rw [Finsupp.mem_support_iff] at htm ⊢
    simp only [Finsupp.add_apply]
    omega

/-- The finite sum defining the heat operator can be extended to a larger variable set. -/
theorem heat_eq_superset (n : ℕ) (C : X → X → ℝ) (p : WickPolynomial X X')
    (S : Finset (Sym2 (Leg X X'))) (h : p.vars ⊆ S) :
    gramHeat n C p =
      (∑ s ∈ S, letterTrace n C s • pderiv s p) +
        (1 / 2 : ℝ) • ∑ s ∈ S, ∑ t ∈ S, letterJoin C s t * pderiv s (pderiv t p) := by
  classical
  unfold gramHeat
  congr 1
  · exact Finset.sum_subset h (fun s _ hs => by rw [pderiv_eq_zero_of_notMem_vars hs, smul_zero])
  · congr 1
    calc
      _ = ∑ s ∈ S, ∑ t ∈ p.vars, letterJoin C s t * pderiv s (pderiv t p) := by
        apply Finset.sum_subset h
        intro s _ hs
        apply Finset.sum_eq_zero
        intro t _
        rw [pderiv_eq_zero_of_notMem_vars (fun hs' => hs (derivative_vars_subset t p hs')),
          mul_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_subset h
        intro t _ ht
        rw [pderiv_eq_zero_of_notMem_vars ht, map_zero, mul_zero]

theorem heat_add (n : ℕ) (C : X → X → ℝ) (p q : WickPolynomial X X') :
    gramHeat n C (p + q) = gramHeat n C p + gramHeat n C q := by
  classical
  let S := p.vars ∪ q.vars
  rw [heat_eq_superset n C (p + q) S (vars_add_subset p q),
    heat_eq_superset n C p S Finset.subset_union_left,
    heat_eq_superset n C q S Finset.subset_union_right]
  simp only [map_add, smul_add, mul_add, Finset.sum_add_distrib]
  abel

theorem heat_zero (n : ℕ) (C : X → X → ℝ) :
    gramHeat n C (0 : WickPolynomial X X') = 0 := by
  simp [gramHeat]

theorem heat_smul (n : ℕ) (C : X → X → ℝ) (a : ℝ) (p : WickPolynomial X X') :
    gramHeat n C (a • p) = a • gramHeat n C p := by
  classical
  by_cases ha : a = 0
  · simp [ha, heat_zero]
  have hv : (a • p).vars = p.vars := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, vars_C_mul a ha]
  unfold gramHeat
  rw [hv]
  simp only [Derivation.map_smul, smul_add, Finset.smul_sum, mul_smul_comm]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _
  · apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_comm (1 / 2 : ℝ) a]

private theorem derivative_degree_succ {α : Type} (s : α) (p : MvPolynomial α ℝ)
    (m : α →₀ ℕ) (hm : (pderiv s p).coeff m ≠ 0) :
    (m.sum fun _ k => k) + 1 ≤ p.totalDegree := by
  rw [coeff_pderiv] at hm
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index] at h
  · exact h
  · rfl

private theorem derivative_degree {α : Type} (s : α) (p : MvPolynomial α ℝ) :
    (pderiv s p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  have h := derivative_degree_succ s p m (mem_support_iff.mp hm)
  change (m.sum fun _ k => k) ≤ p.totalDegree - 1
  omega

private theorem derivative_zero {α : Type} (s : α) (p : MvPolynomial α ℝ)
    (hp : p.totalDegree = 0) : pderiv s p = 0 := by
  ext m
  by_contra hn
  have h := derivative_degree_succ s p m (by simpa using hn)
  omega

private theorem join_degree (C : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    (letterJoin C s t).totalDegree ≤ 1 := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      have h (u v : Leg X X') : (letterPoly u v).totalDegree ≤ 1 := by
        cases u <;> cases v <;> simp [letterPoly]
      simp only [letterJoin, Sym2.lift₂_mk]
      apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_add _ _).trans
        apply max_le
        · exact (totalDegree_add _ _).trans (max_le
            ((totalDegree_smul_le _ _).trans (h b d)) ((totalDegree_smul_le _ _).trans (h b c)))
        · exact (totalDegree_smul_le _ _).trans (h a d)
      · exact (totalDegree_smul_le _ _).trans (h a c)

private theorem degree_sum {ι : Type*} (S : Finset ι) (f : ι → WickPolynomial X X')
    (D : ℕ) (h : ∀ i ∈ S, (f i).totalDegree ≤ D) :
    (∑ i ∈ S, f i).totalDegree ≤ D :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem heat_degree (n : ℕ) (C : X → X → ℝ) (p : WickPolynomial X X') :
    (gramHeat n C p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  unfold gramHeat
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact degree_sum _ _ _ fun s _ => (totalDegree_smul_le _ _).trans (derivative_degree s p)
  · apply (totalDegree_smul_le _ _).trans
    apply degree_sum
    intro s _
    apply degree_sum
    intro t _
    by_cases hp : p.totalDegree ≤ 1
    · have h : (pderiv t p).totalDegree = 0 := by
        have hh := derivative_degree t p
        omega
      rw [derivative_zero s _ h, mul_zero, totalDegree_zero]
      exact Nat.zero_le _
    · apply (totalDegree_mul _ _).trans
      have h1 := derivative_degree s (pderiv t p)
      have h2 := derivative_degree t p
      have h3 := join_degree C s t
      omega

theorem heat_of_degree_zero (n : ℕ) (C : X → X → ℝ) (p : WickPolynomial X X')
    (hp : p.totalDegree = 0) : gramHeat n C p = 0 := by
  classical
  unfold gramHeat
  simp only [derivative_zero _ p hp, smul_zero, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]

theorem heat_iterate_zero (n : ℕ) (C : X → X → ℝ) (k : ℕ) (p : WickPolynomial X X')
    (hp : p.totalDegree < k) : (gramHeat n C)^[k] p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hz : p.totalDegree = 0
    · rw [heat_of_degree_zero n C p hz]
      exact Function.IsFixedPt.iterate (heat_zero n C) k
    · apply ih
      have h := heat_degree n C p
      omega

open Classical in
/-- The heat exponential can be summed at any common degree cutoff. -/
theorem polyMean_fixed (n : ℕ) (C : X → X → ℝ) (p : WickPolynomial X X')
    (D : ℕ) (hD : p.totalDegree ≤ D) :
    polyMean n C p =
      aeval (fun s => if IsOuter s then MvPolynomial.X s else 0)
        (∑ k ∈ Finset.range (D + 1), ((k.factorial : ℝ)⁻¹) • (gramHeat n C)^[k] p) := by
  classical
  unfold polyMean
  congr 1
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD))
  intro k _ hk
  have hk' : p.totalDegree < k := by
    simp only [Finset.mem_range] at hk
    omega
  rw [heat_iterate_zero n C k p hk', smul_zero]

theorem heat_iterate_add (n : ℕ) (C : X → X → ℝ) (k : ℕ) (p q : WickPolynomial X X') :
    (gramHeat n C)^[k] (p + q) = (gramHeat n C)^[k] p + (gramHeat n C)^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, heat_add]

theorem heat_iterate_smul (n : ℕ) (C : X → X → ℝ) (k : ℕ) (a : ℝ) (p : WickPolynomial X X') :
    (gramHeat n C)^[k] (a • p) = a • (gramHeat n C)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, heat_smul]

theorem heat_iterate_degree (n : ℕ) (C : X → X → ℝ) (k : ℕ) (p : WickPolynomial X X') :
    ((gramHeat n C)^[k] p).totalDegree ≤ p.totalDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((heat_degree n C _).trans (Nat.sub_le _ _)).trans ih

theorem polyMean_add (n : ℕ) (C : X → X → ℝ) (p q : WickPolynomial X X') :
    polyMean n C (p + q) = polyMean n C p + polyMean n C q := by
  classical
  let D := max p.totalDegree q.totalDegree
  rw [polyMean_fixed n C (p + q) D (totalDegree_add p q),
    polyMean_fixed n C p D (le_max_left _ _), polyMean_fixed n C q D (le_max_right _ _)]
  simp only [heat_iterate_add, smul_add, Finset.sum_add_distrib, map_add]

theorem polyMean_smul (n : ℕ) (C : X → X → ℝ) (a : ℝ) (p : WickPolynomial X X') :
    polyMean n C (a • p) = a • polyMean n C p := by
  classical
  rw [polyMean_fixed n C (a • p) p.totalDegree (totalDegree_smul_le a p),
    polyMean_fixed n C p p.totalDegree le_rfl]
  let A : WickPolynomial X X' →ₗ[ℝ] WickPolynomial X X' :=
    (aeval fun s => if IsOuter s then MvPolynomial.X s else 0).toLinearMap
  change A _ = a • A _
  rw [← A.map_smul, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [heat_iterate_smul, smul_comm ((k.factorial : ℝ)⁻¹) a]

end SigmaModel.FormalBoundsEstimates
