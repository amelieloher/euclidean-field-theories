module

public import SigmaModel.Statements.Bg.Gauss2.Basic
public import SigmaModel.Proofs.Euclid.Cumulants.ProductBounds
import Mathlib.Tactic.Ring

/-! Finite-moment cumulant bounds and one-slot linearity, P2:L2670–2677. -/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

namespace EuclidCumulants

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0}

omit [DecidableEq J] in
private theorem moment_bound (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (f : J → Ω → ℝ) (hf : ∀ j, MemLp (f j) (p : ℝ≥0∞) μ) (s : Finset J) :
    Integrable (fun x => ∏ j ∈ s, f j x) μ ∧
    |∫ x, ∏ j ∈ s, f j x ∂μ| ≤ ∏ j ∈ s, euclidLp μ p (f j) :=
  integral_product_bound s f p ((by exact_mod_cast card_le_univ s : (s.card : ℝ≥0) ≤
    Fintype.card J).trans hp) (fun j _ => hf j)

/-- Cumulants obey a product bound at any common exponent at least the number of slots. -/
theorem cumulant_bound (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (f : J → Ω → ℝ) (hf : ∀ j, MemLp (f j) (p : ℝ≥0∞) μ) :
    |Bg.jointCumulant μ f| ≤
      (∑ P : Finpartition (univ : Finset J), ((P.parts.card - 1).factorial : ℝ)) *
      ∏ j, euclidLp μ p (f j) := by
  classical
  unfold Bg.jointCumulant
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro P _
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((P.parts.card - 1).factorial : ℝ)), abs_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ B ∈ P.parts, ∏ j ∈ B, euclidLp μ p (f j) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun B _ => (moment_bound hp f hf B).2)
    _ = _ := by
      change (∏ B ∈ P.parts, ∏ j ∈ id B, euclidLp μ p (f j)) = _
      rw [← prod_biUnion P.disjoint, P.biUnion_parts]

private theorem moment_update (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (f : J → Ω → ℝ) (hf : ∀ j, MemLp (f j) (p : ℝ≥0∞) μ) (i : J)
    (g h : Ω → ℝ) (hg : MemLp g (p : ℝ≥0∞) μ) (hh : MemLp h (p : ℝ≥0∞) μ)
    (B : Finset J) (hi : i ∈ B) :
    (∫ x, ∏ j ∈ B, Function.update f i g j x ∂μ) -
      (∫ x, ∏ j ∈ B, Function.update f i h j x ∂μ) =
      ∫ x, ∏ j ∈ B, Function.update f i (fun x => g x - h x) j x ∂μ := by
  have hu (v : Ω → ℝ) (hv : MemLp v (p : ℝ≥0∞) μ) (j : J) :
      MemLp (Function.update f i v j) (p : ℝ≥0∞) μ := by
    by_cases hj : j = i
    · subst j
      simpa using hv
    · simpa [Function.update_of_ne hj] using hf j
  rw [← integral_sub (moment_bound hp _ (hu g hg) B).1
    (moment_bound hp _ (hu h hh) B).1]
  apply integral_congr_ae
  filter_upwards [] with x
  have he (v : Ω → ℝ) : (∏ j ∈ B, Function.update f i v j x) =
      v x * ∏ j ∈ B.erase i, f j x := by
    rw [← mul_prod_erase B (fun j => Function.update f i v j x) hi,
      Function.update_self]
    congr 1
    exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)])
  rw [he, he, he]
  ring

omit [Fintype J] [IsProbabilityMeasure μ] in
private theorem moment_update_other (f : J → Ω → ℝ) (i : J) (g : Ω → ℝ)
    (B : Finset J) (hi : i ∉ B) :
    (∫ x, ∏ j ∈ B, Function.update f i g j x ∂μ) = ∫ x, ∏ j ∈ B, f j x ∂μ := by
  apply integral_congr_ae
  filter_upwards [] with x
  exact prod_congr rfl (fun j hj => by
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji])

/-- A finite-moment version of one-slot linearity, requiring only p ≥ number of slots. -/
theorem cumulant_update_sub (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (f : J → Ω → ℝ) (hf : ∀ j, MemLp (f j) (p : ℝ≥0∞) μ) (i : J)
    (g h : Ω → ℝ) (hg : MemLp g (p : ℝ≥0∞) μ) (hh : MemLp h (p : ℝ≥0∞) μ) :
    Bg.jointCumulant μ (Function.update f i g) -
      Bg.jointCumulant μ (Function.update f i h) =
      Bg.jointCumulant μ (Function.update f i (fun x => g x - h x)) := by
  classical
  unfold Bg.jointCumulant
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro P _
  let B := P.part i
  have hB : B ∈ P.parts := P.part_mem.mpr (mem_univ _)
  have hi : i ∈ B := P.mem_part (mem_univ _)
  have he (v : Ω → ℝ) :
      (∏ C ∈ P.parts, ∫ x, ∏ j ∈ C, Function.update f i v j x ∂μ) =
        (∫ x, ∏ j ∈ B, Function.update f i v j x ∂μ) *
          ∏ C ∈ P.parts.erase B, ∫ x, ∏ j ∈ C, f j x ∂μ := by
    rw [← mul_prod_erase P.parts _ hB]
    congr 1
    apply prod_congr rfl
    intro C hC
    apply moment_update_other
    intro hic
    exact ne_of_mem_erase hC (P.part_eq_of_mem (mem_of_mem_erase hC) hic).symm
  rw [he, he, he, ← mul_sub, ← sub_mul, moment_update hp f hf i g h hg hh B hi]

/-- Transport a finite-moment cumulant along a measurable map. -/
theorem cumulant_map {Y : Type*} [MeasurableSpace Y]
    (T : Ω → Y) (hT : Measurable T) (f : J → Y → ℝ)
    (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (hf : ∀ j, MemLp (f j) (p : ℝ≥0∞) (μ.map T)) :
    Bg.jointCumulant (μ.map T) f = Bg.jointCumulant μ (fun j x => f j (T x)) := by
  classical
  let _ : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  unfold Bg.jointCumulant
  apply sum_congr rfl
  intro P _
  congr 1
  apply prod_congr rfl
  intro B _
  exact integral_map hT.aemeasurable (moment_bound hp f hf B).1.aestronglyMeasurable


end EuclidCumulants

end SigmaModel
