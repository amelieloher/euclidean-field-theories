module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Split
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
# The spins without bonds

Paper `paper/phi44eps.tex`, lines 1945–1954 and 1960 ("At `t = 0` the function `V_n` is `v_n` if all sites coincide, and zero otherwise"). If the matrix of a finite ferromagnet is diagonal and constant on the diagonal,
the moments are products over the sites of moments of one spin. So the cumulants of spins at different sites vanish, and those at one site are the cumulants of one spin.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

/-- The moment of order `k` of one spin with the diagonal entry `a`. -/
private noncomputable def oneMoment (g : ℝ≥0∞) (a : ℝ) (k : ℕ) : ℝ :=
  (∫ s, s ^ k * Real.exp (a * s ^ 2 / 2) ∂singleSpin g 0) / ∫ s, Real.exp (a * s ^ 2 / 2) ∂singleSpin g 0

/-- The diagonal matrix with the entries `a`. -/
@[expose] def siteMatrix (X : Type) [DecidableEq X] (a : ℝ) : Matrix X X ℝ := fun x y => if x = y then a else 0

variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type} {g : ℝ≥0∞}

private theorem exp_diagonal (a : ℝ) (φ : X → ℝ) : Real.exp (ferroExponent (siteMatrix X a) 0 φ) = ∏ z, Real.exp (a * φ z ^ 2 / 2) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [ferroExponent, siteMatrix, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Pi.zero_apply, sum_const_zero, add_zero, sum_div]
  exact sum_congr rfl fun z _ => by ring

private theorem free_moment (hg : 0 < g) (a : ℝ) (x : ι → X) (Q : Finset ι) :
    ∫ φ, ∏ i ∈ Q, φ (x i) ∂ferroLaw g 0 (siteMatrix X a) 0 = ∏ z, oneMoment g a #{i ∈ Q | x i = z} := by
  rw [integral_ferroLaw hg]
  have h1 (φ : X → ℝ) : (∏ i ∈ Q, φ (x i)) * Real.exp (ferroExponent (siteMatrix _ a) 0 φ) =
      ∏ z, φ z ^ #{i ∈ Q | x i = z} * Real.exp (a * φ z ^ 2 / 2) := by
    rw [exp_diagonal, prod_mul_distrib]
    congr 1
    rw [← prod_fiberwise Q x]
    refine prod_congr rfl fun z _ => ?_
    rw [prod_congr rfl (g := fun _ => φ z) fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  simp only [h1]
  simp only [exp_diagonal]
  rw [ferroRef, integral_fintype_prod_eq_prod (fun z s => s ^ #{i ∈ Q | x i = z} * Real.exp (a * s ^ 2 / 2)),
    integral_fintype_prod_eq_prod (fun (_ : X) s => Real.exp (a * s ^ 2 / 2)), ← prod_div_distrib]
  rfl

private theorem oneMoment_zero (hg : 0 < g) (a : ℝ) : oneMoment g a 0 = 1 := by
  have h := isProbabilityMeasure_ferroLaw (X := Unit) hg 0 (siteMatrix Unit a) 0
  have h1 := free_moment (X := Unit) (ι := Unit) hg a (fun _ => ()) ∅
  simpa only [prod_empty, integral_const, probReal_univ, smul_eq_mul, mul_one, filter_empty, card_empty, univ_unique, prod_singleton] using h1.symm

variable [Fintype ι] [DecidableEq ι]

/-- The cumulants of spins at different sites vanish. -/
theorem free_cumulant_eq_zero (hg : 0 < g) (a : ℝ) (x : ι → X) {i j : ι} (hij : x i ≠ x j) :
    signedCumulant (ferroLaw g 0 (siteMatrix X a) 0) x = 0 := by
  have := isProbabilityMeasure_ferroLaw hg 0 (siteMatrix X a) 0
  refine mul_eq_zero_of_right _ ?_
  rw [jointCumulant_eq_partitionCumulant]
  refine partitionCumulantSplit ι _ {k | x k = x i} ⟨i, by simp⟩ (fun h => hij ?_) (by simp) fun Q => ?_
  · have h1 := mem_univ j
    rw [← h] at h1
    exact (mem_filter.1 h1).2.symm
  · simp only [free_moment hg]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun z _ => ?_
    by_cases hz : z = x i
    · have h1 : ({k ∈ Q ∩ ({k | x k = x i} : Finset ι) | x k = z} : Finset ι) = {k ∈ Q | x k = z} := by ext k; simp +contextual [hz]
      have h2 : ({k ∈ Q \ ({k | x k = x i} : Finset ι) | x k = z} : Finset ι) = ∅ := by ext k; simp +contextual [hz]
      rw [h1, h2, card_empty, oneMoment_zero hg, mul_one]
    · have h1 : ({k ∈ Q ∩ ({k | x k = x i} : Finset ι) | x k = z} : Finset ι) = ∅ := by
        ext k
        simp only [mem_filter, mem_inter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        exact fun h h' => hz (h'.symm.trans h.2)
      have h2 : ({k ∈ Q \ ({k | x k = x i} : Finset ι) | x k = z} : Finset ι) = {k ∈ Q | x k = z} := by
        ext k
        simp only [mem_filter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hz (h.2.symm.trans h')⟩, h.2⟩⟩
      rw [h1, h2, card_empty, oneMoment_zero hg, one_mul]

/-- The cumulants at one site are those of one spin. -/
theorem free_cumulant_const (hg : 0 < g) (a : ℝ) (z : X) :
    signedCumulant (ferroLaw g 0 (siteMatrix X a) 0) (fun _ : ι => z) =
      signedCumulant (ferroLaw g 0 (fun _ _ : Unit => a) 0) (fun _ : ι => ()) := by
  have e : (fun _ _ : Unit => a) = siteMatrix Unit a := by funext x y; simp [siteMatrix]
  unfold signedCumulant
  rw [e, jointCumulant_eq_partitionCumulant, jointCumulant_eq_partitionCumulant]
  refine congrArg _ (congrArg _ (funext fun Q => ?_))
  rw [free_moment hg a (fun _ => z), free_moment hg a (fun _ => ()), prod_eq_single z]
  · simp
  · intro y _ hy
    simp [Ne.symm hy, oneMoment_zero hg]
  · simp

end Phi44Eps.Proofs.FixedLength
