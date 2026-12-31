module

public import Phi44Eps.Defs.Core.Cumulant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Cumulants that are linear in one entry, and cumulants of odd order

Two facts for line 1726 of `paper/phi44eps.tex`:

* `jointCumulant_sum_entry`: a joint cumulant is linear in the entry with the index `none`;
* `jointCumulant_eq_zero_of_odd`: a cumulant of odd order vanishes if all moments of odd order vanish ("the derivatives of `log Z` of odd order vanish").
-/

open Finset MeasureTheory

namespace Phi44Eps.Proofs.FiniteFlow

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- A joint cumulant is linear in one entry. -/
public theorem jointCumulant_sum_entry {κ : Type*} [Fintype κ] (μ : Measure Ω) (F : ι → Ω → ℝ) (c : κ → ℝ) (W : κ → Ω → ℝ)
    (h : ∀ k, HasJointMoments μ fun o : Option ι => o.elim (W k) F) :
    jointCumulant μ (fun o : Option ι => o.elim (fun ω => ∑ k, c k * W k ω) F) =
      ∑ k, c k * jointCumulant μ fun o : Option ι => o.elim (W k) F := by
  simp only [jointCumulant, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  have hA := π.part_mem.mpr (mem_univ (none : Option ι))
  have hn := π.mem_part_self.mpr (mem_univ (none : Option ι))
  -- the block of `none` is linear in the entry
  have h1 : ∫ ω, ∏ o ∈ π.part none, (o.elim (fun ω => ∑ k, c k * W k ω) F : Ω → ℝ) ω ∂μ =
      ∑ k, c k * ∫ ω, ∏ o ∈ π.part none, (o.elim (W k) F : Ω → ℝ) ω ∂μ := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (h k (π.part none)).const_mul (c k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have h2 : ∀ V : Ω → ℝ, ∏ o ∈ π.part none, (o.elim V F : Ω → ℝ) ω = V ω * ∏ o ∈ (π.part none).erase none, (o.elim 0 F : Ω → ℝ) ω := fun V => by
      rw [← mul_prod_erase _ _ hn]
      refine congrArg _ (prod_congr rfl fun o ho => ?_)
      rcases o with _ | i
      · exact absurd rfl (ne_of_mem_erase ho)
      · rfl
    simp only [h2, sum_mul, mul_assoc]
  -- the other blocks do not contain it
  have h3 : ∀ V : Ω → ℝ, ∏ Q ∈ π.parts.erase (π.part none), ∫ ω, ∏ o ∈ Q, (o.elim V F : Ω → ℝ) ω ∂μ =
      ∏ Q ∈ π.parts.erase (π.part none), ∫ ω, ∏ o ∈ Q, (o.elim 0 F : Ω → ℝ) ω ∂μ := fun V => by
    refine prod_congr rfl fun Q hQ => integral_congr_ae (Filter.Eventually.of_forall fun ω => prod_congr rfl fun o ho => ?_)
    rcases o with _ | i
    · exact absurd (π.part_eq_of_mem (mem_of_mem_erase hQ) ho).symm (ne_of_mem_erase hQ)
    · rfl
  simp only [← mul_prod_erase _ _ hA, h1, h3, sum_mul, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- If all moments of odd order vanish, then the cumulant of a family with an odd number of entries vanishes: a partition of an odd set has an odd block. -/
public theorem jointCumulant_eq_zero_of_odd (μ : Measure Ω) (F : ι → Ω → ℝ) (hF : ∀ Q : Finset ι, Odd #Q → ∫ ω, ∏ i ∈ Q, F i ω ∂μ = 0)
    (hι : Odd (Fintype.card ι)) : jointCumulant μ F = 0 := by
  refine sum_eq_zero fun π _ => ?_
  obtain ⟨Q, hQ, hodd⟩ : ∃ Q ∈ π.parts, Odd #Q := by
    by_contra hn
    push Not at hn
    have h1 : Even (∑ Q ∈ π.parts, #Q) := even_sum _ fun Q hQ => Nat.not_odd_iff_even.mp (hn Q hQ)
    rw [π.sum_card_parts, card_univ] at h1
    exact Nat.not_even_iff_odd.mpr hι h1
  rw [prod_eq_zero hQ (hF Q hodd), mul_zero]

end Phi44Eps.Proofs.FiniteFlow
