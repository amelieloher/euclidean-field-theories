module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! # Joint cumulants are multilinear

The moment of a block `Q` is a sum over the choices `d : Q → κ`. A choice `c : ι → κ` for all indices is the same as one choice for each block of a partition, so the
product over the blocks is a sum over `c`. -/

open Finset MeasureTheory

namespace Phi44Eps.Proofs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A product over the blocks of sums over the choices in the block is the sum over the choices for all indices. -/
private theorem prod_parts_sum (P : Finpartition (univ : Finset ι)) (f : ∀ Q : Finset ι, (Q → κ) → ℝ) :
    ∏ Q ∈ P.parts, ∑ d : Q → κ, f Q d = ∑ c : ι → κ, ∏ Q ∈ P.parts, f Q fun i => c i := by
  classical
  rw [← prod_coe_sort P.parts fun Q => ∑ d : Q → κ, f Q d, Fintype.prod_sum]
  symm
  refine Fintype.sum_bijective (fun (c : ι → κ) (Q : P.parts) (i : Q.1) => c i) ⟨?_, ?_⟩ _ _ ?_
  · intro c c' h
    funext i
    exact congrFun (congrFun h ⟨P.part i, P.part_mem.2 (mem_univ i)⟩) ⟨i, P.mem_part (mem_univ i)⟩
  · intro D
    refine ⟨fun i => D ⟨P.part i, P.part_mem.2 (mem_univ i)⟩ ⟨i, P.mem_part (mem_univ i)⟩, ?_⟩
    funext Q i
    obtain ⟨Q, hQ⟩ := Q
    obtain ⟨i, hi⟩ := i
    obtain rfl : P.part i = Q := P.part_eq_of_mem hQ hi
    rfl
  · intro c
    exact (prod_coe_sort P.parts fun Q => f Q fun i => c i).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype ι] [MeasurableSpace Ω] in
private theorem prod_linear (a : ι → κ → ℝ) (F : ι → κ → Ω → ℝ) (Q : Finset ι) (ω : Ω) :
    ∏ i ∈ Q, ∑ k, a i k * F i k ω = ∑ d : Q → κ, (∏ i : Q, a i (d i)) * ∏ i : Q, F i (d i) ω := by
  classical
  rw [← prod_coe_sort Q fun i => ∑ k, a i k * F i k ω, Fintype.prod_sum]
  exact Fintype.sum_congr _ _ fun d => prod_mul_distrib

omit [Fintype ι] [Fintype κ] in
private theorem integrable_choice [IsFiniteMeasure μ] {F : ι → κ → Ω → ℝ} (hF : ∀ c : ι → κ, HasJointMoments μ fun i => F i (c i))
    (Q : Finset ι) (d : Q → κ) : Integrable (fun ω => ∏ i : Q, F i (d i) ω) μ := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  · let c : ι → κ := fun i => if h : i ∈ Q then d ⟨i, h⟩ else d ⟨i₀, hi₀⟩
    have h := hF c Q
    have hc (i : Q) : c i = d i := dite_eq_left i.2
    refine h.congr (.of_forall fun ω => ?_)
    change ∏ i ∈ Q, F i (c i) ω = _
    rw [← prod_coe_sort Q fun i => F i (c i) ω]
    exact Fintype.prod_congr _ _ fun i => by rw [hc]

/-- The target `JointCumulantMultilinear`. -/
public theorem jointCumulantMultilinear : JointCumulantMultilinear.Stmt := by
  intro Ω _ μ _ ι κ _ _ _ a F hF
  constructor
  · intro Q
    simp only [prod_linear]
    exact integrable_finsetSum _ fun d _ => (integrable_choice hF Q d).const_mul _
  · have hmoment (Q : Finset ι) : ∫ ω, ∏ i ∈ Q, ∑ k, a i k * F i k ω ∂μ =
        ∑ d : Q → κ, (∏ i : Q, a i (d i)) * ∫ ω, ∏ i : Q, F i (d i) ω ∂μ := by
      simp only [prod_linear]
      rw [integral_finsetSum _ fun d _ => (integrable_choice hF Q d).const_mul _]
      simp only [integral_const_mul]
    have hblock (P : Finpartition (univ : Finset ι)) (c : ι → κ) : ∏ Q ∈ P.parts, ∏ i : Q, a i (c i) = ∏ i, a i (c i) := by
      calc
        _ = ∏ Q ∈ P.parts, ∏ i ∈ Q, a i (c i) :=
          prod_congr rfl fun Q _ => prod_coe_sort Q fun i => a i (c i)
        _ = _ := by
          conv_rhs => rw [← P.biUnion_parts]
          exact (prod_biUnion P.supIndep.pairwiseDisjoint).symm
    simp only [jointCumulant, hmoment, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro P _
    rw [prod_parts_sum P fun Q d => (∏ i : Q, a i (d i)) * ∫ ω, ∏ i : Q, F i (d i) ω ∂μ, mul_sum]
    apply sum_congr rfl
    intro c _
    rw [prod_mul_distrib, hblock]
    have hQ (Q : Finset ι) : ∫ ω, ∏ i : Q, F i (c i) ω ∂μ = ∫ ω, ∏ i ∈ Q, F i (c i) ω ∂μ :=
      integral_congr_ae (.of_forall fun ω => prod_coe_sort Q fun i => F i (c i) ω)
    simp only [hQ]
    ring

end Phi44Eps.Proofs
