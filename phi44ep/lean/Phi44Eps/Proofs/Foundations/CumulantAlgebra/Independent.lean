module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Split
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-! # Cumulants of independent groups, and constants in cumulants

Both are cases of `PartitionCumulantSplit`: the moments of independent groups split, and so do the moments of a family with an entry that is the constant `1`. -/

open Finset MeasureTheory ProbabilityTheory

namespace Phi44Eps.Proofs

/-- The target `JointCumulantIndependent`. -/
public theorem jointCumulantIndependent : JointCumulantIndependent.Stmt := by
  intro Ω _ μ _ ι _ _ F S hSn hS hF hind
  rw [jointCumulant_eq_partitionCumulant]
  refine partitionCumulantSplit ι _ S hSn hS (by simp) fun Q => ?_
  let g (T : Finset ι) (x : T → ℝ) : ℝ := ∏ i : T, if i.1 ∈ Q then x i else 1
  have hg (T : Finset ι) : Measurable (g T) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    by_cases h : i.1 ∈ Q
    · simpa only [h, ite_true] using measurable_pi_apply i
    · simpa only [h, ite_false] using measurable_const
  have hgF (T : Finset ι) (ω : Ω) : g T (fun i => F i ω) = ∏ i ∈ Q ∩ T, F i ω := by
    change ∏ i : T, (if i.1 ∈ Q then F i ω else 1) = _
    rw [prod_coe_sort T fun i => if i ∈ Q then F i ω else 1, prod_ite_mem, inter_comm]
  have hm (T : Finset ι) : AEStronglyMeasurable (fun ω => ∏ i ∈ Q ∩ T, F i ω) μ :=
    (Finset.aemeasurable_fun_prod _ fun i _ => hF i).aestronglyMeasurable
  have hi : IndepFun (fun ω => ∏ i ∈ Q ∩ S, F i ω) (fun ω => ∏ i ∈ Q ∩ Sᶜ, F i ω) μ := by
    have h := hind.comp (hg S) (hg Sᶜ)
    simpa only [Function.comp_def, hgF] using h
  have hQ : Q \ S = Q ∩ Sᶜ := sdiff_eq_inter_compl Q S
  rw [hQ, ← hi.integral_fun_mul_eq_mul_integral (hm S) (hm Sᶜ), ← hQ]
  exact integral_congr_ae (.of_forall fun ω => (prod_inter_mul_prod_sdiff Q S fun i => F i ω).symm)

/-- A cumulant of order at least two with an entry that is the constant `1` vanishes. -/
private theorem jointCumulant_eq_zero_of_one {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    (F : ι → Ω → ℝ) (hcard : 2 ≤ Fintype.card ι) (i : ι) (hi : ∀ ω, F i ω = 1) : jointCumulant μ F = 0 := by
  rw [jointCumulant_eq_partitionCumulant]
  have hne : ({i} : Finset ι) ≠ univ := by
    intro h
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega
  refine partitionCumulantSplit ι _ {i} (singleton_nonempty i) hne (by simp) fun Q => ?_
  have h1 (ω : Ω) : ∏ j ∈ Q ∩ {i}, F j ω = 1 := prod_eq_one fun j hj => by
    rw [mem_singleton.mp (mem_inter.mp hj).2, hi]
  have h2 (ω : Ω) : ∏ j ∈ Q, F j ω = ∏ j ∈ Q \ {i}, F j ω := by
    rw [← prod_inter_mul_prod_sdiff Q {i} fun j => F j ω, h1, one_mul]
  simp only [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The target `JointCumulantShift`. -/
public theorem jointCumulantShift : JointCumulantShift.Stmt := by
  intro Ω _ μ _ ι _ _ F c hcard hF
  let a (i : ι) (b : Bool) : ℝ := if b then 1 else c i
  let H (i : ι) (b : Bool) (ω : Ω) : ℝ := if b then F i ω else 1
  have hH (b : ι → Bool) : HasJointMoments μ fun i => H i (b i) := by
    intro Q
    refine (hF (Q.filter fun i => b i = true)).congr (.of_forall fun ω => ?_)
    exact prod_filter _ _
  have hsum : (fun i ω => F i ω + c i) = fun i ω => ∑ b, a i b * H i b ω := by
    funext i ω
    simp [a, H]
  rw [hsum, (jointCumulantMultilinear Ω μ ι Bool a H hH).2, sum_eq_single fun _ => true]
  · simp [a, H]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    rw [jointCumulant_eq_zero_of_one _ hcard i fun ω => ?_, mul_zero]
    simp [H, Bool.eq_false_iff.mpr hi]
  · exact fun h => (h (mem_univ _)).elim

end Phi44Eps.Proofs
