module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness

/-!
# Functions of finitely many spins

Paper `paper/phi44eps.tex`, line 1058: the inequalities pass to the limit "for functions `F_i` of finitely many spins". `IsLocal F` says that `F` is a continuous function of finitely many
spins that grows at most exponentially. Such functions are closed under sums and products, they contain the Lipschitz functions and the exponentials of linear functions, and under local
convergence of laws their means, covariances and joint cumulants converge.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowingSource

variable {X : Type*} {F G : (X → ℝ) → ℝ}

/-- `F` is a continuous function of finitely many spins that grows at most exponentially. -/
structure IsLocal (F : (X → ℝ) → ℝ) : Prop where
  continuous : Continuous F
  bound : ∃ (s : Finset X) (C : ℝ), DependsOnSpins s F ∧ 0 ≤ C ∧ ∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|)

private theorem sum_abs_le {s t : Finset X} (h : s ⊆ t) (φ : X → ℝ) : ∑ x ∈ s, |φ x| ≤ ∑ x ∈ t, |φ x| :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

private theorem sum_abs_nonneg (s : Finset X) (φ : X → ℝ) : 0 ≤ ∑ x ∈ s, |φ x| := sum_nonneg fun _ _ => abs_nonneg _

theorem IsLocal.mul (hF : IsLocal F) (hG : IsLocal G) : IsLocal fun φ => F φ * G φ := by
  classical
  obtain ⟨cF, s, C, dF, hC, bF⟩ := hF
  obtain ⟨cG, t, D, dG, hD, bG⟩ := hG
  refine ⟨cF.mul cG, s ∪ t, C * D + C + D, fun φ φ' h => ?_, by positivity, fun φ => ?_⟩
  · exact congrArg₂ (· * ·) (dF φ φ' fun x hx => h x (mem_union_left t hx)) (dG φ φ' fun x hx => h x (mem_union_right s hx))
  have h1 := sum_abs_le (subset_union_left (s₁ := s) (s₂ := t)) φ
  have h2 := sum_abs_le (subset_union_right (s₁ := s) (s₂ := t)) φ
  have h3 := sum_abs_nonneg (s ∪ t) φ
  rw [abs_mul]
  calc |F φ| * |G φ| ≤ (C * Real.exp (C * ∑ x ∈ s, |φ x|)) * (D * Real.exp (D * ∑ x ∈ t, |φ x|)) :=
        mul_le_mul (bF φ) (bG φ) (abs_nonneg _) (by positivity)
    _ = C * D * Real.exp (C * ∑ x ∈ s, |φ x| + D * ∑ x ∈ t, |φ x|) := by rw [Real.exp_add]; ring
    _ ≤ (C * D + C + D) * Real.exp ((C * D + C + D) * ∑ x ∈ s ∪ t, |φ x|) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        have h4 := mul_le_mul_of_nonneg_left h1 hC
        have h5 := mul_le_mul_of_nonneg_left h2 hD
        have h6 := mul_nonneg (mul_nonneg hC hD) h3
        linarith

/-- Lipschitz functions of finitely many spins are local. -/
theorem isLocal_of_lipschitz {s : Finset X} {l : X → ℝ} (hF : ∀ φ φ', |F φ - F φ'| ≤ ∑ x ∈ s, l x * |φ x - φ' x|) : IsLocal F := by
  refine ⟨?_, s, |F 0| + ∑ x ∈ s, |l x| + 1, fun φ φ' h => ?_, by positivity, fun φ => ?_⟩
  · refine continuous_iff_continuousAt.mpr fun φ₀ => tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun φ => hF φ φ₀) ?_
    have hc : Continuous fun φ : X → ℝ => ∑ x ∈ s, l x * |φ x - φ₀ x| := by fun_prop
    simpa using hc.tendsto φ₀
  · have h1 := hF φ φ'
    rw [sum_eq_zero fun x hx => by rw [h x hx, sub_self, abs_zero, mul_zero]] at h1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  · set S := ∑ x ∈ s, |φ x|
    set L := ∑ x ∈ s, |l x|
    have hS : 0 ≤ S := sum_abs_nonneg s φ
    have hL : 0 ≤ L := sum_abs_nonneg s l
    have h1 := hF φ 0
    simp only [Pi.zero_apply, sub_zero] at h1
    have h2 : ∑ x ∈ s, l x * |φ x| ≤ L * S := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (abs_nonneg _)
      exact single_le_sum (f := fun x => |l x|) (fun _ _ => abs_nonneg _) hx
    have h3 := abs_sub_abs_le_abs_sub (F φ) (F 0)
    have h4 := abs_nonneg (F 0)
    have h5 : 1 + S ≤ Real.exp ((|F 0| + L + 1) * S) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith [mul_nonneg h4 hS, mul_nonneg hL hS]
    calc |F φ| ≤ (|F 0| + L + 1) * (1 + S) := by linarith [mul_nonneg h4 hS]
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

theorem isLocal_const (c : ℝ) : IsLocal fun _ : X → ℝ => c := isLocal_of_lipschitz (s := ∅) (l := 0) fun φ φ' => by simp

theorem lipschitz_linearSum (s : Finset X) (f φ φ' : X → ℝ) : |linearSum s f φ - linearSum s f φ'| ≤ ∑ x ∈ s, |f x| * |φ x - φ' x| := by
  rw [linearSum, linearSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [← mul_sub, abs_mul]

theorem isLocal_linearSum (s : Finset X) (f : X → ℝ) : IsLocal (linearSum s f) := isLocal_of_lipschitz (lipschitz_linearSum s f)

theorem isLocal_apply (x : X) : IsLocal fun φ : X → ℝ => φ x :=
  isLocal_of_lipschitz (s := {x}) (l := 1) fun φ φ' => by simp

theorem isLocal_exp_linearSum (s : Finset X) (f : X → ℝ) : IsLocal fun φ => Real.exp (linearSum s f φ) := by
  have h0 := isLocal_linearSum s f
  refine ⟨Real.continuous_exp.comp h0.continuous, s, 1 + ∑ x ∈ s, |f x|, fun φ φ' h => ?_, by positivity, fun φ => ?_⟩
  · exact congrArg Real.exp (sum_congr rfl fun x hx => by rw [h x hx])
  · have h1 : linearSum s f φ ≤ (1 + ∑ x ∈ s, |f x|) * ∑ x ∈ s, |φ x| := by
      rw [linearSum, mul_sum]
      refine sum_le_sum fun x hx => (le_abs_self _).trans ?_
      rw [abs_mul]
      have := single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) hx
      exact mul_le_mul_of_nonneg_right (this.trans (by linarith)) (abs_nonneg _)
    rw [Real.abs_exp]
    exact (Real.exp_le_exp.2 h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [sum_abs_nonneg s f]))

theorem isLocal_prod {ι : Type*} (Q : Finset ι) {F : ι → (X → ℝ) → ℝ} (hF : ∀ i, IsLocal (F i)) : IsLocal fun φ => ∏ i ∈ Q, F i φ := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using isLocal_const (X := X) 1
  | insert i Q hi ih =>
    simp only [prod_insert hi]
    exact (hF i).mul ih

/-- A bounded continuous function of finitely many spins is local. -/
theorem isLocal_of_bounded {s : Finset X} (hc : Continuous F) (hs : DependsOnSpins s F) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ φ, |F φ| ≤ C) : IsLocal F :=
  ⟨hc, s, C, hs, hC, fun φ => (hb φ).trans (le_mul_of_one_le_right hC (Real.one_le_exp (mul_nonneg hC (sum_abs_nonneg s φ))))⟩

theorem IsLocal.expBounded [Fintype X] (hF : IsLocal F) : ExpBounded F := by
  obtain ⟨-, s, C, -, hC, hb⟩ := hF
  refine ⟨C, fun φ => (hb φ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)⟩
  exact mul_le_mul_of_nonneg_left (sum_abs_le (subset_univ s) φ) hC

theorem IsLocal.integrable [Countable X] {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hF : IsLocal F) : Integrable F μ := by
  obtain ⟨hc, s, C, -, -, hb⟩ := hF
  exact Convergence.integrable_of_expBound (hμ.2 s C) hc.measurable.aestronglyMeasurable hb

theorem IsLocal.memLp [Countable X] {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hF : IsLocal F) : MemLp F 2 μ :=
  (memLp_two_iff_integrable_sq hF.continuous.measurable.aestronglyMeasurable).2 (((hF.mul hF).integrable hμ).congr (ae_of_all _ fun _ => (sq _).symm))

/-! ### Limits -/

section Limits

variable {ι : Type*} {μ : ι → Measure Field} {l : Filter ι} {ν : Measure Field} {F G : Field → ℝ}

theorem continuous_extendZero (s : Finset Site) : Continuous (extendZero s) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ s
  · simp only [extendZero, hx, dite_true]; fun_prop
  · simp only [extendZero, hx, dite_false]; fun_prop

/-- Means of local functions converge. -/
theorem IsLocal.tendsto_integral (hF : IsLocal F) (h : ConvergesLocally μ l ν) : Tendsto (fun i => ∫ φ, F φ ∂μ i) l (𝓝 (∫ φ, F φ ∂ν)) := by
  obtain ⟨hc, s, C, hs, -, hb⟩ := hF
  have e (φ : Field) : F (extendZero s (restrictTo s φ)) = F φ := hs _ _ fun x hx => by simp [extendZero, restrictTo, hx]
  have key := (h s (fun z => F (extendZero s z)) (hc.comp (continuous_extendZero s)) ⟨C, fun z => (hb _).trans_eq ?_⟩).2.2
  · simpa only [e] using key
  · rw [← sum_coe_sort s]
    congr 3
    exact sum_congr rfl fun x _ => by simp [extendZero]

/-- Covariances of local functions converge. -/
theorem IsLocal.tendsto_covariance (hF : IsLocal F) (hG : IsLocal G) (hμ : ∀ i, HasExpMoments (μ i)) (hν : HasExpMoments ν) (h : ConvergesLocally μ l ν) :
    Tendsto (fun i => cov[F, G; μ i]) l (𝓝 cov[F, G; ν]) := by
  have e {ρ : Measure Field} (hρ : HasExpMoments ρ) : cov[F, G; ρ] = ∫ φ, F φ * G φ ∂ρ - (∫ φ, F φ ∂ρ) * ∫ φ, G φ ∂ρ := by
    have := hρ.1
    exact covariance_eq_sub (hF.memLp hρ) (hG.memLp hρ)
  simp only [e hν, e (hμ _)]
  exact ((hF.mul hG).tendsto_integral h).sub ((hF.tendsto_integral h).mul (hG.tendsto_integral h))

/-- Joint cumulants of local functions converge. -/
theorem tendsto_jointCumulant {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Field → ℝ} (hF : ∀ k, IsLocal (F k)) (h : ConvergesLocally μ l ν) :
    Tendsto (fun i => jointCumulant (μ i) F) l (𝓝 (jointCumulant ν F)) := by
  unfold jointCumulant
  exact tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun Q _ => (isLocal_prod Q hF).tendsto_integral h).const_mul _

end Limits

end Phi44Eps.Proofs.GrowingSource
