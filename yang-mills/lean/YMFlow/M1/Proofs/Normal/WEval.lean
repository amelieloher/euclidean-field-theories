module
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
public import YMFlow.Defs.Admissible
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.Taylor.Taylor32

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Normal

open YMFlow

variable {N : ℕ}

theorem sum_piFinset_two {S : Finset (Link ℤ)} (f : (Fin 2 → Link ℤ) → ℝ) :
    ∑ es ∈ Fintype.piFinset (fun _ : Fin 2 => S), f es = ∑ a ∈ S, ∑ b ∈ S, f ![a, b] := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun es => (es 0, es 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
  · intro es h
    simp only [Fintype.mem_piFinset] at h
    simp [h 0, h 1]
  · intro p h
    simp only [Finset.mem_product] at h
    simp only [Fintype.mem_piFinset]
    intro i; fin_cases i <;> simp [h.1, h.2]
  · intro es _
    funext i; fin_cases i <;> rfl
  · intro p _; rfl
  · intro es _
    congr 1
    funext i; fin_cases i <;> rfl

theorem lie_apply_sum (A : Link ℤ →₀ Lie N) (x : Link ℤ) :
    A x = ∑ e ∈ A.support, (if x = e then (1 : ℝ) else 0) • A e := by
  by_cases h : x ∈ A.support
  · simp [h]
  · rw [Finsupp.notMem_support_iff.1 h]
    refine (Finset.sum_eq_zero fun e he => ?_).symm
    have : x ≠ e := fun hx => h (hx ▸ he)
    simp [this]

theorem curl_lie_eq (A : Link ℤ →₀ Lie N) (q : Plaq ℤ) :
    curl (⇑A) q = ∑ e ∈ A.support, curl (unitField e) q • A e := by
  have h1 : ∀ e : Link ℤ, curl (unitField e) q • A e =
      (if q.links 0 = e then (1 : ℝ) else 0) • A e + (if q.links 1 = e then (1 : ℝ) else 0) • A e -
        (if q.links 2 = e then (1 : ℝ) else 0) • A e - (if q.links 3 = e then (1 : ℝ) else 0) • A e :=
    fun e => by rw [Lib.OneStep.curl_unitField_eq]; module
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h0 : curl (⇑A) q = A (q.links 0) + A (q.links 1) - A (q.links 2) - A (q.links 3) := rfl
  rw [h0, lie_apply_sum A (q.links 0), lie_apply_sum A (q.links 1), lie_apply_sum A (q.links 2),
    lie_apply_sum A (q.links 3)]

theorem norm_curl_sq (A : Link ℤ →₀ Lie N) (q : Plaq ℤ) :
    ‖curl (⇑A) q‖ ^ 2 = ∑ e ∈ A.support, ∑ e' ∈ A.support,
      curl (unitField e) q * curl (unitField e') q * inner ℝ (A e) (A e') := by
  rw [← real_inner_self_eq_norm_sq, curl_lie_eq, sum_inner]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem plaq_ext {A : Link ℤ →₀ Lie N} (e e' : Link ℤ) (he : e ∈ A.support) (k : ℝ) :
    (∑ q ∈ plaqAround {e}, curl (unitField e) q * curl (unitField e') q) * k =
      ∑ q ∈ plaqAround A.support, curl (unitField e) q * curl (unitField e') q * k := by
  have hsub : plaqAround {e} ⊆ plaqAround A.support := by
    intro q hq
    obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hq).2
    exact mem_plaqAround_of ⟨k, by rw [Finset.mem_singleton.1 hk]; exact he⟩
  rw [Finset.sum_mul]
  refine Finset.sum_subset hsub fun q _ hq => ?_
  rw [curl_unitField_eq_zero hq]; ring

theorem evalFin_canon {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hW : W.a = canonicalWilsonTerm) (A : Link ℤ →₀ Lie N) :
    (coverForm (Lib.OneStep.normLT W).a 2 one_le_two).evalFin ![A, A] =
      ∑ p ∈ plaqAround A.support, ‖curl (⇑A) p‖ ^ 2 := by
  unfold Form.evalFin
  have hs : ∀ i : Fin 2, (![A, A] i).support = A.support := fun i => by fin_cases i <;> rfl
  simp only [hs]
  rw [sum_piFinset_two]
  have h1 : ∀ a b : Link ℤ, (coverForm (Lib.OneStep.normLT W).a 2 one_le_two ![a, b])
      (fun i => (![A, A] i) (![a, b] i)) = curlKern a b * inner ℝ (A a) (A b) := fun a b => by
    have := Lib.OneStep.hessian_normLT_canon W hW a b (A a) (A b)
    rw [Lib.Taylor.hessian_eq_coverForm] at this
    rw [← this]
    congr 1
    funext i; fin_cases i <;> rfl
  simp only [h1]
  simp only [norm_curl_sq]
  have hR : ∑ q ∈ plaqAround A.support, ∑ e ∈ A.support, ∑ e' ∈ A.support,
      curl (unitField e) q * curl (unitField e') q * inner ℝ (A e) (A e') =
      ∑ e ∈ A.support, ∑ e' ∈ A.support, ∑ q ∈ plaqAround A.support,
      curl (unitField e) q * curl (unitField e') q * inner ℝ (A e) (A e') :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_comm)
  rw [hR]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun e' he' => ?_
  exact plaq_ext (A := A) e e' he _

end YMFlow.M1.Normal
