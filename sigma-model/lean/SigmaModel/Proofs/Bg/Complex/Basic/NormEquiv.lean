module

public import SigmaModel.Statements.Bg.Complex.NormEquiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Control of polynomial coefficients by real evaluations (L6512–L6553). -/

public section

open MvPolynomial Set
open scoped BigOperators

namespace SigmaModel.Bg

/-- A polynomial which vanishes on a nonempty open set of real points is zero. -/
private theorem polynomial_eq_zero_on_real_open {d : ℕ} (U : Set (Fin d → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty)
    (p : MvPolynomial (Fin d) ℂ) (h : ∀ x ∈ U, eval (fun j => (x j : ℂ)) p = 0) : p = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU x hx
  refine MvPolynomial.funext_set
    (fun i => (fun t : ℝ => (t : ℂ)) '' Ioo (x i - ε) (x i + ε)) (fun i => ?_) ?_
  · exact (Ioo_infinite (by linarith)).image (Complex.ofReal_injective.injOn)
  · intro y hy
    have hy' : ∀ i, ∃ t ∈ Ioo (x i - ε) (x i + ε), (t : ℂ) = y i :=
      fun i => hy i (mem_univ i)
    choose t ht hty using hy'
    have : y = fun j => (t j : ℂ) := funext fun j => (hty j).symm
    rw [this, map_zero]
    refine h t (hb ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(ht i).1, (ht i).2]

theorem NormEquiv.proof : NormEquiv.Stmt := by
  classical
  intro d D U hU hne
  let V := restrictTotalDegree (Fin d) ℂ D
  let ev : U → Module.Dual ℂ V := fun x =>
    (MvPolynomial.aeval (fun j => ((x : Fin d → ℝ) j : ℂ))).toLinearMap ∘ₗ V.subtype
  have hev (x : U) (p : V) : ev x p = eval (fun j => ((x : Fin d → ℝ) j : ℂ)) p.1 := by
    simp [ev]
  have hspan : Submodule.span ℂ (range ev) = ⊤ := by
    have h : (Submodule.span ℂ (range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      rw [Submodule.mem_dualCoannihilator] at hp
      refine (Submodule.mem_bot ℂ).mpr (Subtype.ext ?_)
      refine polynomial_eq_zero_on_real_open U hU hne p.1 fun x hx => ?_
      rw [← hev ⟨x, hx⟩]
      exact hp _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (range ev)),
      h, Submodule.dualAnnihilator_bot]
  have hk (k : Fin d →₀ ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : V) (B : ℝ),
      (∀ x ∈ U, ‖eval (fun j => (x j : ℂ)) p.1‖ ≤ B) → ‖p.1.coeff k‖ ≤ C * B := by
    have hm : (MvPolynomial.lcoeff ℂ k ∘ₗ V.subtype : Module.Dual ℂ V) ∈
        Submodule.span ℂ (range ev) := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
    refine ⟨∑ x ∈ c.support, ‖c x‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun p B hB => ?_⟩
    have h1 : p.1.coeff k = ∑ x ∈ c.support, c x * ev x p := by
      have := congrArg (fun L : Module.Dual ℂ V => L p) hc
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, hev]
    exact mul_le_mul_of_nonneg_left (hB _ x.2) (norm_nonneg _)
  choose C hC0 hC using hk
  let S := (Finsupp.finite_of_degree_le (σ := Fin d) D).toFinset
  have hS : 0 ≤ ∑ k ∈ S, C k := Finset.sum_nonneg fun _ _ => hC0 _
  refine ⟨1 + ∑ k ∈ S, C k, by positivity, fun p B hp hB h k => ?_⟩
  by_cases hkS : k ∈ S
  · refine (hC k ⟨p, (mem_restrictTotalDegree _ _ _).mpr hp⟩ B h).trans
      (mul_le_mul_of_nonneg_right ?_ hB)
    have := Finset.single_le_sum (fun j _ => hC0 j) hkS
    linarith
  · have h1 : D < ∑ i ∈ k.support, k i :=
      not_le.mp fun h => hkS ((Set.Finite.mem_toFinset _).mpr h)
    have : p.coeff k = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hp h1)
    rw [this, norm_zero]
    positivity

end SigmaModel.Bg
