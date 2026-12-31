module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Linear integral equations with a parameter

* `linear_exists`: the equation `N(t) = e + ∫₀ᵗ A(p,s) N(s) ds` has a solution that is continuous in `(p,t)`, if `A` is continuous in `(p,s)`. The solution is the series of
  the iterated integrals.
* `linear_unique`: the homogeneous equation has only the solution `0`, by Grönwall's inequality.
-/

public section

open MeasureTheory Set Function

namespace Phi44Eps.Proofs.Tangent

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_unique {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {g : ℝ → E} (hg : Continuous g)
    (h : ∀ t, 0 ≤ t → g t = ∫ s in (0 : ℝ)..t, A s (g s)) : ∀ t, 0 ≤ t → g t = 0 := by
  intro T hT
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hA.continuousOn
  have hkey : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ a * ∫ s in (0 : ℝ)..t, ‖g s‖ := by
    intro t ht
    rw [← intervalIntegral.integral_const_mul]
    nth_rw 1 [h t ht.1]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs => ?_)
      ((hg.norm.const_mul a).intervalIntegrable _ _)
    exact (A s).le_of_opNorm_le (ha s ⟨hs.1.le, hs.2.trans ht.2⟩) _
  have hE := Forced.le_gronwall (E := fun t => ∫ s in (0 : ℝ)..t, ‖g s‖) (δ := 0) (K := a) (ε := 0) (T := T)
    (intervalIntegral.continuous_primitive (fun _ _ => hg.norm.intervalIntegrable _ _) 0).continuousOn
    (fun t ht => Forced.hasDerivWithinAt_integral hg.norm.continuousOn ht) (by simp)
    (fun t ht => by simpa using hkey t ⟨ht.1, ht.2.le⟩) T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hE
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 ⟨le_rfl, hT⟩)
  exact norm_le_zero_iff.1 ((hkey T ⟨hT, le_rfl⟩).trans (mul_nonpos_of_nonneg_of_nonpos ha0 hE))

/-- The iterated integrals. The upper limit is `max t 0`, so that they are continuous for all real `t`. -/
private noncomputable def iter (A : P → ℝ → E →L[ℝ] E) (e : E) : ℕ → P → ℝ → E
  | 0 => fun _ _ => e
  | n + 1 => fun p t => ∫ s in (0 : ℝ)..(max t 0), A p s (iter A e n p s)

variable [TopologicalSpace P]

private theorem continuous_iter {A : P → ℝ → E →L[ℝ] E} (hA : Continuous (uncurry A)) (e : E) (n : ℕ) : Continuous (uncurry (iter A e n)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (X := P × ℝ) (f := fun q s => A q.1 s (iter A e n q.1 s))
      (s := fun q => max q.2 0) ?_ (by fun_prop)
    have h1 : Continuous fun r : (P × ℝ) × ℝ => (r.1.1, r.2) := by fun_prop
    exact (hA.comp h1).clm_apply (ih.comp h1)

omit [TopologicalSpace P] in
private theorem norm_iter_le {A : P → ℝ → E →L[ℝ] E} (e : E) {p : P} {a T : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ s ∈ Icc 0 T, ‖A p s‖ ≤ a) (n : ℕ) : ∀ t ≤ T, 0 ≤ T → ‖iter A e n p t‖ ≤ ‖e‖ * (a ^ n / n.factorial) * (max t 0) ^ n := by
  induction n with
  | zero => intro t _ _; simp [iter]
  | succ n ih =>
    intro t ht hT
    have hm : max t 0 ≤ T := max_le ht hT
    have h1 : ‖iter A e (n + 1) p t‖ ≤ ∫ s in (0 : ℝ)..(max t 0), a * (‖e‖ * (a ^ n / n.factorial)) * s ^ n := by
      refine intervalIntegral.norm_integral_le_of_norm_le (le_max_right _ _) (ae_of_all _ fun s hs => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hsT : s ≤ T := hs.2.trans hm
      have h2 := ih s hsT hT
      rw [max_eq_left hs.1.le] at h2
      calc ‖A p s (iter A e n p s)‖ ≤ a * ‖iter A e n p s‖ := (A p s).le_of_opNorm_le (ha s ⟨hs.1.le, hsT⟩) _
        _ ≤ a * (‖e‖ * (a ^ n / n.factorial) * s ^ n) := by gcongr
        _ = _ := by ring
    refine h1.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem linear_exists [CompleteSpace E] [LocallyCompactSpace P] {A : P → ℝ → E →L[ℝ] E} (hA : Continuous (uncurry A)) (e : E) :
    ∃ N : P → ℝ → E, Continuous (uncurry N) ∧ ∀ p t, 0 ≤ t → N p t = e + ∫ s in (0 : ℝ)..t, A p s (N p s) := by
  have hloc : ∀ K : Set P, IsCompact K → ∀ T : ℝ, 0 ≤ T → ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ p ∈ K, ∀ t ≤ T, ‖iter A e n p t‖ ≤ u n := by
    intro K hK T hT
    obtain ⟨a, ha⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn hA.continuousOn
    refine ⟨fun n => ‖e‖ * ((|a| * T) ^ n / n.factorial), (Real.summable_pow_div_factorial _).mul_left _, fun n p hp t ht => ?_⟩
    refine (norm_iter_le e (abs_nonneg a) (fun s hs => (ha (p, s) ⟨hp, hs⟩).trans (le_abs_self a)) n t ht hT).trans ?_
    calc _ ≤ ‖e‖ * (|a| ^ n / n.factorial) * T ^ n := by gcongr; exact max_le ht hT
      _ = _ := by ring
  refine ⟨fun p t => ∑' n, iter A e n p t, ?_, fun p t ht => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨p, t⟩ => ?_
    obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
    obtain ⟨u, hu, hb⟩ := hloc K hK (|t| + 1) (by positivity)
    have hc : ContinuousOn (fun q : P × ℝ => ∑' n, iter A e n q.1 q.2) (K ×ˢ Iic (|t| + 1)) :=
      continuousOn_tsum (fun n => (continuous_iter hA e n).continuousOn) hu fun n q hq => hb n q.1 hq.1 q.2 hq.2
    exact hc.continuousAt (prod_mem_nhds hKp (Iic_mem_nhds ((le_abs_self t).trans_lt (lt_add_one _))))
  · obtain ⟨u, hu, hb⟩ := hloc {p} isCompact_singleton t ht
    have hS : ∀ s ≤ t, Summable fun n => iter A e n p s := fun s hs => hu.of_norm_bounded fun n => hb n p rfl s hs
    obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) (f := A p) (hA.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hsum : HasSum (fun n => ∫ s in (0 : ℝ)..t, A p s (iter A e n p s)) (∫ s in (0 : ℝ)..t, A p s (∑' n, iter A e n p s)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => a * u n) (fun n => ?_) (fun n => ae_of_all _ fun s hs => ?_)
        (ae_of_all _ fun s _ => hu.mul_left a) (by simp) (ae_of_all _ fun s hs => ?_)
      · have h1 : Continuous fun s : ℝ => (p, s) := by fun_prop
        exact ((hA.comp h1).clm_apply ((continuous_iter hA e n).comp h1)).aestronglyMeasurable
      · rw [uIoc_of_le ht] at hs
        have h1 := ha s ⟨hs.1.le, hs.2⟩
        exact ((A p s).le_of_opNorm_le h1 _).trans (mul_le_mul_of_nonneg_left (hb n p rfl s hs.2) ((norm_nonneg _).trans h1))
      · rw [uIoc_of_le ht] at hs
        exact (hS s hs.2).hasSum.mapL (A p s)
    beta_reduce
    rw [(hS t le_rfl).tsum_eq_zero_add, ← hsum.tsum_eq]
    simp only [iter, max_eq_left ht]

end Phi44Eps.Proofs.Tangent
