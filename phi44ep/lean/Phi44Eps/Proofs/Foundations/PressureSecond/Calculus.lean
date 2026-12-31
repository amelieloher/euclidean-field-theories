module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of functions with bounded and convergent second derivatives

For paper `paper/phi44eps.tex`, lines 324–328 and 5360 ("its second derivative … converges …, so the limit is `p''`"). If `f_n → F` on an open interval, and the second derivatives of `f_n` are bounded by one
constant and converge at every point to a continuous function `U`, then `F` is twice continuously differentiable and `F'' = U`.

The proof is Taylor's formula `f_n(s) = f_n(x) + (s-x) f_n'(x) + ∫_x^s (s-t) f_n''(t) dt`, with dominated convergence. The numbers `f_n'(x)` converge because the other terms do.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.PressureSecond

/-- The limit of functions with bounded second derivatives that converge to a continuous function `U` has the second derivative `U`. -/
theorem contDiffAt_two_of_tendsto {a b B : ℝ} {f f' u : ℕ → ℝ → ℝ} {F U : ℝ → ℝ} (h1 : ∀ n, ∀ s ∈ Ioo a b, HasDerivAt (f n) (f' n s) s)
    (h2 : ∀ n, ∀ s ∈ Ioo a b, HasDerivAt (f' n) (u n s) s) (hB : ∀ n, ∀ s ∈ Ioo a b, |u n s| ≤ B) (hf : ∀ s ∈ Ioo a b, Tendsto (fun n => f n s) atTop (𝓝 (F s)))
    (hu : ∀ s ∈ Ioo a b, Tendsto (fun n => u n s) atTop (𝓝 (U s))) (hU : ContinuousOn U (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 F x ∧ iteratedDeriv 2 F x = U x := by
  have hsub {s : ℝ} (hs : s ∈ Ioo a b) : uIcc x s ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hs
  have hsub' {s : ℝ} (hs : s ∈ Ioo a b) : uIoc x s ⊆ Ioo a b := uIoc_subset_uIcc.trans (hsub hs)
  have hmeas (n : ℕ) {s : ℝ} (hs : s ∈ Ioo a b) : AEStronglyMeasurable (fun t => (s - t) * u n t) (volume.restrict (uIoc x s)) := by
    have h0 : Measurable fun t => (s - t) * deriv (f' n) t := (measurable_const.sub measurable_id).mul (measurable_deriv (f' n))
    refine h0.aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun t ht => ?_)
    simp only [(h2 n t (hsub' hs ht)).deriv]
  have hbd (n : ℕ) {s : ℝ} (hs : s ∈ Ioo a b) : ∀ t ∈ uIoc x s, ‖(s - t) * u n t‖ ≤ |s - x| * B := fun t ht => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hB n t (hsub' hs ht)) (abs_nonneg _) (abs_nonneg _)
    exact abs_sub_right_of_mem_uIcc (uIoc_subset_uIcc ht)
  -- Taylor's formula
  have key (n : ℕ) {s : ℝ} (hs : s ∈ Ioo a b) : ∫ t in x..s, (s - t) * u n t = f n s - f n x - (s - x) * f' n x := by
    have hd : ∀ t ∈ uIcc x s, HasDerivAt (fun t => (s - t) * f' n t + f n t) ((s - t) * u n t) t := fun t ht => by
      have := (((hasDerivAt_id t).const_sub s).mul (h2 n t (hsub hs ht))).add (h1 n t (hsub hs ht))
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have hi : IntervalIntegrable (fun t => (s - t) * u n t) volume x s :=
      (intervalIntegrable_const (c := |s - x| * B)).mono_fun' (hmeas n hs) ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ (hbd n hs)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    ring
  have hlim {s : ℝ} (hs : s ∈ Ioo a b) : Tendsto (fun n => ∫ t in x..s, (s - t) * u n t) atTop (𝓝 (∫ t in x..s, (s - t) * U t)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => |s - x| * B) (.of_forall fun n => hmeas n hs)
      (.of_forall fun n => ae_of_all _ (hbd n hs)) intervalIntegrable_const (ae_of_all _ fun t ht => (hu t (hsub' hs ht)).const_mul _)
  -- the first derivatives converge at `x`
  obtain ⟨p, hp⟩ : ∃ p, Tendsto (fun n => f' n x) atTop (𝓝 p) := by
    obtain ⟨s, hs1, hs2⟩ := exists_between hx.2
    have hs : s ∈ Ioo a b := ⟨hx.1.trans hs1, hs2⟩
    refine ⟨_, ((((hf s hs).sub (hf x hx)).sub (hlim hs)).div_const (s - x)).congr fun n => ?_⟩
    rw [key n hs, div_eq_iff (sub_ne_zero.2 hs1.ne')]
    ring
  have hF {s : ℝ} (hs : s ∈ Ioo a b) : F s = F x + (s - x) * p + (s * (∫ t in x..s, U t) - ∫ t in x..s, t * U t) := by
    have h3 := tendsto_nhds_unique ((hlim hs).congr fun n => key n hs) (((hf s hs).sub (hf x hx)).sub (hp.const_mul (s - x)))
    have hc := hU.mono (hsub hs)
    have h4 : ∫ t in x..s, (s - t) * U t = s * (∫ t in x..s, U t) - ∫ t in x..s, t * U t := by
      have hi : IntervalIntegrable (fun t => t * U t) volume x s := (continuousOn_id.mul hc).intervalIntegrable
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hc.intervalIntegrable.const_mul s) hi]
      exact intervalIntegral.integral_congr fun t _ => sub_mul _ _ _
    linarith
  -- the fundamental theorem of calculus
  have hFTC {V : ℝ → ℝ} (hV : ContinuousOn V (Ioo a b)) {s : ℝ} (hs : s ∈ Ioo a b) : HasDerivAt (fun r => ∫ t in x..r, V t) (V s) s :=
    intervalIntegral.integral_hasDerivAt_right (hV.mono (hsub hs)).intervalIntegrable
      (hV.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hV.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hD1 {s : ℝ} (hs : s ∈ Ioo a b) : HasDerivAt F (p + ∫ t in x..s, U t) s := by
    have h3 := (((hasDerivAt_id s).sub_const x).mul_const p).const_add (F x)
    have h4 := ((hasDerivAt_id s).mul (hFTC hU hs)).sub (hFTC (continuousOn_id.mul hU) hs)
    have h5 := (h3.add h4).congr_of_eventuallyEq (f₁ := F) (by filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hF hr)
    convert h5 using 1
    simp only [id, Pi.mul_apply]
    ring
  have hD2 {s : ℝ} (hs : s ∈ Ioo a b) : HasDerivAt (deriv F) (U s) s :=
    ((hFTC hU hs).const_add p).congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (hD1 hr).deriv)
  refine ⟨?_, ?_⟩
  · have h3 : ContDiffOn ℝ (1 + 1) F (Ioo a b) := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2 ⟨fun s hs => (hD1 hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [← zero_add (1 : WithTop ℕ∞)]
      refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2 ⟨fun s hs => (hD2 hs).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
      exact hU.congr fun s hs => (hD2 hs).deriv
    have h4 := h3.contDiffAt (isOpen_Ioo.mem_nhds hx)
    rwa [one_add_one_eq_two] at h4
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hD2 hx).deriv

end Phi44Eps.Proofs.PressureSecond
