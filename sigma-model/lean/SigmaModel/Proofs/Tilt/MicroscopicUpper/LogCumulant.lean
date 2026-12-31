module

public import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Joint cumulants of one bounded complex variable as derivatives of its log transform

Used for `TiltMicroscopicUpper`, P2:L5256–5274: the Taylor coefficients at zero of the
logarithm of `z ↦ ∫ exp (z Y)` are the cumulants of the bounded complex variable `Y`.
-/

public section

open Finset Filter MeasureTheory
open SigmaModel.Bg.Cumulants
open scoped Topology

namespace SigmaModel.TiltMicroscopicUpper

private theorem normalized_cderiv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {x : ℂ} (hx : f x ≠ 0) (k : ℕ) :
    HasDerivAt (fun y => iteratedDeriv k f y / f y)
      (iteratedDeriv (k + 1) f x / f x -
        (iteratedDeriv 1 f x / f x) * (iteratedDeriv k f x / f x)) x := by
  have hc : ContDiff ℂ (k + 1 : ℕ) f := hf.contDiff
  have hd := (hc.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
    x).hasDerivAt
  have hi := (hf x).hasDerivAt
  rw [iteratedDeriv_succ]
  have h := hd.div hi hx
  rw [iteratedDeriv_one]
  convert h using 1
  field_simp

private theorem iteratedDeriv_clog_subsetCumulant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (n : ℕ) (hn : 0 < n) {x : ℂ} (hx : f x ∈ Complex.slitPlane) :
    iteratedDeriv n (fun y => Complex.log (f y)) x =
      subsetCumulant (fun B : Finset ℕ => iteratedDeriv B.card f x / f x) (range n) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    have hx0 : f x ≠ 0 := Complex.slitPlane_ne_zero hx
    cases n with
    | zero =>
      rw [iteratedDeriv_one, range_one, subsetCumulant_singleton]
      rw [((hf x).hasDerivAt.clog hx).deriv, card_singleton, iteratedDeriv_one]
    | succ n =>
      let M (y : ℂ) (B : Finset ℕ) := iteratedDeriv B.card f y / f y
      let s := range (n + 1)
      have ha : n + 1 ∉ s := by simp [s]
      have hs : s.Nonempty := by simp [s]
      have hd (B : Finset ℕ) (hB : B ⊆ s) :
          HasDerivAt (fun y => M y B)
            (M x (insert (n + 1) B) - M x {n + 1} * M x B) x := by
        have hne : n + 1 ∉ B := fun h => ha (hB h)
        simpa [M, card_insert_of_notMem hne] using normalized_cderiv hf hx0 B.card
      have h := hasDerivAt_partitionSum ha hs (fun B _ => rfl) hd
      change HasDerivAt (fun y => subsetCumulant (M y) s)
        (subsetCumulant (M x) (insert (n + 1) s)) x at h
      have hnear : ∀ᶠ y in 𝓝 x, f y ∈ Complex.slitPlane :=
        hf.continuous.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hx)
      have he : (iteratedDeriv (n + 1) (fun y => Complex.log (f y))) =ᶠ[𝓝 x]
          (fun y => subsetCumulant (M y) s) := by
        filter_upwards [hnear] with y hy
        exact ih (by omega) hy
      rw [iteratedDeriv_succ, (h.congr_of_eventuallyEq he).deriv]
      rw [show insert (n + 1) s = range (n + 1 + 1) by
        ext i
        simp [s]
        omega]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Differentiation under the integral for a weighted transform of a bounded complex
variable. -/
theorem hasDerivAt_weighted_transform {Y g : Ω → ℂ} (hY : Measurable Y) (hg : Measurable g)
    {M B : ℝ} (hM : ∀ ω, ‖Y ω‖ ≤ M) (hB : ∀ ω, ‖g ω‖ ≤ B) (z : ℂ) :
    HasDerivAt (fun z => ∫ ω, g ω * Complex.exp (z * Y ω) ∂μ)
      (∫ ω, g ω * Y ω * Complex.exp (z * Y ω) ∂μ) z := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (Classical.arbitrary Ω))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary Ω))
  have hexp (w : ℂ) (ω : Ω) : ‖Complex.exp (w * Y ω)‖ ≤ Real.exp (‖w‖ * M) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM ω) (norm_nonneg _)
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun ω => g ω * Complex.exp (w * Y ω)) μ :=
    (hg.mul (hY.const_mul w).cexp).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z ω => g ω * Complex.exp (z * Y ω))
    (F' := fun z ω => g ω * Y ω * Complex.exp (z * Y ω))
    (bound := fun _ => B * M * Real.exp ((‖z‖ + 1) * M))
    (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall hmeas)
    (Integrable.of_bound (hmeas z) (B * Real.exp (‖z‖ * M)) (Eventually.of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul (hB ω) (hexp z ω) (norm_nonneg _) hB0))
    ((hg.mul hY).mul (hY.const_mul z).cexp).aestronglyMeasurable
    (Eventually.of_forall fun ω w hw => ?_) (integrable_const _)
    (Eventually.of_forall fun ω w _ => ?_)).2
  · rw [norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul (hB ω) (hM ω) (norm_nonneg _) hB0)
      ((hexp w ω).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hM0)))
      (norm_nonneg _) (mul_nonneg hB0 hM0)
    have h1 : ‖w - z‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h2 := norm_le_norm_add_norm_sub' w z
    linarith
  · have h := (((hasDerivAt_id w).mul_const (Y ω)).cexp).const_mul (g ω)
    simp only [id_eq, one_mul] at h
    convert h using 1
    ring

private theorem hasDerivAt_transform {Y : Ω → ℂ} (hY : Measurable Y) {M : ℝ}
    (hM : ∀ ω, ‖Y ω‖ ≤ M) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun z => ∫ ω, Y ω ^ k * Complex.exp (z * Y ω) ∂μ)
      (∫ ω, Y ω ^ (k + 1) * Complex.exp (z * Y ω) ∂μ) z := by
  have h := hasDerivAt_weighted_transform μ hY (hY.pow_const k) hM (B := M ^ k)
    (fun ω => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM ω) k) z
  simpa only [← pow_succ] using h

/-- The derivatives at zero of `log ∫ exp (z Y)` are the cumulants of the bounded complex
variable `Y`, and the transform is entire. -/
theorem iteratedDeriv_log_transform {Y : Ω → ℂ} (hY : Measurable Y) {M : ℝ}
    (hM : ∀ ω, ‖Y ω‖ ≤ M) (k : ℕ) (hk : 0 < k) :
    iteratedDeriv k (fun z => Complex.log (∫ ω, Complex.exp (z * Y ω) ∂μ)) 0 =
      Bg.jointCumulant μ (fun _ : Fin k => Y) := by
  set H : ℂ → ℂ := fun z => ∫ ω, Complex.exp (z * Y ω) ∂μ with hH
  have hder (j : ℕ) :
      iteratedDeriv j H = fun z => ∫ ω, Y ω ^ j * Complex.exp (z * Y ω) ∂μ := by
    induction j with
    | zero => simp [hH]
    | succ j ih =>
      funext z
      rw [iteratedDeriv_succ, ih]
      exact (hasDerivAt_transform μ hY hM j z).deriv
  have hdiff : Differentiable ℂ H := by
    intro z
    have h := (hasDerivAt_transform μ hY hM 0 z).differentiableAt
    simpa only [pow_zero, one_mul] using h
  have h0 : H 0 = 1 := by simp [hH]
  rw [iteratedDeriv_clog_subsetCumulant hdiff k hk
    (by rw [h0]; exact Complex.one_mem_slitPlane)]
  have he : (univ : Finset (Fin k)).map Fin.valEmbedding = range k := by
    ext i
    simp only [Finset.mem_map, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
  rw [← he, subsetCumulant_map]
  change _ = subsetCumulant (fun b : Finset (Fin k) => ∫ ω, ∏ _i ∈ b, Y ω ∂μ) univ
  congr 1
  funext B
  rw [h0, div_one, card_map, hder]
  simp [prod_const]

end SigmaModel.TiltMicroscopicUpper
