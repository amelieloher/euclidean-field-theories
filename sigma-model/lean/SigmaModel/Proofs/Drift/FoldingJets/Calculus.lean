module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Time jets of localized series

Paper L2430–L2439. Uniform summable bounds on derivatives permit
the time coefficients to pass through the sums over lifts.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.DriftFoldingJets

theorem hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {n j : ℕ} {u : ℝ}
    (hf : ContDiffAt ℝ n f u) (hj : j < n) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f u) u := by
  rw [iteratedDeriv_succ]
  have hd := hf.differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  have he : iteratedDeriv j f =
      fun v => iteratedFDeriv ℝ j f v (fun _ => 1) :=
    funext fun v => iteratedDeriv_eq_iteratedFDeriv
  exact (he ▸ hd.continuousMultilinear_apply_const (fun _ => 1)).hasDerivAt

/-- Uniform absolute bounds on time derivatives justify summing every jet. -/
theorem iteratedDeriv_tsum_on {ι : Type*} {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) (f : ι → ℝ → ℝ) (k : ℕ) (b : ι → ℝ)
    (hb : Summable b)
    (hf : ∀ i u, u ∈ s → ContDiffAt ℝ k (f i) u)
    (hbound : ∀ i j, j ≤ k → ∀ u ∈ s, ‖iteratedDeriv j (f i) u‖ ≤ b i) :
    ContDiffOn ℝ k (fun u => ∑' i, f i u) s ∧
      ∀ j ≤ k, ∀ u ∈ s,
        iteratedDeriv j (fun v => ∑' i, f i v) u = ∑' i, iteratedDeriv j (f i) u := by
  let G (j : ℕ) (u : ℝ) := ∑' i, iteratedDeriv j (f i) u
  have hcont (j : ℕ) (hj : j ≤ k) : ContinuousOn (G j) s := by
    apply (tendstoUniformlyOn_tsum hb (fun i u hu => hbound i j hj u hu)).continuousOn
    apply Eventually.frequently
    filter_upwards [] with a
    exact continuousOn_finsetSum _ fun i _ u hu => by
      have he : iteratedDeriv j (f i) =
          fun v => iteratedFDeriv ℝ j (f i) v (fun _ => 1) :=
        funext fun v => iteratedDeriv_eq_iteratedFDeriv
      rw [he]
      exact ((continuous_eval_const (fun _ : Fin j => (1 : ℝ))).continuousAt.comp
        ((hf i u hu).continuousAt_iteratedFDeriv (by exact_mod_cast hj))).continuousWithinAt
  have hder (j : ℕ) (hj : j < k) (u : ℝ) (hu : u ∈ s) :
      HasDerivAt (G j) (G (j + 1) u) u := by
    exact hasDerivAt_tsum_of_isPreconnected hb hs hconn
      (fun i v hv => hasDerivAt_iteratedDeriv_of_contDiffAt (hf i v hv) hj)
      (fun i v hv => hbound i (j+1) hj v hv) hu
      (hb.of_norm_bounded fun i => hbound i j hj.le u hu) hu
  have hiter (j : ℕ) (hj : j ≤ k) : EqOn (iteratedDeriv j (G 0)) (G j) s := by
    induction j with
    | zero => exact fun u _ => rfl
    | succ j ih =>
      intro u hu
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv j (G 0) =ᶠ[𝓝 u] G j :=
        eventually_of_mem (hs.mem_nhds hu) (fun v hv => ih (by omega) hv)
      exact ((hder j hj u hu).congr_of_eventuallyEq he).deriv
  have hcd (n j : ℕ) (hj : j + n ≤ k) : ContDiffOn ℝ n (G j) s := by
    induction n generalizing j with
    | zero => exact contDiffOn_zero.mpr (hcont j (by omega))
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs.uniqueDiffOn]
      have hj' : j < k := by omega
      refine ⟨fun u hu => (hder j hj' u hu).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      apply (ih (j + 1) (by omega)).congr
      intro u hu
      exact ((hder j hj' u hu).hasDerivWithinAt).derivWithin (hs.uniqueDiffWithinAt hu)
  exact ⟨hcd k 0 (by omega), hiter⟩

private theorem taylor_two_error (f : ℝ → ℝ) {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hf : ∀ u ∈ Icc 0 t, ContDiffAt ℝ 3 f u)
    (hb : ∀ u ∈ Icc 0 t, |iteratedDeriv 3 f u| ≤ B) :
    |f t - (f 0 + t * iteratedDeriv 1 f 0 + t^2 / 2 * iteratedDeriv 2 f 0)| ≤
      B * t^3 := by
  have hU := uniqueDiffOn_Icc ht
  have hs : ContDiffOn ℝ 3 f (Icc 0 t) := fun u hu => (hf u hu).contDiffWithinAt
  have hD (u : ℝ) (hu : u ∈ Icc 0 t) :
      ‖iteratedDerivWithin 3 f (Icc 0 t) u‖ ≤ B := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hf u hu) hu, Real.norm_eq_abs]
    exact hb u hu
  have he (j : ℕ) (hj : j ≤ 2) :
      iteratedDerivWithin j f (Icc 0 t) 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hU
      ((hf 0 ⟨le_rfl, ht.le⟩).of_le (by exact_mod_cast (hj.trans (by decide : 2 ≤ 3))))
      ⟨le_rfl, ht.le⟩
  have h := taylor_mean_remainder_bound (n := 2) ht.le hs ⟨ht.le, le_rfl⟩ hD
  rw [taylor_within_apply, Real.norm_eq_abs] at h
  norm_num [Finset.sum_range_succ, he 0 (by decide), he 1 (by decide),
    he 2 (by decide), Nat.factorial, smul_eq_mul] at h
  calc
    _ ≤ B * t^3 / 2 := by
      rw [iteratedDeriv_one]
      convert h using 1; congr 1; ring
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

/-- Small function values on an interval bound its first two jets using a third derivative. -/
theorem jets_le_of_small_values (f : ℝ → ℝ) {t B ε : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ u ∈ Icc 0 (2*t), ContDiffAt ℝ 3 f u)
    (hb : ∀ u ∈ Icc 0 (2*t), |iteratedDeriv 3 f u| ≤ B)
    (hv : ∀ u ∈ Icc 0 (2*t), |f u| ≤ ε) :
    ∀ j ≤ 2, |iteratedDeriv j f 0| ≤ 8 * ε / t^2 + 20 * B * t := by
  have h₁ := taylor_two_error f ht hB
    (fun u hu => hf u ⟨hu.1, by linarith [hu.2]⟩)
    (fun u hu => hb u ⟨hu.1, by linarith [hu.2]⟩)
  have h₂ := taylor_two_error f (show 0 < 2*t by positivity) hB hf hb
  have h₀ := hv 0 ⟨le_rfl, by positivity⟩
  have h₃ := hv t ⟨ht.le, by linarith⟩
  have h₄ := hv (2*t) ⟨by positivity, le_rfl⟩
  have hsq : 0 < t^2 := by positivity
  have htsq : t^2 ≤ t := by nlinarith
  have hε' : ε / t ≤ ε / t^2 := div_le_div_of_nonneg_left hε hsq htsq
  have hε'' : ε ≤ ε / t^2 := by
    apply (le_div_iff₀ hsq).mpr
    nlinarith [mul_le_mul_of_nonneg_left htsq hε, mul_le_mul_of_nonneg_left ht₁ hε]
  have hD₂ : |iteratedDeriv 2 f 0| ≤ (4 * ε + 10 * B * t^3) / t^2 := by
    apply (le_div_iff₀ hsq).mpr
    rw [← abs_of_nonneg hsq.le, ← abs_mul, abs_le]
    rw [abs_le] at h₁ h₂ h₀ h₃ h₄
    constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₀.1, h₀.2,
      h₃.1, h₃.2, h₄.1, h₄.2]
  have hD₁ : |iteratedDeriv 1 f 0| ≤ (4 * ε + 6 * B * t^3) / t := by
    apply (le_div_iff₀ ht).mpr
    rw [show |iteratedDeriv 1 f 0| * t = |iteratedDeriv 1 f 0 * t| by
      rw [abs_mul, abs_of_pos ht], abs_le]
    rw [abs_le] at h₁ h₂ h₀ h₃ h₄
    constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₀.1, h₀.2,
      h₃.1, h₃.2, h₄.1, h₄.2]
  rw [show (4 * ε + 10 * B * t^3) / t^2 = 4 * (ε / t^2) + 10 * (B*t)
    by field_simp] at hD₂
  rw [show (4 * ε + 6 * B * t^3) / t = 4 * (ε / t) + 6 * (B*t^2)
    by field_simp] at hD₁
  have hBt := mul_le_mul_of_nonneg_left htsq hB
  have hpos : 0 ≤ ε / t^2 := by positivity
  have hpos' : 0 ≤ B*t := by positivity
  rw [show 8 * ε / t^2 + 20 * B * t = 8 * (ε / t^2) + 20 * (B*t) by ring]
  intro j hj
  interval_cases j
  · change |f 0| ≤ _
    linarith
  · linarith
  · linarith

end SigmaModel.DriftFoldingJets
