module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Passage of differentiated paths to the plane

The derivatives in L2341–L2348 can be passed through entrywise limits
using a uniform bound on the next derivative.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.DriftMapOneStepBounds

private theorem abs_deriv_sub_le {s : Set ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hC : ∀ x ∈ s, |deriv f x| ≤ C) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x| ≤ C * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hf
      (by simpa only [Real.norm_eq_abs] using hC) hs hx hy

private theorem abs_slope_sub_le {s : Set ℝ} {f g : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |g y - g x| ≤ C * |y - x|)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    |slope f x y - g x| ≤ C * |y - x| := by
  have hmain (a b : ℝ) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) :
      ∃ u ∈ Ioo a b, u ∈ s ∧ g u = slope f a b := by
    have hsub : Icc a b ⊆ s := (segment_eq_Icc hab.le) ▸ hs.segment_subset ha hb
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g hab
      (fun v hv => (hf v (hsub hv)).continuousAt.continuousWithinAt)
      (fun v hv => hf v (hsub (Ioo_subset_Icc_self hv)))
    exact ⟨u, hu, hsub (Ioo_subset_Icc_self hu), he.trans (slope_def_field _ _ _).symm⟩
  rcases lt_or_gt_of_ne hxy with ht | ht
  · obtain ⟨u, hu, hus, he⟩ := hmain x y hx hy ht
    rw [← he]
    refine (hg x hx u hus).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [abs_of_pos (sub_pos.mpr hu.1), abs_of_pos (sub_pos.mpr ht)]
    exact sub_le_sub_right hu.2.le _
  · obtain ⟨u, hu, hus, he⟩ := hmain y x hy hx ht
    rw [slope_comm, ← he]
    refine (hg x hx u hus).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [abs_of_neg (sub_neg.mpr hu.2), abs_of_neg (sub_neg.mpr ht)]
    linarith [hu.1]


private theorem secant_limit {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {l r : ℝ}
    (h : ∀ x ∈ Ioo l r, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    Tendsto (fun n => slope (f n) x y) atTop (𝓝 (slope F x y)) := by
  simpa only [slope_def_field] using ((h y hy).sub (h x hx)).div_const (y - x)

private theorem cauchy_of_uniform_secants {f g : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {l r C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ x ∈ Ioo l r, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hApprox : ∀ n x, x ∈ Ioo l r → ∀ y, y ∈ Ioo l r → x ≠ y →
      |slope (f n) x y - g n x| ≤ C * |y - x|)
    {x : ℝ} (hx : x ∈ Ioo l r) : CauchySeq (fun n => g n x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  let t := min ((r - x) / 2) (ε / (8 * (C + 1)))
  have ht : 0 < t := lt_min (by linarith [hx.2]) (by positivity)
  let y := x + t
  have hxy : x ≠ y := by dsimp only [y]; linarith
  have hy : y ∈ Ioo l r := by
    constructor
    · dsimp only [y]
      linarith [hx.1]
    · dsimp only [y]
      have htr : t ≤ (r - x) / 2 := min_le_left _ _
      linarith [hx.2]
  have hty : |y - x| = t := by
    rw [show y - x = t by dsimp only [y]; ring, abs_of_pos ht]
  have htC : C * t ≤ ε / 8 := by
    have hden : 0 < 8 * (C + 1) := by positivity
    have hq : t * (8 * (C + 1)) ≤ ε := (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (secant_limit h hx hy).cauchySeq
    (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h₁ := (hApprox m x hx y hy hxy).trans_eq (congrArg (C * ·) hty)
  have h₂ := (hApprox n x hx y hy hxy).trans_eq (congrArg (C * ·) hty)
  have hmid := hN m hm n hn
  rw [Real.dist_eq] at hmid ⊢
  calc
    |g m x - g n x| ≤ |g m x - slope (f m) x y| +
        (|slope (f m) x y - slope (f n) x y| + |slope (f n) x y - g n x|) :=
      (abs_sub_le (g m x) (slope (f m) x y) (g n x)).trans
        (add_le_add le_rfl (abs_sub_le (slope (f m) x y) (slope (f n) x y) (g n x)))
    _ < ε := by
      rw [abs_sub_comm (g m x)]
      linarith

/-- Pointwise limits preserve first derivatives when all secants have the same
linear error bound in the distance from their base point. -/
theorem hasDerivAt_of_uniform_secants {f g : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    {l r C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Ioo l r, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hApprox : ∀ n x, x ∈ Ioo l r → ∀ y, y ∈ Ioo l r → x ≠ y →
      |slope (f n) x y - g n x| ≤ C * |y - x|)
    {x : ℝ} (hx : x ∈ Ioo l r) :
    HasDerivAt F (limUnder atTop (fun n => g n x)) x ∧
      Tendsto (fun n => g n x) atTop (𝓝 (limUnder atTop (fun n => g n x))) := by
  let G := limUnder atTop (fun n => g n x)
  have hg : Tendsto (fun n => g n x) atTop (𝓝 G) :=
    (cauchy_of_uniform_secants hC h hApprox hx).tendsto_limUnder
  refine ⟨hasDerivAt_iff_tendsto_slope.mpr ?_, hg⟩
  have hbound (y : ℝ) (hy : y ∈ Ioo l r) (hxy : x ≠ y) :
      dist (slope F x y) G ≤ C * |y - x| := by
    apply le_of_tendsto ((secant_limit h hx hy).dist hg)
    exact Filter.Eventually.of_forall fun n => by
      simpa only [Real.dist_eq] using hApprox n x hx y hy hxy
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hdist : Tendsto (fun y : ℝ => C * |y - x|) (𝓝[≠] x) (𝓝 0) := by
    have hid : Tendsto (fun y : ℝ => y) (𝓝[≠] x) (𝓝 x) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hc : Tendsto (fun _ : ℝ => C) (𝓝[≠] x) (𝓝 C) := tendsto_const_nhds
    have hx' : Tendsto (fun _ : ℝ => x) (𝓝[≠] x) (𝓝 x) := tendsto_const_nhds
    simpa only [sub_self, abs_zero, mul_zero] using hc.mul ((hid.sub hx').abs)
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] x, y ∈ Ioo l r :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds hx)
  filter_upwards [hn, self_mem_nhdsWithin (s := {x}ᶜ),
    (tendsto_order.1 hdist).2 ε hε] with y hy hne hl
  exact (hbound y hy (Ne.symm hne)).trans_lt hl

/-- If the first two derivatives exist and the second derivatives are uniformly
bounded, first derivatives converge at every interior point of the interval. -/
theorem differentiable_limit_of_second_deriv_bound {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    {l r C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Ioo l r, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hf : ∀ n x, x ∈ Ioo l r → DifferentiableAt ℝ (f n) x)
    (hg : ∀ n x, x ∈ Ioo l r → DifferentiableAt ℝ (deriv (f n)) x)
    (hBound : ∀ n x, x ∈ Ioo l r → |deriv (deriv (f n)) x| ≤ C)
    {x : ℝ} (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ F x ∧ Tendsto (fun n => deriv (f n) x) atTop (𝓝 (deriv F x)) := by
  have ha (n : ℕ) (y z : ℝ) (hy : y ∈ Ioo l r) (hz : z ∈ Ioo l r) (hyz : y ≠ z) :
      |slope (f n) y z - deriv (f n) y| ≤ C * |z - y| :=
    abs_slope_sub_le hC (convex_Ioo l r) (fun x hx => (hf n x hx).hasDerivAt)
      (fun x hx y hy => abs_deriv_sub_le (convex_Ioo l r) (hg n) (hBound n) hx hy) hy hz hyz
  obtain ⟨hD, hLim⟩ := hasDerivAt_of_uniform_secants hC h
    (fun n x hx y hy hxy => ha n x y hx hy hxy) hx
  exact ⟨hD.differentiableAt, hD.deriv.symm ▸ hLim⟩

/-- Three derivatives with a common bound on the last two suffice to pass the
first and second derivatives through pointwise limits. -/
theorem twice_differentiable_limit {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    {l r C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (h : ∀ x ∈ Ioo l r, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hSmooth : ∀ n x, x ∈ Ioo l r → ContDiffAt ℝ 3 (f n) x)
    (h₂ : ∀ n x, x ∈ Ioo l r → |iteratedDeriv 2 (f n) x| ≤ C₂)
    (h₃ : ∀ n x, x ∈ Ioo l r → |iteratedDeriv 3 (f n) x| ≤ C₃)
    {x : ℝ} (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ (deriv F) x ∧
      Tendsto (fun n => deriv (f n) x) atTop (𝓝 (deriv F x)) ∧
      Tendsto (fun n => iteratedDeriv 2 (f n) x) atTop (𝓝 (iteratedDeriv 2 F x)) := by
  have hD₀ (n : ℕ) (y : ℝ) (hy : y ∈ Ioo l r) : DifferentiableAt ℝ (f n) y :=
    (hSmooth n y hy).differentiableAt (by decide)
  have hD (n j : ℕ) (hj : j < 3) (y : ℝ) (hy : y ∈ Ioo l r) :
      DifferentiableAt ℝ (iteratedDeriv j (f n)) y := by
    rw [iteratedDeriv_eq_equiv_comp]
    let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm.toContinuousLinearEquiv
    exact e.toContinuousLinearMap.differentiableAt.comp y
        ((hSmooth n y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast hj))
  have hD₁ (n : ℕ) (y : ℝ) (hy : y ∈ Ioo l r) :
      DifferentiableAt ℝ (deriv (f n)) y := by
    simpa only [iteratedDeriv_one] using hD n 1 (by decide) y hy
  have hD₂ (n : ℕ) (y : ℝ) (hy : y ∈ Ioo l r) :
      DifferentiableAt ℝ (deriv (deriv (f n))) y := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hD n 2 (by decide) y hy
  have hfirst (y : ℝ) (hy : y ∈ Ioo l r) :=
    differentiable_limit_of_second_deriv_bound hC₂ h hD₀ hD₁
      (fun n z hz => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using h₂ n z hz) hy
  have hsecond := differentiable_limit_of_second_deriv_bound hC₃
    (fun z hz => (hfirst z hz).2) hD₁ hD₂
    (fun n z hz => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using h₃ n z hz) hx
  exact ⟨(hfirst x hx).1, hsecond.1, (hfirst x hx).2,
    by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hsecond.2⟩

end SigmaModel.DriftMapOneStepBounds
