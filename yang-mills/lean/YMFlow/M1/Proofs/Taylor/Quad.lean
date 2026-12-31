module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Taylor.Taylor03

/-!
# Taylor estimates for sums of squares (for Statement 6.5)

`taylor_two`: the Taylor formula of order one with remainder, for a function of one real variable.
`sq_first`, `sq_second`: if `φ_j` (`j` in a finite set) are `C²` on a ball, vanish at `0`, have first and
second derivatives bounded by `M₁`, `M₂`, then the first derivative of `Σ φ_j² - Σ (Dφ_j(0) ·)²` at `v` is at most
`C|v|²`, the second one at most `C|v|`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

/-- Taylor's formula to first order. -/
theorem taylor_two {χ χ1 χ2 : ℝ → ℝ} {M : ℝ} (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt χ (χ1 t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt χ1 (χ2 t) t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |χ2 t| ≤ M) : |χ 1 - χ 0 - χ1 0| ≤ M := by
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Set.left_mem_Icc.2 zero_le_one))
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖χ1 t - χ1 0‖ ≤ M := by
    intro t ht
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := χ1) (f' := χ2) (C := M)
      (fun x hx => (h2 x hx).hasDerivWithinAt) (fun x hx => by simpa using hM x hx)
      (Set.left_mem_Icc.2 zero_le_one) ht
    have ht' : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    calc ‖χ1 t - χ1 0‖ ≤ M * ‖t - 0‖ := this
      _ ≤ M := by nlinarith [norm_nonneg (t - 0)]
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => χ t - id t * χ1 0) (f' := fun t => χ1 t - χ1 0) (C := M)
    (fun x hx => (((h1 x hx).sub ((hasDerivAt_id x).mul_const (χ1 0))).congr_deriv
      (by ring)).hasDerivWithinAt) hb (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  simp only [id, one_mul, zero_mul, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at h
  have e : χ 1 - χ1 0 - χ 0 = χ 1 - χ 0 - χ1 0 := by ring
  rwa [e] at h

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The bounds on the first two derivatives of `φ` on the closed ball of radius `R`. -/
def Bounded2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (φ : W → ℝ) (R M1 M2 : ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ φ x‖ ≤ M1 ∧ ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M2

/-- The basic estimates for one function. -/
theorem phi_bounds (φ : W → ℝ) {R M1 M2 : ℝ}
    (hd : ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 φ x) (h0 : φ 0 = 0)
    (hM1 : ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ φ x‖ ≤ M1)
    (hM2 : ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M2)
    {v : W} (hv : ‖v‖ ≤ R) :
    |φ v| ≤ M1 * ‖v‖ ∧ ‖fderiv ℝ φ v - fderiv ℝ φ 0‖ ≤ M2 * ‖v‖ ∧
      |φ v - fderiv ℝ φ 0 v| ≤ M2 * ‖v‖ ^ 2 := by
  have hdiff : ∀ x ∈ Metric.closedBall (0 : W) R, DifferentiableAt ℝ φ x := fun x hx =>
    (hd x hx).differentiableAt (by norm_num)
  have hdiff2 : ∀ x ∈ Metric.closedBall (0 : W) R, DifferentiableAt ℝ (fderiv ℝ φ) x := fun x hx =>
    ((hd x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsub : Metric.closedBall (0 : W) ‖v‖ ⊆ Metric.closedBall (0 : W) R := fun x hx =>
    Metric.closedBall_subset_closedBall hv hx
  have hconv : Convex ℝ (Metric.closedBall (0 : W) ‖v‖) := convex_closedBall _ _
  have hv0 : (0 : W) ∈ Metric.closedBall (0 : W) ‖v‖ := Metric.mem_closedBall_self (norm_nonneg v)
  have hvv : v ∈ Metric.closedBall (0 : W) ‖v‖ := by simp
  have hb : ‖fderiv ℝ φ v - fderiv ℝ φ 0‖ ≤ M2 * ‖v‖ := by
    have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ φ)
      (f' := fderiv ℝ (fderiv ℝ φ)) (C := M2)
      (fun x hx => (hdiff2 x (hsub hx)).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hM2 x (hsub hx)) hv0 hvv
    simpa using this
  have hM2nn : 0 ≤ M2 := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hM2 0 (by simpa using (norm_nonneg v).trans hv))
  refine ⟨?_, hb, ?_⟩
  · have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := φ) (f' := fderiv ℝ φ) (C := M1)
      (fun x hx => (hdiff x (hsub hx)).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hM1 x (hsub hx)) hv0 hvv
    simpa [h0] using this
  · have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => φ x - fderiv ℝ φ 0 x) (f' := fun x => fderiv ℝ φ x - fderiv ℝ φ 0)
      (C := M2 * ‖v‖)
      (fun x hx => ((hdiff x (hsub hx)).hasFDerivAt.sub (fderiv ℝ φ 0).hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => by
        have hx' : ‖x‖ ≤ ‖v‖ := by simpa using hx
        have := (hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ φ)
          (f' := fderiv ℝ (fderiv ℝ φ)) (C := M2)
          (fun y hy => (hdiff2 y (hsub hy)).hasFDerivAt.hasFDerivWithinAt)
          (fun y hy => hM2 y (hsub hy)) hv0 hx)
        simp only [sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left hx' hM2nn)) hv0 hvv
    simpa [h0, sq, mul_assoc] using this

theorem sq_diff {f : W → ℝ} {x : W} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => f y ^ 2) x := by
  have h2 : (fun y => f y ^ 2) = f * f := by
    funext y; simp [sq]
  rw [h2]
  exact (hf.hasFDerivAt.mul hf.hasFDerivAt).differentiableAt

theorem clm_sq_grad (L : W →L[ℝ] ℝ) (v u : W) :
    fderiv ℝ (fun y => (L y) ^ 2) v u = 2 * L v * L u := by
  rw [Lib.Misc.sq_grad L.differentiableAt]; simp

theorem clm_sq_hess (L : W →L[ℝ] ℝ) (v u u' : W) :
    fderiv ℝ (fderiv ℝ (fun y => (L y) ^ 2)) v u' u = 2 * (L u' * L u) := by
  rw [Lib.Misc.sq_hess L.contDiff.contDiffAt]
  have : fderiv ℝ (fderiv ℝ (L : W → ℝ)) v = 0 := by
    have : fderiv ℝ (L : W → ℝ) = fun _ => L := funext fun x => L.fderiv
    rw [this]; simp
  simp [this]

/-- The first derivative of one summand `φ² - (Dφ(0))²`. -/
theorem term_first (φ : W → ℝ) {R M1 M2 : ℝ}
    (hd : ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 φ x) (h0 : φ 0 = 0)
    (hM1 : ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ φ x‖ ≤ M1)
    (hM2 : ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M2)
    {v : W} (hv : ‖v‖ ≤ R) {u : W} (hu : ‖u‖ ≤ 1) :
    |fderiv ℝ (fun y => φ y ^ 2 - (fderiv ℝ φ 0 y) ^ 2) v u| ≤ 4 * M1 * M2 * ‖v‖ ^ 2 := by
  obtain ⟨b1, b2, b3⟩ := phi_bounds φ hd h0 hM1 hM2 hv
  have hvB : v ∈ Metric.closedBall (0 : W) R := by simpa using hv
  have h0B : (0 : W) ∈ Metric.closedBall (0 : W) R := by
    simpa using (norm_nonneg v).trans hv
  have hdv := (hd v hvB).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun y => φ y ^ 2 - (fderiv ℝ φ 0 y) ^ 2) v u =
      2 * φ v * fderiv ℝ φ v u - 2 * fderiv ℝ φ 0 v * fderiv ℝ φ 0 u := by
    rw [fderiv_fun_sub (sq_diff hdv) (sq_diff (fderiv ℝ φ 0).differentiableAt)]
    simp only [sub_apply]
    rw [Lib.Misc.sq_grad hdv, clm_sq_grad]
  rw [e]
  have hM1' : ‖fderiv ℝ φ v‖ ≤ M1 := hM1 v hvB
  have hL : ‖fderiv ℝ φ 0‖ ≤ M1 := hM1 0 h0B
  have hDu : |fderiv ℝ φ v u| ≤ M1 := by
    have := (fderiv ℝ φ v).le_opNorm u
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (fderiv ℝ φ v), norm_nonneg u]
  have hdiffu : |fderiv ℝ φ v u - fderiv ℝ φ 0 u| ≤ M2 * ‖v‖ := by
    have := (fderiv ℝ φ v - fderiv ℝ φ 0).le_opNorm u
    rw [Real.norm_eq_abs] at this
    simp only [sub_apply] at this
    nlinarith [norm_nonneg (fderiv ℝ φ v - fderiv ℝ φ 0), norm_nonneg u]
  have hLv : |fderiv ℝ φ 0 v| ≤ M1 * ‖v‖ := by
    have := (fderiv ℝ φ 0).le_opNorm v
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg v]
  have hM1nn : 0 ≤ M1 := (norm_nonneg _).trans hL
  have hM2nn : 0 ≤ M2 := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hM2 0 h0B)
  have key : 2 * φ v * fderiv ℝ φ v u - 2 * fderiv ℝ φ 0 v * fderiv ℝ φ 0 u =
      2 * ((φ v - fderiv ℝ φ 0 v) * fderiv ℝ φ v u +
        fderiv ℝ φ 0 v * (fderiv ℝ φ v u - fderiv ℝ φ 0 u)) := by ring
  rw [key, abs_mul, abs_two]
  have t1 : |(φ v - fderiv ℝ φ 0 v) * fderiv ℝ φ v u| ≤ M2 * ‖v‖ ^ 2 * M1 := by
    rw [abs_mul]; exact mul_le_mul b3 hDu (abs_nonneg _) (by positivity)
  have t2 : |fderiv ℝ φ 0 v * (fderiv ℝ φ v u - fderiv ℝ φ 0 u)| ≤ M1 * ‖v‖ * (M2 * ‖v‖) := by
    rw [abs_mul]; exact mul_le_mul hLv hdiffu (abs_nonneg _) (by positivity)
  have := abs_add_le ((φ v - fderiv ℝ φ 0 v) * fderiv ℝ φ v u)
    (fderiv ℝ φ 0 v * (fderiv ℝ φ v u - fderiv ℝ φ 0 u))
  nlinarith [mul_nonneg hM1nn hM2nn, sq_nonneg ‖v‖]

/-- The second derivative of one summand `φ² - (Dφ(0))²`. -/
theorem term_second (φ : W → ℝ) {R M1 M2 : ℝ}
    (hd : ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 φ x) (h0 : φ 0 = 0)
    (hM1 : ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ φ x‖ ≤ M1)
    (hM2 : ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M2)
    {v : W} (hv : ‖v‖ ≤ R) {u u' : W} (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (fun y => φ y ^ 2 - (fderiv ℝ φ 0 y) ^ 2)) v u' u| ≤
      6 * M1 * M2 * ‖v‖ := by
  obtain ⟨b1, b2, b3⟩ := phi_bounds φ hd h0 hM1 hM2 hv
  have hvB : v ∈ Metric.closedBall (0 : W) R := by simpa using hv
  have h0B : (0 : W) ∈ Metric.closedBall (0 : W) R := by
    simpa using (norm_nonneg v).trans hv
  have hdv := hd v hvB
  have hA : ContDiffAt ℝ 2 (fun y => φ y ^ 2) v := hdv.pow 2
  have hB : ContDiffAt ℝ 2 (fun y => (fderiv ℝ φ 0 y) ^ 2) v :=
    (fderiv ℝ φ 0).contDiff.contDiffAt.pow 2
  have hsub : iteratedFDeriv ℝ 2 (fun y => φ y ^ 2 - (fderiv ℝ φ 0 y) ^ 2) v =
      iteratedFDeriv ℝ 2 (fun y => φ y ^ 2) v - iteratedFDeriv ℝ 2 (fun y => (fderiv ℝ φ 0 y) ^ 2) v :=
    fun_iteratedFDeriv_sub_apply hA hB
  have e : fderiv ℝ (fderiv ℝ (fun y => φ y ^ 2 - (fderiv ℝ φ 0 y) ^ 2)) v u' u =
      2 * (fderiv ℝ φ v u' * fderiv ℝ φ v u + φ v * fderiv ℝ (fderiv ℝ φ) v u' u) -
        2 * (fderiv ℝ φ 0 u' * fderiv ℝ φ 0 u) := by
    rw [Lib.Taylor.hess_eq_iter, hsub, sub_apply, ← Lib.Taylor.hess_eq_iter, ← Lib.Taylor.hess_eq_iter,
      Lib.Misc.sq_hess hdv, clm_sq_hess]
  rw [e]
  have hL : ‖fderiv ℝ φ 0‖ ≤ M1 := hM1 0 h0B
  have hM1nn : 0 ≤ M1 := (norm_nonneg _).trans hL
  have hM2nn : 0 ≤ M2 := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hM2 0 h0B)
  have hDu : ∀ w : W, ‖w‖ ≤ 1 → |fderiv ℝ φ v w| ≤ M1 := by
    intro w hw
    have := (fderiv ℝ φ v).le_opNorm w
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (fderiv ℝ φ v), norm_nonneg w, hM1 v hvB]
  have hdiffu : ∀ w : W, ‖w‖ ≤ 1 → |fderiv ℝ φ v w - fderiv ℝ φ 0 w| ≤ M2 * ‖v‖ := by
    intro w hw
    have := (fderiv ℝ φ v - fderiv ℝ φ 0).le_opNorm w
    rw [Real.norm_eq_abs] at this
    simp only [sub_apply] at this
    nlinarith [norm_nonneg (fderiv ℝ φ v - fderiv ℝ φ 0), norm_nonneg w]
  have hLu : ∀ w : W, ‖w‖ ≤ 1 → |fderiv ℝ φ 0 w| ≤ M1 := by
    intro w hw
    have := (fderiv ℝ φ 0).le_opNorm w
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg w, norm_nonneg (fderiv ℝ φ 0)]
  have hD2 : |fderiv ℝ (fderiv ℝ φ) v u' u| ≤ M2 := by
    have h1 := (fderiv ℝ (fderiv ℝ φ) v).le_opNorm u'
    have h2 := (fderiv ℝ (fderiv ℝ φ) v u').le_opNorm u
    rw [Real.norm_eq_abs] at h2
    have h3 := hM2 v hvB
    nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ φ) v), norm_nonneg u, norm_nonneg u',
      norm_nonneg (fderiv ℝ (fderiv ℝ φ) v u'), mul_nonneg (norm_nonneg u) (norm_nonneg u')]
  have key : 2 * (fderiv ℝ φ v u' * fderiv ℝ φ v u + φ v * fderiv ℝ (fderiv ℝ φ) v u' u) -
        2 * (fderiv ℝ φ 0 u' * fderiv ℝ φ 0 u) =
      2 * ((fderiv ℝ φ v u' - fderiv ℝ φ 0 u') * fderiv ℝ φ v u +
        fderiv ℝ φ 0 u' * (fderiv ℝ φ v u - fderiv ℝ φ 0 u) +
        φ v * fderiv ℝ (fderiv ℝ φ) v u' u) := by ring
  rw [key, abs_mul, abs_two]
  have t1 : |(fderiv ℝ φ v u' - fderiv ℝ φ 0 u') * fderiv ℝ φ v u| ≤ M2 * ‖v‖ * M1 := by
    rw [abs_mul]; exact mul_le_mul (hdiffu u' hu') (hDu u hu) (abs_nonneg _) (by positivity)
  have t2 : |fderiv ℝ φ 0 u' * (fderiv ℝ φ v u - fderiv ℝ φ 0 u)| ≤ M1 * (M2 * ‖v‖) := by
    rw [abs_mul]; exact mul_le_mul (hLu u' hu') (hdiffu u hu) (abs_nonneg _) hM1nn
  have t3 : |φ v * fderiv ℝ (fderiv ℝ φ) v u' u| ≤ M1 * ‖v‖ * M2 := by
    rw [abs_mul]; exact mul_le_mul b1 hD2 (abs_nonneg _) (by positivity)
  have h12 := abs_add_le ((fderiv ℝ φ v u' - fderiv ℝ φ 0 u') * fderiv ℝ φ v u +
    fderiv ℝ φ 0 u' * (fderiv ℝ φ v u - fderiv ℝ φ 0 u)) (φ v * fderiv ℝ (fderiv ℝ φ) v u' u)
  have h11 := abs_add_le ((fderiv ℝ φ v u' - fderiv ℝ φ 0 u') * fderiv ℝ φ v u)
    (fderiv ℝ φ 0 u' * (fderiv ℝ φ v u - fderiv ℝ φ 0 u))
  nlinarith [mul_nonneg hM1nn hM2nn, norm_nonneg v]

/-- `φ_j² - (Dφ_j(0))²` summed over `j`. -/
def sqDiff {ι : Type*} [Fintype ι] (φ : ι → W → ℝ) (y : W) : ℝ :=
  ∑ j, (φ j y ^ 2 - (fderiv ℝ (φ j) 0 y) ^ 2)

theorem sqDiff_first {ι : Type*} [Fintype ι] (φ : ι → W → ℝ) {R M1 M2 : ℝ}
    (hd : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 (φ j) x) (h0 : ∀ j, φ j 0 = 0)
    (hM1 : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (φ j) x‖ ≤ M1)
    (hM2 : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (fderiv ℝ (φ j)) x‖ ≤ M2)
    {v : W} (hv : ‖v‖ ≤ R) {u : W} (hu : ‖u‖ ≤ 1) :
    |fderiv ℝ (sqDiff φ) v u| ≤ Fintype.card ι * (4 * M1 * M2 * ‖v‖ ^ 2) := by
  have hvB : v ∈ Metric.closedBall (0 : W) R := by simpa using hv
  have hdiff : ∀ j ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun y => φ j y ^ 2 - (fderiv ℝ (φ j) 0 y) ^ 2) v := by
    intro j _
    exact sq_diff ((hd j v hvB).differentiableAt (by norm_num)) |>.sub
      (sq_diff (fderiv ℝ (φ j) 0).differentiableAt)
  have e : fderiv ℝ (sqDiff φ) v = ∑ j, fderiv ℝ (fun y => φ j y ^ 2 - (fderiv ℝ (φ j) 0 y) ^ 2) v :=
    fderiv_fun_sum hdiff
  rw [e, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |fderiv ℝ (fun y => φ j y ^ 2 - (fderiv ℝ (φ j) 0 y) ^ 2) v u|
      ≤ ∑ _j : ι, 4 * M1 * M2 * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => term_first (φ j) (hd j) (h0 j) (hM1 j) (hM2 j) hv hu
    _ = Fintype.card ι * (4 * M1 * M2 * ‖v‖ ^ 2) := by simp

theorem sqDiff_second {ι : Type*} [Fintype ι] (φ : ι → W → ℝ) {R M1 M2 : ℝ}
    (hd : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 (φ j) x) (h0 : ∀ j, φ j 0 = 0)
    (hM1 : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (φ j) x‖ ≤ M1)
    (hM2 : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ‖fderiv ℝ (fderiv ℝ (φ j)) x‖ ≤ M2)
    {v : W} (hv : ‖v‖ ≤ R) {u u' : W} (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (sqDiff φ)) v u' u| ≤ Fintype.card ι * (6 * M1 * M2 * ‖v‖) := by
  have hvB : v ∈ Metric.closedBall (0 : W) R := by simpa using hv
  have hcd : ∀ j ∈ (Finset.univ : Finset ι),
      ContDiffAt ℝ 2 (fun y => φ j y ^ 2 - (fderiv ℝ (φ j) 0 y) ^ 2) v := by
    intro j _
    exact ((hd j v hvB).pow 2).sub ((fderiv ℝ (φ j) 0).contDiff.contDiffAt.pow 2)
  rw [Lib.Taylor.hess_eq_iter]
  have e : iteratedFDeriv ℝ 2 (sqDiff φ) v =
      ∑ j, iteratedFDeriv ℝ 2 (fun y => φ j y ^ 2 - (fderiv ℝ (φ j) 0 y) ^ 2) v :=
    iteratedFDeriv_fun_sum_apply hcd
  rw [e, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |iteratedFDeriv ℝ 2 (fun y => φ j y ^ 2 - (fderiv ℝ (φ j) 0 y) ^ 2) v ![u', u]|
      ≤ ∑ _j : ι, 6 * M1 * M2 * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [← Lib.Taylor.hess_eq_iter]
        exact term_second (φ j) (hd j) (h0 j) (hM1 j) (hM2 j) hv hu hu'
    _ = Fintype.card ι * (6 * M1 * M2 * ‖v‖) := by simp

theorem sqDiff_first' {ι : Type*} [Fintype ι] (φ : ι → W → ℝ) {R M1 M2 : ℝ}
    (hd : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 (φ j) x) (h0 : ∀ j, φ j 0 = 0)
    (hB : ∀ j, Bounded2 (φ j) R M1 M2)
    {v : W} (hv : ‖v‖ ≤ R) {u : W} (hu : ‖u‖ ≤ 1) :
    |fderiv ℝ (sqDiff φ) v u| ≤ Fintype.card ι * (4 * M1 * M2 * ‖v‖ ^ 2) :=
  sqDiff_first φ hd h0 (fun j x hx => (hB j x hx).1) (fun j x hx => (hB j x hx).2) hv hu

theorem sqDiff_second' {ι : Type*} [Fintype ι] (φ : ι → W → ℝ) {R M1 M2 : ℝ}
    (hd : ∀ j, ∀ x ∈ Metric.closedBall (0 : W) R, ContDiffAt ℝ 2 (φ j) x) (h0 : ∀ j, φ j 0 = 0)
    (hB : ∀ j, Bounded2 (φ j) R M1 M2)
    {v : W} (hv : ‖v‖ ≤ R) {u u' : W} (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (sqDiff φ) v ![u', u]| ≤ Fintype.card ι * (6 * M1 * M2 * ‖v‖) := by
  rw [← Lib.Taylor.hess_eq_iter]
  exact sqDiff_second φ hd h0 (fun j x hx => (hB j x hx).1) (fun j x hx => (hB j x hx).2) hv hu hu'

end YMFlow.M1.Taylor
