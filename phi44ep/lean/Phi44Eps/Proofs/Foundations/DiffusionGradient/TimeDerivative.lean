module

public import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.ReflectedCoupling.Mixture
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith

/-!
# The derivative in the time of a paired average

Let `d/dt ∫ g P_t f dμ = -∫ ⟨B ∂g, B ∂P_t f⟩ dμ` for all `f, g` of class `C¹` with compact support. Then the same holds for functions of
class `C¹` which grow, with their gradients, at most polynomially (`RandomFlow.paired_derivative`). The functions are cut off at the
radius `n`. The derivatives converge uniformly for bounded times, since `‖∂P_t f‖ ≤ L ‖∂f‖` in `L²(μ)` with a constant `L` that depends
only on the bound for the time; so no continuity of `t ↦ ∂P_t f` is needed.

Background for paper `paper/phi44eps.tex`, lines 5747, 6512, 6592, 8136.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology Matrix

namespace Phi44Eps.Proofs.DiffusionGradient

variable {X : Type*} [Fintype X]

/-! ### Cutoffs -/

private theorem exists_cutoffs (X : Type*) [Fintype X] : ∃ (χ : ℕ → (X → ℝ) → ℝ) (D : ℝ), 0 ≤ D ∧ (∀ n, ContDiff ℝ 1 (χ n) ∧ HasCompactSupport (χ n)) ∧
    (∀ n u, |χ n u| ≤ 1) ∧ (∀ n u, ‖fderiv ℝ (χ n) u‖ ≤ D) ∧ ∀ u, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 u] fun _ => 1 := by
  let ψ : ContDiffBump (0 : X → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hψ₁ : ContDiff ℝ 1 (ψ : (X → ℝ) → ℝ) := ψ.contDiff
  obtain ⟨D, hD⟩ := (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hψ₁.continuous_fderiv one_ne_zero)
  refine ⟨fun n u => ψ (r n • u), D, (norm_nonneg _).trans (hD 0), fun n => ⟨hψ₁.comp (contDiff_id.const_smul _), ?_⟩, fun n u => ?_, fun n u => ?_, fun u => ?_⟩
  · exact ψ.hasCompactSupport.comp_smul (hr n).ne'
  · rw [abs_of_nonneg ψ.nonneg]
    exact ψ.le_one
  · rw [fderiv_comp_smul (𝕜 := ℝ) (f := (ψ : (X → ℝ) → ℝ)) (r n), norm_smul, Real.norm_of_nonneg (hr n).le]
    exact (mul_le_mul (hr₁ n) (hD _) (norm_nonneg _) zero_le_one).trans_eq (one_mul D)
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖u‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb : r n • u ∈ Metric.ball (0 : X → ℝ) ψ.rIn := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr n).le]
      change ((n : ℝ) + 1)⁻¹ * ‖u‖ < 1
      rw [← div_eq_inv_mul, div_lt_one₀ (by positivity)]
      exact (hN.trans_le (Nat.cast_le.2 hn)).trans (lt_add_one _)
    exact (ψ.eventuallyEq_one_of_mem_ball hb).comp_tendsto (continuous_const_smul (r n)).continuousAt

variable [DecidableEq X]

/-- A function of class `C¹` with compact support is bounded, with its gradient. -/
theorem isPolyC1_of_compact {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : IsPolyC1 f := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  exact isPolyC1_of_fderiv hf ⟨C, 0, fun φ => by simpa using hC φ⟩ ⟨D, 0, fun φ => by simpa using hD φ⟩

/-- The norm of the gradient in `L²(μ)`. -/
private noncomputable def gradNorm (μ : Measure (X → ℝ)) (f : (X → ℝ) → ℝ) : ℝ := √(∫ u, ‖fderiv ℝ f u‖ ^ 2 ∂μ)

/-- Functions of class `C¹` with polynomial growth are limits of functions with compact support. -/
private theorem exists_approx {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) : ∃ F : ℕ → (X → ℝ) → ℝ, (∀ n, ContDiff ℝ 1 (F n) ∧ HasCompactSupport (F n)) ∧ (∀ n u, |F n u| ≤ |f u|) ∧
      (∀ u, Tendsto (fun n => F n u) atTop (𝓝 (f u))) ∧ Tendsto (fun n => gradNorm μ (F n)) atTop (𝓝 (gradNorm μ f)) ∧
      Tendsto (fun n => gradNorm μ fun u => F n u - f u) atTop (𝓝 0) := by
  obtain ⟨χ, D, hD0, hχc, hχ1, hχD, hχ⟩ := exists_cutoffs X
  let F : ℕ → (X → ℝ) → ℝ := fun n u => χ n u * f u
  have hFc (n : ℕ) : ContDiff ℝ 1 (F n) := (hχc n).1.mul hf.contDiff
  have hev (u : X → ℝ) : ∀ᶠ n in atTop, F n =ᶠ[𝓝 u] f := by
    filter_upwards [hχ u] with n hn
    filter_upwards [hn] with v hv
    simp only [F, hv, one_mul]
  have hdf := hf.contDiff.differentiable one_ne_zero
  -- a bound for the gradients which does not depend on `n`
  let H : (X → ℝ) → ℝ := fun u => 2 * ‖fderiv ℝ f u‖ + D * |f u|
  have hH0 (u : X → ℝ) : 0 ≤ H u := by positivity
  have hH : HasPolyGrowth H := by
    refine growth_mono (growth_add (growth_norm (growth_fderiv hf)) hf.growth) (2 + D) fun u => ?_
    rw [Real.norm_of_nonneg (hH0 u), Real.norm_of_nonneg (by positivity), abs_norm]
    have h1 := mul_nonneg hD0 (norm_nonneg (fderiv ℝ f u))
    have h2 := abs_nonneg (f u)
    simp only [H]
    linarith only [h1, h2]
  have hHc : Continuous H := (continuous_const.mul (hf.contDiff.continuous_fderiv one_ne_zero).norm).add (continuous_const.mul hf.contDiff.continuous.abs)
  have hH2 : Integrable (fun u => H u ^ 2) μ := by
    refine integrable_of_growth hμ ?_ (hHc.pow 2).aestronglyMeasurable
    simpa only [sq] using growth_mul hH hH
  have hFd (n : ℕ) (u : X → ℝ) : ‖fderiv ℝ (F n) u‖ ≤ ‖fderiv ℝ f u‖ + D * |f u| := by
    have h : HasFDerivAt (F n) _ u := (((hχc n).1.differentiable one_ne_zero u).hasFDerivAt).mul (hdf u).hasFDerivAt
    rw [h.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hχ1 n u) (norm_nonneg _)).trans_eq (one_mul _)
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hχD n u) (abs_nonneg _)
  have hbd {a : ℝ} {u : X → ℝ} (ha0 : 0 ≤ a) (ha : a ≤ H u) : ‖a ^ 2‖ ≤ H u ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg a)]
    exact pow_le_pow_left₀ ha0 ha 2
  refine ⟨F, fun n => ⟨hFc n, (hχc n).2.mul_right⟩, fun n u => ?_, fun u => ?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hχ1 n u) (abs_nonneg _)).trans_eq (one_mul _)
  · exact tendsto_const_nhds.congr' ((hev u).mono fun n hn => hn.eq_of_nhds.symm)
  · refine (Real.continuous_sqrt.tendsto _).comp (tendsto_integral_of_dominated_convergence (fun u => H u ^ 2)
      (fun n => ((hFc n).continuous_fderiv one_ne_zero).norm.pow 2 |>.aestronglyMeasurable) hH2 (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_))
    · refine hbd (norm_nonneg _) ((hFd n u).trans ?_)
      simp only [H]
      linarith only [norm_nonneg (fderiv ℝ f u)]
    · exact tendsto_const_nhds.congr' ((hev u).mono fun n hn => by beta_reduce; rw [hn.fderiv_eq])
  · have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n u => ‖fderiv ℝ (fun u => F n u - f u) u‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun u => H u ^ 2)
      (fun n => (((hFc n).sub hf.contDiff).continuous_fderiv one_ne_zero).norm.pow 2 |>.aestronglyMeasurable) hH2 (fun n => ae_of_all _ fun u => ?_)
      (ae_of_all _ fun u => ?_)
    · have h' := (Real.continuous_sqrt.tendsto _).comp h
      rwa [integral_zero, Real.sqrt_zero] at h'
    · refine hbd (norm_nonneg _) ?_
      rw [fderiv_fun_sub ((hFc n).differentiable one_ne_zero u) (hdf u)]
      refine (norm_sub_le _ _).trans ?_
      simp only [H]
      linarith only [hFd n u]
    · refine tendsto_const_nhds.congr' ((hev u).mono fun n hn => ?_)
      beta_reduce
      rw [fderiv_fun_sub ((hFc n).differentiable one_ne_zero u) (hdf u), hn.fderiv_eq, sub_self, norm_zero]
      norm_num

/-! ### The form -/

private theorem exists_form_bound (B : Matrix X X ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ f g : (X → ℝ) → ℝ, ∀ u,
    |(B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient f u)| ≤ c * (‖fderiv ℝ g u‖ * ‖fderiv ℝ f u‖) := by
  let T : (X → ℝ) →L[ℝ] X → ℝ := (Matrix.toLin' B).toContinuousLinearMap
  have hT (v : X → ℝ) : ‖B *ᵥ v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
  refine ⟨(Fintype.card X : ℝ) * (‖T‖ * ‖T‖), by positivity, fun f g u => ?_⟩
  have h1 : |(B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient f u)| ≤ (Fintype.card X : ℝ) * (‖B *ᵥ spinGradient g u‖ * ‖B *ᵥ spinGradient f u‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm (B *ᵥ spinGradient g u) x) (norm_le_pi_norm (B *ᵥ spinGradient f u) x) (abs_nonneg _) (norm_nonneg _)
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_mul_mul_comm]
  exact mul_le_mul ((hT _).trans (mul_le_mul_of_nonneg_left (norm_spinGradient_le g u) (norm_nonneg _)))
    ((hT _).trans (mul_le_mul_of_nonneg_left (norm_spinGradient_le f u) (norm_nonneg _))) (norm_nonneg _) (by positivity)

private theorem continuous_spinGradient {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (spinGradient f) :=
  continuous_pi fun _ => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem integrable_form {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    (B : Matrix X X ℝ) {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hg : IsPolyC1 g) :
    Integrable (fun u => (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient f u)) μ := by
  obtain ⟨c, _, hc⟩ := exists_form_bound B
  refine integrable_of_growth hμ (growth_mono (growth_mul (growth_norm (growth_fderiv hg)) (growth_norm (growth_fderiv hf))) c fun u => ?_) ?_
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg (fderiv ℝ g u)) (norm_nonneg (fderiv ℝ f u)))]
    exact hc f g u
  · exact ((continuous_const.matrix_mulVec (continuous_spinGradient hg.contDiff)).dotProduct
      (continuous_const.matrix_mulVec (continuous_spinGradient hf.contDiff))).aestronglyMeasurable

private theorem abs_form_le {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ)
    {B : Matrix X X ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ f g : (X → ℝ) → ℝ, ∀ u, |(B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient f u)| ≤ c * (‖fderiv ℝ g u‖ * ‖fderiv ℝ f u‖))
    {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hg : IsPolyC1 g) :
    |∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient f u) ∂μ| ≤ c * (gradNorm μ g * gradNorm μ f) := by
  have hi {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hg : IsPolyC1 g) : Integrable (fun u => ‖fderiv ℝ g u‖ * ‖fderiv ℝ f u‖) μ :=
    integrable_of_growth hμ (growth_mul (growth_norm (growth_fderiv hg)) (growth_norm (growth_fderiv hf)))
      ((hg.contDiff.continuous_fderiv one_ne_zero).norm.mul (hf.contDiff.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_form hμ B hf hg).norm ((hi hf hg).const_mul c) (hc f g)).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have h := ReflectedCoupling.integral_mul_sq_le (hi hg hg) (hi hf hg) (hi hf hf)
  simp only [gradNorm, sq] at h ⊢
  rw [← Real.sqrt_mul (integral_nonneg fun u => mul_self_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact h)

/-! ### The derivative -/

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]
  {m : Measure W} [IsProbabilityMeasure m] {S : ℝ≥0 → (X → ℝ) → W → X → ℝ}

/-- The derivative of `∫ g P_t f dμ` for functions of polynomial growth follows from the one for functions with compact support. -/
theorem RandomFlow.paired_derivative (hS : RandomFlow μ m S) (hμ : ∀ p : ℕ, Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) μ) (B : Matrix X X ℝ)
    (hcomp : ∀ f g : (X → ℝ) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ContDiff ℝ 1 g → HasCompactSupport g → ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => ∫ u, g u * average m S s.toNNReal f u ∂μ)
        (-∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average m S t.toNNReal f) u) ∂μ) t)
    {f g : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hg : IsPolyC1 g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ u, g u * average m S s.toNNReal f u ∂μ)
      (-∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average m S t.toNNReal f) u) ∂μ) t := by
  obtain ⟨F, hFc, hFle, hFlim, hFn, hFd⟩ := exists_approx hμ hf
  obtain ⟨G, hGc, hGle, hGlim, _, hGd⟩ := exists_approx hμ hg
  obtain ⟨c, hc0, hc⟩ := exists_form_bound B
  have hFp (n : ℕ) := isPolyC1_of_compact (hFc n).1 (hFc n).2
  have hGp (n : ℕ) := isPolyC1_of_compact (hGc n).1 (hGc n).2
  let T : ℝ≥0 := (t + 1).toNNReal
  obtain ⟨L, hL, hLip⟩ := hS.lipschitz T
  have hN {h : (X → ℝ) → ℝ} (hh : IsPolyC1 h) {s : ℝ≥0} (hs : s ≤ T) : gradNorm μ (average m S s h) ≤ L * gradNorm μ h := by
    have h1 := Real.sqrt_le_sqrt (hS.integral_sq_fderiv_le hμ hL (hLip s hs) hh)
    rwa [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at h1
  let ε : ℕ → ℝ := fun n => c * ((gradNorm μ fun u => G n u - g u) * (L * gradNorm μ (F n))) + c * (gradNorm μ g * (L * gradNorm μ fun u => F n u - f u))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := ((hGd.mul (hFn.const_mul L)).const_mul c).add (((hFd.const_mul L).const_mul (gradNorm μ g)).const_mul c)
    simpa only [zero_mul, mul_zero, add_zero] using h
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Ioo 0 (t + 1)) isOpen_Ioo
    (f := fun n (s : ℝ) => ∫ u, G n u * average m S s.toNNReal (F n) u ∂μ)
    (f' := fun n (s : ℝ) => -∫ u, (B *ᵥ spinGradient (G n) u) ⬝ᵥ (B *ᵥ spinGradient (average m S s.toNNReal (F n)) u) ∂μ)
    (g' := fun s : ℝ => -∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average m S s.toNNReal f) u) ∂μ)
    ?_ (Eventually.of_forall fun n s hs => hcomp _ _ (hFc n).1 (hFc n).2 (hGc n).1 (hGc n).2 s hs.1) (fun s hs => ?_) ⟨ht, lt_add_one t⟩
  · -- the derivatives converge uniformly
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
    filter_upwards [hε.eventually_lt_const hδ] with n hn s hs
    refine lt_of_le_of_lt ?_ hn
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_toNNReal hs.2.le
    have hP := hS.isPolyC1 hμ hf s.toNNReal
    have hPn := hS.isPolyC1 hμ (hFp n) s.toNNReal
    have hFs := isPolyC1_sub (hFp n) hf
    have hGs := isPolyC1_sub (hGp n) hg
    have hPs := hS.isPolyC1 hμ hFs s.toNNReal
    have hav : average m S s.toNNReal (fun u => F n u - f u) = fun u => average m S s.toNNReal (F n) u - average m S s.toNNReal f u := by
      funext u
      exact integral_sub (hS.integrable_comp hμ (hFp n).growth (hFc n).1.continuous _ u) (hS.integrable_comp hμ hf.growth hf.contDiff.continuous _ u)
    have hsub {a b : (X → ℝ) → ℝ} (ha : IsPolyC1 a) (hb : IsPolyC1 b) (u : X → ℝ) :
        spinGradient (fun u => a u - b u) u = spinGradient a u - spinGradient b u := by
      funext x
      simp only [spinGradient, Pi.sub_apply]
      rw [fderiv_fun_sub (ha.contDiff.differentiable one_ne_zero u) (hb.contDiff.differentiable one_ne_zero u)]
      rfl
    have hsplit : (∫ u, (B *ᵥ spinGradient (G n) u) ⬝ᵥ (B *ᵥ spinGradient (average m S s.toNNReal (F n)) u) ∂μ) -
        ∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average m S s.toNNReal f) u) ∂μ =
        (∫ u, (B *ᵥ spinGradient (fun u => G n u - g u) u) ⬝ᵥ (B *ᵥ spinGradient (average m S s.toNNReal (F n)) u) ∂μ) +
          ∫ u, (B *ᵥ spinGradient g u) ⬝ᵥ (B *ᵥ spinGradient (average m S s.toNNReal fun u => F n u - f u) u) ∂μ := by
      rw [← integral_sub (integrable_form hμ B hPn (hGp n)) (integrable_form hμ B hP hg),
        ← integral_add (integrable_form hμ B hPn hGs) (integrable_form hμ B hPs hg)]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only
      rw [hsub (hGp n) hg, hav, hsub hPn hP, Matrix.mulVec_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [Real.dist_eq, neg_sub_neg, hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_form_le hμ hc0 hc hPn hGs).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN (hFp n) hsT) (Real.sqrt_nonneg _)) hc0)
    · exact (abs_form_le hμ hc0 hc hPs hg).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN hFs hsT) (Real.sqrt_nonneg _)) hc0)
  · -- the functions converge
    have hcF := hf.contDiff.continuous
    have hA := hS.growth_average hμ hf.growth hcF s.toNNReal
    have hAi := (hS.integral_average hμ (growth_norm hf.growth) hcF.norm s.toNNReal).1
    refine tendsto_integral_of_dominated_convergence (fun u => |g u| * ∫ w, ‖f (S s.toNNReal u w)‖ ∂m) (fun n => ?_) ?_ (fun n => ae_of_all _ fun u => ?_)
      (ae_of_all _ fun u => ?_)
    · exact ((hGc n).1.continuous.mul (hS.isPolyC1 hμ (hFp n) s.toNNReal).contDiff.continuous).aestronglyMeasurable
    · exact integrable_of_growth hμ (growth_mul (growth_norm hg.growth) hA) (hg.contDiff.continuous.abs.aestronglyMeasurable.mul hAi.aestronglyMeasurable)
    · rw [norm_mul]
      refine mul_le_mul (hGle n u) ?_ (norm_nonneg _) (abs_nonneg _)
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hS.integrable_comp hμ (hFp n).growth (hFc n).1.continuous _ u).norm
        (hS.integrable_comp hμ hf.growth hcF _ u).norm fun w => hFle n _)
    · refine (hGlim u).mul (tendsto_integral_of_dominated_convergence (fun w => ‖f (S s.toNNReal u w)‖)
        (fun n => (hS.integrable_comp hμ (hFp n).growth (hFc n).1.continuous _ u).aestronglyMeasurable)
        (hS.integrable_comp hμ hf.growth hcF _ u).norm (fun n => ae_of_all _ fun w => hFle n _) (ae_of_all _ fun w => hFlim _))

end Phi44Eps.Proofs.DiffusionGradient
