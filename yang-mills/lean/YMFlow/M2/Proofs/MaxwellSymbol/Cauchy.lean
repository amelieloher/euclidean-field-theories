module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import YMFlow.M1.Defs.Aliases

/-!
# Cauchy's estimates on polydiscs

Mathlib has Cauchy's estimate in one complex variable only. For `F : E → V`, `C^n` over `ℂ` on a ball
(a polydisc for the sup norm of `Dir → ℂ`) and bounded by `M` there, `‖D^n F(z₀)‖ ≤ 2^{n²} M R^{-n}`
(`cauchy_iter`), by induction from the one-variable estimate on complex lines (`fderiv_bound`). Then
the real derivatives of `k ↦ F(realK k)` (`real_iter_le`) and the smoothness of series of such
functions (`tsum_contDiffOn`).
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology

namespace YMFlow.M2.Proofs.MaxwellSymbol

open YMFlow

section Cauchy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One step: Cauchy's estimate on the complex lines through `y`. -/
theorem fderiv_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {F : E → V} {z0 : E}
    {R M : ℝ} (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball z0 R))
    (hM : ∀ z ∈ ball z0 R, ‖F z‖ ≤ M) {y : E} (hy : y ∈ ball z0 (R / 2)) :
    ‖fderiv ℂ F y‖ ≤ 2 * M / R := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z0 (mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set r := R / 2 / ‖v‖ with hr_def
  have hr : 0 < r := by positivity
  have hy' : ‖y - z0‖ < R / 2 := by simpa [dist_eq_norm] using hy
  have hmaps : ∀ t ∈ closedBall (0 : ℂ) r, y + t • v ∈ ball z0 R := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖t • v‖ ≤ R / 2 := by
      rw [norm_smul]
      calc ‖t‖ * ‖v‖ ≤ r * ‖v‖ := by gcongr
        _ = R / 2 := by rw [hr_def]; field_simp
    calc ‖y + t • v - z0‖ = ‖(y - z0) + t • v‖ := by congr 1; abel
      _ ≤ ‖y - z0‖ + ‖t • v‖ := norm_add_le _ _
      _ < R := by linarith
  have hdF : ∀ t ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ F (y + t • v) := fun t ht =>
    hF.differentiableAt (isOpen_ball.mem_nhds (hmaps t ht))
  have hd : DiffContOnCl ℂ (fun t : ℂ => F (y + t • v)) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro t ht
    exact ((hdF t ht).comp t
      ((differentiableAt_const _).add (differentiableAt_id.smul_const v))).differentiableWithinAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun t ht => hM _ (hmaps t (sphere_subset_closedBall ht)))
  have hderiv : deriv (fun t : ℂ => F (y + t • v)) 0 = fderiv ℂ F y v := by
    have h0 : DifferentiableAt ℂ F y := by simpa using hdF 0 (mem_closedBall_self hr.le)
    have h1 : HasFDerivAt F (fderiv ℂ F y) (y + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]
      exact h0.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
    exact (h1.comp_hasDerivAt 0 h2).deriv
  rw [← hderiv]
  calc ‖deriv (fun t : ℂ => F (y + t • v)) 0‖ ≤ M / r := hb
    _ = 2 * M / R * ‖v‖ := by rw [hr_def]; field_simp

/-- **Cauchy's estimate on a polydisc**: `‖D^n F(z₀)‖ ≤ 2^{n²} M R^{-n}`. -/
theorem cauchy_iter (n : ℕ) : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : E → V) (z0 : E) (R M : ℝ), 0 < R → ContDiffOn ℂ n F (ball z0 R) →
    (∀ z ∈ ball z0 R, ‖F z‖ ≤ M) → ‖iteratedFDeriv ℂ n F z0‖ ≤ 2 ^ (n * n) * M / R ^ n := by
  induction n with
  | zero =>
    intro V _ _ F z0 R M hR _ hM
    simpa using hM z0 (mem_ball_self hR)
  | succ n ih =>
    intro V _ _ F z0 R M hR hF hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z0 (mem_ball_self hR))
    have hdiff : DifferentiableOn ℂ F (ball z0 R) :=
      hF.differentiableOn (by simp)
    have hF' : ContDiffOn ℂ n (fderiv ℂ F) (ball z0 (R / 2)) :=
      (hF.fderiv_of_isOpen isOpen_ball (by push_cast; exact le_rfl)).mono
        (ball_subset_ball (by linarith))
    have h := ih (fderiv ℂ F) z0 (R / 2) (2 * M / R) (by positivity) hF'
      (fun y hy => fderiv_bound hR hdiff hM hy)
    rw [← norm_iteratedFDeriv_fderiv]
    refine h.trans ?_
    have e : 2 ^ (n * n) * (2 * M / R) / (R / 2) ^ n =
        (2 ^ (n * n) * 2 ^ (n + 1)) * M / R ^ (n + 1) := by
      rw [div_pow]
      field_simp
      ring
    rw [e]
    have h2 : (2 : ℝ) ^ (n * n) * 2 ^ (n + 1) ≤ 2 ^ ((n + 1) * (n + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    gcongr

end Cauchy

/-! ## Real derivatives of `k ↦ F(realK k)` -/

/-- `realK` as a continuous `ℝ`-linear map. -/
def realL : (Dir → ℝ) →L[ℝ] (Dir → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem realL_apply (k : Dir → ℝ) : realL k = realK k := by
  ext i
  simp [realL, realK]

theorem norm_realL_le : ‖realL‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, realL_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  simp only [realK, Complex.norm_real]
  exact norm_le_pi_norm x i

theorem comp_realL (F : (Dir → ℂ) → ℂ) : (fun x => F (realK x)) = F ∘ realL := by
  funext x
  simp [realL_apply]

theorem real_contDiffAt {F : (Dir → ℂ) → ℂ} {k : Dir → ℝ} {n : WithTop ℕ∞}
    (hF : ContDiffAt ℂ n F (realK k)) : ContDiffAt ℝ n (fun x => F (realK x)) k := by
  rw [comp_realL]
  rw [← realL_apply] at hF
  exact (hF.restrict_scalars ℝ).comp k realL.contDiff.contDiffAt

/-- The real derivatives of `F ∘ realK` are at most the complex ones. -/
theorem real_iter_le {F : (Dir → ℂ) → ℂ} {k : Dir → ℝ} {R : ℝ} {n : ℕ} (hR : 0 < R)
    (hF : ContDiffOn ℂ n F (ball (realK k) R)) :
    ‖iteratedFDeriv ℝ n (fun x => F (realK x)) k‖ ≤ ‖iteratedFDeriv ℂ n F (realK k)‖ := by
  set s := ball (realK k) R
  have hs : IsOpen s := isOpen_ball
  have hpre : IsOpen (realL ⁻¹' s) := hs.preimage realL.continuous
  have hk' : realK k ∈ s := mem_ball_self hR
  have hk : realL k ∈ s := by rw [realL_apply]; exact hk'
  have hFR : ContDiffOn ℝ n F s := hF.restrict_scalars ℝ
  have h1 := realL.iteratedFDerivWithin_comp_right hFR hs.uniqueDiffOn hpre.uniqueDiffOn hk le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre (show k ∈ realL ⁻¹' s from hk),
    iteratedFDerivWithin_of_isOpen n hs hk] at h1
  rw [comp_realL, h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hres := (hF.contDiffAt (hs.mem_nhds hk')).restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  rw [realL_apply, ← hres]
  simp only [Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars]
  have hp : ∏ _i : Fin n, ‖realL‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => norm_realL_le
  calc ‖iteratedFDeriv ℂ n F (realK k)‖ * ∏ _i : Fin n, ‖realL‖ ≤
      ‖iteratedFDeriv ℂ n F (realK k)‖ * 1 := by gcongr
    _ = _ := mul_one _

/-! ## Series -/

section Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}

theorem tsum_contDiffAt (n : ℕ) : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (F : ι → E → V) (Mb : ι → ℝ) (z0 : E) (R : ℝ), 0 < R → Summable Mb →
    (∀ i (j : ℕ), ContDiffOn ℂ j (F i) (ball z0 R)) → (∀ i, ∀ z ∈ ball z0 R, ‖F i z‖ ≤ Mb i) →
    ContDiffAt ℂ n (fun z => ∑' i, F i z) z0 := by
  induction n with
  | zero =>
    intro V _ _ _ F Mb z0 R hR hMb hF hb
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨ball z0 R, ball_mem_nhds z0 hR,
      continuousOn_tsum (fun i => (hF i 0).continuousOn) hMb hb⟩
  | succ n ih =>
    intro V _ _ _ F Mb z0 R hR hMb hF hb
    have hdiff : ∀ i, DifferentiableOn ℂ (F i) (ball z0 R) := fun i =>
      (hF i 1).differentiableOn (by norm_num)
    have hMb' : Summable fun i => 2 * Mb i / R := (hMb.mul_left 2).div_const R
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => ∑' i, fderiv ℂ (F i) z,
      ⟨ball z0 (R / 2), ball_mem_nhds z0 (by positivity), fun x hx => ?_⟩, ?_⟩
    · refine hasFDerivAt_tsum_of_isPreconnected hMb' isOpen_ball (convex_ball _ _).isPreconnected
        (fun i y hy => ((hdiff i).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))).hasFDerivAt)
        (fun i y hy => fderiv_bound hR (hdiff i) (hb i) hy) (mem_ball_self (by positivity))
        (Summable.of_norm_bounded hMb fun i => hb i z0 (mem_ball_self hR)) hx
    · exact ih (fun i => fderiv ℂ (F i)) (fun i => 2 * Mb i / R) z0 (R / 2) (by positivity) hMb'
        (fun i j => ((hF i (j + 1)).fderiv_of_isOpen isOpen_ball (by push_cast; exact le_rfl)).mono
          (ball_subset_ball (by linarith)))
        (fun i z hz => fderiv_bound hR (hdiff i) (hb i) hz)

/-- A series of smooth functions with summable bounds is smooth on the ball. -/
theorem tsum_contDiffOn {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (F : ι → E → V) (Mb : ι → ℝ) (z0 : E) (R : ℝ) (hMb : Summable Mb)
    (hF : ∀ i (j : ℕ), ContDiffOn ℂ j (F i) (ball z0 R)) (hb : ∀ i, ∀ z ∈ ball z0 R, ‖F i z‖ ≤ Mb i)
    (n : ℕ) : ContDiffOn ℂ n (fun z => ∑' i, F i z) (ball z0 R) := by
  intro z hz
  have hr : 0 < R - dist z z0 := by rw [mem_ball] at hz; linarith
  have hsub : ball z (R - dist z z0) ⊆ ball z0 R := ball_subset_ball' (by linarith)
  exact (tsum_contDiffAt n F Mb z (R - dist z z0) hr hMb (fun i j => (hF i j).mono hsub)
    (fun i y hy => hb i y (hsub hy))).contDiffWithinAt

theorem norm_tsum_le_of_bound {V : Type} [NormedAddCommGroup V] (F : ι → V) (Mb : ι → ℝ)
    (hMb : Summable Mb) (hb : ∀ i, ‖F i‖ ≤ Mb i) : ‖∑' i, F i‖ ≤ ∑' i, Mb i :=
  tsum_of_norm_bounded hMb.hasSum hb

end Series

end YMFlow.M2.Proofs.MaxwellSymbol
