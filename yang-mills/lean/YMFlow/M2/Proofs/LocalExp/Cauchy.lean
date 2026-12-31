module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import YMFlow.Paper.Defs.Perturbative

/-!
# p.local: Cauchy's estimate for the Taylor remainder (Step 3, 12:354)

For `f` complex differentiable on the closed disc of radius `R` and bounded there by `M`, the Taylor
remainder of order `k` at `|z| ≤ R/2` is at most `2M(|z|/R)^{k+1}`. A real function which is the real
part of `f` on `(-R, R)` has the real parts of the complex Taylor coefficients as its Taylor
coefficients (`taylorCoeff`), so the same bound holds for it.
-/

public section

open Filter Topology Metric

namespace YMFlow.M2.Proofs.LocalExp

/-- Cauchy's estimate for the Taylor remainder. -/
theorem taylor_remainder (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R / 2) :
    ‖f z - ∑ l ∈ Finset.range (k + 1), (l.factorial : ℂ)⁻¹ * iteratedDeriv l f 0 * z ^ l‖ ≤
      2 * M * (‖z‖ / R) ^ (k + 1) := by
  have hzb : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; linarith
  have hS := Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hzb
  simp only [sub_zero, smul_eq_mul] at hS
  set t : ℕ → ℂ := fun l => (l.factorial : ℂ)⁻¹ * (z ^ l * iteratedDeriv l f 0) with ht
  have hDC : DiffContOnCl ℂ f (ball 0 R) := by
    refine ⟨hf.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball 0 hR.ne']
    exact hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR.le))
  have hq0 : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg _) hR.le
  have hq1 : ‖z‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  have hbound : ∀ l, ‖t l‖ ≤ M * (‖z‖ / R) ^ l := fun l => by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hR hDC
      (fun w hw => hM w (sphere_subset_closedBall hw))
    have hf0 : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
    simp only [ht, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    calc (l.factorial : ℝ)⁻¹ * (‖z‖ ^ l * ‖iteratedDeriv l f 0‖)
        ≤ (l.factorial : ℝ)⁻¹ * (‖z‖ ^ l * (l.factorial * M / R ^ l)) := by gcongr
      _ = M * (‖z‖ / R) ^ l := by
        rw [div_pow]; field_simp
  have hT : HasSum (fun l => t (l + (k + 1))) (f z - ∑ l ∈ Finset.range (k + 1), t l) :=
    (hasSum_nat_add_iff' (k + 1)).2 hS
  have hG : HasSum (fun l => M * (‖z‖ / R) ^ (l + (k + 1)))
      (M * (‖z‖ / R) ^ (k + 1) * (1 - ‖z‖ / R)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (M * (‖z‖ / R) ^ (k + 1))
    refine this.congr_fun fun l => ?_
    rw [pow_add]; ring
  have e : ∑ l ∈ Finset.range (k + 1), (l.factorial : ℂ)⁻¹ * iteratedDeriv l f 0 * z ^ l =
      ∑ l ∈ Finset.range (k + 1), t l := Finset.sum_congr rfl fun l _ => by simp only [ht]; ring
  rw [e]
  calc ‖f z - ∑ l ∈ Finset.range (k + 1), t l‖
      ≤ M * (‖z‖ / R) ^ (k + 1) * (1 - ‖z‖ / R)⁻¹ := by
        rw [← hT.tsum_eq]; exact tsum_of_norm_bounded hG fun l => hbound (l + (k + 1))
    _ ≤ M * (‖z‖ / R) ^ (k + 1) * 2 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    _ = 2 * M * (‖z‖ / R) ^ (k + 1) := by ring

/-- The real iterated derivatives of the real part of a function which is complex differentiable on a
disc. -/
theorem iteratedDeriv_re (f : ℂ → ℂ) (g : ℝ → ℝ) (R : ℝ) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hg : ∀ x : ℝ, |x| < R → g x = (f x).re) :
    ∀ l (x : ℝ), |x| < R → iteratedDeriv l g x = (iteratedDeriv l f x).re := by
  have hD : ∀ l, DifferentiableOn ℂ (iteratedDeriv l f) (ball 0 R) := fun l => by
    induction l with
    | zero => simpa using hf
    | succ l ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball
  have hmem : ∀ x : ℝ, |x| < R → (x : ℂ) ∈ ball (0 : ℂ) R := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx
  intro l
  induction l with
  | zero => intro x hx; simpa using hg x hx
  | succ l ih =>
    intro x hx
    have hopen : IsOpen {y : ℝ | |y| < R} := isOpen_lt continuous_abs continuous_const
    have hev : iteratedDeriv l g =ᶠ[𝓝 x] fun y => (iteratedDeriv l f y).re :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => ih y hy
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv l f) x :=
      (hD l).differentiableAt (isOpen_ball.mem_nhds (hmem x hx))
    exact hdiff.hasDerivAt.real_of_complex.deriv

/-- The Taylor coefficients (`taylorCoeff`) of the real part. -/
theorem taylorCoeff_re (f : ℂ → ℂ) (g : ℝ → ℝ) (R : ℝ) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hg : ∀ x : ℝ, |x| < R → g x = (f x).re) (l : ℕ) :
    taylorCoeff l g = ((l.factorial : ℂ)⁻¹ * iteratedDeriv l f 0).re := by
  have := iteratedDeriv_re f g R hf hg l 0 (by simpa using hR)
  simp only [taylorCoeff, Complex.ofReal_zero] at this ⊢
  rw [this, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  ring

/-- Cauchy's estimate for the Taylor remainder of the real part. -/
theorem taylor_remainder_re (f : ℂ → ℂ) (g : ℝ → ℝ) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hM : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M)
    (hg : ∀ x : ℝ, |x| < R → g x = (f x).re) (k : ℕ) (x : ℝ) (hx : |x| ≤ R / 2) :
    |g x - ∑ l ∈ Finset.range (k + 1), taylorCoeff l g * x ^ l| ≤ 2 * M * (|x| / R) ^ (k + 1) := by
  have hxz : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h := taylor_remainder f R M hR hf hM k x (by rw [hxz]; exact hx)
  rw [hxz] at h
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  rw [hg x (by linarith [abs_nonneg x])]
  congr 1
  simp only [Complex.sub_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [taylorCoeff_re f g R hR (hf.mono ball_subset_closedBall) hg l, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal]

end YMFlow.M2.Proofs.LocalExp
