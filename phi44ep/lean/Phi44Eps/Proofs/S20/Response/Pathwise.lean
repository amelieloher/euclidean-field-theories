module

public import Phi44Eps.Proofs.S20.Response.Inputs
import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S20.Tangent.Expansion

/-!
# The response along one path

Paper `paper/phi44eps.tex`, the proof of Lemma 20.7 (line 8933): "We insert (e.lower.duhamel). By (e.lower.smooth) the first term has a norm of at most `Ξ^C e^{-α(t-s)}|v|`. … By (e.lower.transferK) with `m = 0` and the bound for the tangent
flow, the level `s'` contributes at most `Ξ^C ε e^{-α(t-s')} (∑ₓ a_t(x)² ρ_{s'}(x)^{16})^{1/2} |v|`." This holds for every continuous path (`sum_abs_flow_le`); `b = a_t`.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.ResponseSquare

variable {B : LowerBlock} {E : ℝ}

theorem sqNorm_nonneg {N : ℕ} [NeZero N] (v : TorusField N) : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _

/-- The Cauchy–Schwarz inequality. -/
theorem sum_mul_abs_le {N : ℕ} [NeZero N] (b z : TorusField N) : ∑ x, b x * |z x| ≤ √(sqNorm b) * √(sqNorm z) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ b fun x => |z x|
  simpa only [sq_abs, sqNorm] using h

/-- A matrix is moved to the other side. -/
private theorem sum_mul_abs_mulVec_le (M : B.Mat) {b w : B.Fld} (hb : ∀ x, 0 ≤ b x) : ∑ x, b x * |(M *ᵥ w) x| ≤ √(∑ y, (∑ x, b x * |M x y|) ^ 2) * √(sqNorm w) := by
  refine le_trans ?_ (sum_mul_abs_le (fun y => ∑ x, b x * |M x y|) w)
  calc ∑ x, b x * |(M *ᵥ w) x| ≤ ∑ x, ∑ y, b x * |M x y| * |w y| := by
        refine sum_le_sum fun x _ => ?_
        rw [Matrix.mulVec, dotProduct]
        refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hb x)).trans_eq ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by rw [abs_mul, mul_assoc]
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by rw [sum_mul]

/-- The integrand of e.lower.duhamel. -/
private noncomputable def term (B : LowerBlock) (p : ℝ → B.Fld) (U : ℝ → B.Mat) (t τ : ℝ) : B.Mat := B.mat (B.symKer τ t) * (B.theta τ (p τ) + B.thetaFree τ) * U τ

private theorem continuousOn_term (h : Inputs B E) {s t : ℝ} (hst : s ≤ t) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici s)) {U : ℝ → B.Mat} (hU : B.IsTangentFlow p s U)
    (x y : TorusSite B.N) : ContinuousOn (fun τ => term B p U t τ x y) (Set.Icc s t) := by
  obtain ⟨hc, -⟩ := LowerTangent.expansion h.ε_pos h.ε_le h.param h.r_pos hp hU hst
  have h1 (τ : ℝ) : term B p U t τ x y =
      ∑ z, B.mat (B.symF t) x z * (B.mat (B.symU τ t * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) z y := by
    have h2 : B.mat (B.symKer τ t) = B.mat (B.symF t) * B.mat (B.symU τ t * B.symHeat τ) := by
      rw [LowerTangent.mat_mul]
      exact LowerTangent.mat_congr fun X _ => by simp only [LowerBlock.symKer, Pi.mul_apply, mul_assoc]
    rw [term, h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, ← Matrix.mul_assoc]
  simp only [h1]
  exact continuousOn_finsetSum _ fun z _ => continuousOn_const.mul (hc z y)

/-- The weights along a path: the rate of the level `τ`. -/
theorem continuousOn_rate (h : Inputs B E) {p : ℝ → B.Fld} {I : Set ℝ} (hp : ContinuousOn p I) (b : B.Fld) (m : ℕ) :
    ContinuousOn (fun τ => √(∑ x, b x ^ 2 * B.ρ τ (p τ) x ^ m)) I :=
  (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul ((LowerFree.continuousOn_rho h.r_pos hp x).pow m)).sqrt

/-- **The response along one path.** -/
theorem sum_abs_flow_le (h : Inputs B E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici s)) {U : ℝ → B.Mat}
    (hU : B.IsTangentFlow p s U) {b : B.Fld} (hb : ∀ x, 0 ≤ b x) (v : B.Fld) :
    ∑ x, b x * |((B.mat (B.symF t) * U t) *ᵥ v) x| ≤
      (E * Real.exp (-(B.α * (t - s))) * √(sqNorm b) + B.α * (E ^ 2 * B.ε) * ∫ τ in s..t, Real.exp (-(B.α * (t - τ))) * √(∑ x, b x ^ 2 * B.ρ τ (p τ) x ^ 16)) * √(sqNorm v) := by
  have hE : 0 ≤ E := zero_le_one.trans h.one_le
  have hα : 0 ≤ B.α := by have := h.ε_pos; unfold LowerBlock.α alphaExp; positivity
  have hii {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc s t)) : IntervalIntegrable f volume s t := ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hst])
  have hN := continuousOn_term h hst hp hU
  have hNv (x : TorusSite B.N) : ContinuousOn (fun τ => (term B p U t τ *ᵥ v) x) (Set.Icc s t) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun y _ => (hN x y).mul continuousOn_const
  -- the expansion, applied to `v`
  have h1 (x : TorusSite B.N) : ((B.mat (B.symF t) * U t) *ᵥ v) x = (B.mat (B.symF t * B.symU s t) *ᵥ v) x - B.α * ∫ τ in s..t, (term B p U t τ *ᵥ v) x := by
    have h2 (y : TorusSite B.N) := (tangentFlowExpansion B h.ε_pos h.ε_le h.param h.r_pos s p hp U hU t hst x y).1
    have h3 : ∫ τ in s..t, (term B p U t τ *ᵥ v) x = ∑ y, (∫ τ in s..t, term B p U t τ x y) * v y := by
      have h4 : ∫ τ in s..t, ∑ y, term B p U t τ x y * v y = ∑ y, ∫ τ in s..t, term B p U t τ x y * v y :=
        intervalIntegral.integral_finsetSum fun y _ => hii ((hN x y).mul continuousOn_const)
      refine h4.trans (sum_congr rfl fun y _ => intervalIntegral.integral_mul_const _ _)
    rw [h3, mul_sum]
    refine Eq.trans ?_ (sum_sub_distrib _ _)
    refine sum_congr rfl fun y _ => ?_
    refine (congrArg (· * v y) (h2 y)).trans ((sub_mul _ _ _).trans ?_)
    rw [mul_assoc]
    rfl
  -- one level
  have h3 (τ : ℝ) (hτ : τ ∈ Set.Icc s t) : ∑ x, b x * |(term B p U t τ *ᵥ v) x| ≤
      E ^ 2 * B.ε * √(sqNorm v) * (Real.exp (-(B.α * (t - τ))) * √(∑ x, b x ^ 2 * B.ρ τ (p τ) x ^ 16)) := by
    have hτ0 : 0 ≤ τ := hs.trans hτ.1
    have h4 := h.transfer τ t hτ0 hτ.2 ht b (p τ) hb
    have h5 := h.flow s τ hs hτ.1 (hτ.2.trans ht) p hp U hU v
    have h6 : 0 ≤ E * B.ε * Real.exp (-(B.α * (t - τ))) := mul_nonneg (mul_nonneg hE h.ε_pos.le) (Real.exp_pos _).le
    replace h4 := Real.sqrt_le_sqrt h4
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h6] at h4
    rw [term, ← Matrix.mulVec_mulVec]
    refine (sum_mul_abs_mulVec_le _ hb).trans ((mul_le_mul h4 h5 (Real.sqrt_nonneg _) (mul_nonneg h6 (Real.sqrt_nonneg _))).trans_eq ?_)
    ring
  have hr : ContinuousOn (fun τ => Real.exp (-(B.α * (t - τ))) * √(∑ x, b x ^ 2 * B.ρ τ (p τ) x ^ 16)) (Set.Icc s t) :=
    (by fun_prop : Continuous fun τ => Real.exp (-(B.α * (t - τ)))).continuousOn.mul (continuousOn_rate h (hp.mono Set.Icc_subset_Ici_self) b 16)
  have h7 : ∑ x, b x * |(B.mat (B.symF t * B.symU s t) *ᵥ v) x| ≤ √(sqNorm b) * (E * Real.exp (-(B.α * (t - s))) * √(sqNorm v)) :=
    (sum_mul_abs_le _ _).trans (mul_le_mul_of_nonneg_left (h.smooth s t hs hst ht v) (Real.sqrt_nonneg _))
  have h8 : ∑ x, b x * |∫ τ in s..t, (term B p U t τ *ᵥ v) x| ≤
      E ^ 2 * B.ε * √(sqNorm v) * ∫ τ in s..t, Real.exp (-(B.α * (t - τ))) * √(∑ x, b x ^ 2 * B.ρ τ (p τ) x ^ 16) := by
    calc _ ≤ ∑ x, ∫ τ in s..t, b x * |(term B p U t τ *ᵥ v) x| := by
          refine sum_le_sum fun x _ => ?_
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hst) (hb x)
      _ = ∫ τ in s..t, ∑ x, b x * |(term B p U t τ *ᵥ v) x| := (intervalIntegral.integral_finsetSum fun x _ => hii (continuousOn_const.mul (hNv x).abs)).symm
      _ ≤ ∫ τ in s..t, E ^ 2 * B.ε * √(sqNorm v) * (Real.exp (-(B.α * (t - τ))) * √(∑ x, b x ^ 2 * B.ρ τ (p τ) x ^ 16)) :=
          intervalIntegral.integral_mono_on hst (hii (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (hNv x).abs)) (hii (continuousOn_const.mul hr)) h3
      _ = _ := intervalIntegral.integral_const_mul _ _
  calc _ ≤ ∑ x, (b x * |(B.mat (B.symF t * B.symU s t) *ᵥ v) x| + B.α * (b x * |∫ τ in s..t, (term B p U t τ *ᵥ v) x|)) := by
        refine sum_le_sum fun x _ => ?_
        rw [h1 x]
        have h9 := abs_sub ((B.mat (B.symF t * B.symU s t) *ᵥ v) x) (B.α * ∫ τ in s..t, (term B p U t τ *ᵥ v) x)
        rw [abs_mul B.α, abs_of_nonneg hα] at h9
        exact (mul_le_mul_of_nonneg_left h9 (hb x)).trans_eq (by ring)
    _ ≤ √(sqNorm b) * (E * Real.exp (-(B.α * (t - s))) * √(sqNorm v)) +
        B.α * (E ^ 2 * B.ε * √(sqNorm v) * ∫ τ in s..t, Real.exp (-(B.α * (t - τ))) * √(∑ x, b x ^ 2 * B.ρ τ (p τ) x ^ 16)) := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add h7 (mul_le_mul_of_nonneg_left h8 hα)
    _ = _ := by ring

end Phi44Eps.Proofs.ResponseSquare
