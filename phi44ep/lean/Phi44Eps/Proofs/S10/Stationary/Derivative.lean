module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Proofs.S7.Norms.Family
public import Phi44Eps.Proofs.S10.Stationary.Growth
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The change of the unit of length for functions of polynomial growth

Paper `paper/phi44eps.tex`, lines 1795–1799 (e.flow.dot): `R ∂_R ∫ f dμ_R = ∫ f dμ̇_R - ∫ ∑_i z_i·∇_i f dμ_R` for `f ∈ C¹` such that `f` and `∇f` grow at most polynomially. Here the weights are a family that is
Lipschitz in the length in `ℓ¹` with an exponential weight, which holds for the weights of `P_R` and `μ_{n,R}` by Proposition 7.1.

The second part is the principle of the proof of the stationary equations (line 3542): if `F(R)` and `R F'(R)` both converge as `R → ∞`, then the second limit is zero.
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.FixedStationary

open NormFlow

/-! ### The derivative -/

section Derivative

variable {X : Type} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A power is bounded by an exponential. -/
private theorem exists_pow_le_exp {c : ℝ} (hc : 0 < c) (b : ℝ) (hb : 0 ≤ b) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1 + b * t) ^ p * (1 + t) ≤ C * Real.exp (c * t) := by
  refine ⟨(1 + b) ^ p * ((p + 1).factorial / c ^ (p + 1) * Real.exp c), by positivity, fun t ht => ?_⟩
  have h := Present.pow_le_exp hc (show 0 ≤ 1 + t by positivity) (p + 1)
  have h1 : (1 + b * t) ^ p ≤ ((1 + b) * (1 + t)) ^ p := pow_le_pow_left₀ (by positivity) (by nlinarith) p
  calc _ ≤ ((1 + b) * (1 + t)) ^ p * (1 + t) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 + b) ^ p * (1 + t) ^ (p + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ (1 + b) ^ p * ((p + 1).factorial / c ^ (p + 1) * Real.exp (c * (1 + t))) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

/-- **The change of the unit of length** (e.flow.dot). The atoms are the points `p x/r`, with the weights `E r x`. -/
theorem hasDerivAt_scaled {p : X → V} {a : X → ℝ} (ha : ∀ x, ‖p x‖ ≤ a x) {c R : ℝ} (hc : 0 < c) (hR : 0 < R) {E : ℝ → X → ℝ} {D : X → ℝ}
    (hE : LipFamily R (fun x => Real.exp (c * a x)) E) (hd : ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * D x) R) {F : V → ℝ} (hF : IsPolynomialC1 F) :
    (Summable fun x => E R x * F (R⁻¹ • p x)) ∧ (Summable fun x => D x * F (R⁻¹ • p x)) ∧ (Summable fun x => E R x * fderiv ℝ F (R⁻¹ • p x) (R⁻¹ • p x)) ∧
      HasDerivAt (fun r => ∑' x, E r x * F (r⁻¹ • p x))
        (R⁻¹ * ((∑' x, D x * F (R⁻¹ • p x)) - ∑' x, E R x * fderiv ℝ F (R⁻¹ • p x) (R⁻¹ • p x))) R := by
  obtain ⟨hF1, A, k, hA⟩ := hF
  have hA0 : 0 ≤ A := by
    have h := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hA 0)
    simpa using h
  have ha0 (x : X) : 0 ≤ a x := (norm_nonneg _).trans (ha x)
  obtain ⟨C, hC0, hC⟩ := exists_pow_le_exp hc (2 * R⁻¹) (by positivity) k
  -- the bound of `F` and `F'` on the points `p x/r` near `R`
  have hb (x : X) {v : V} (hv : ‖v‖ ≤ 2 * R⁻¹ * a x) : |F v| * (1 + a x) ≤ A * C * Real.exp (c * a x) ∧ ‖fderiv ℝ F v‖ * (1 + a x) ≤ A * C * Real.exp (c * a x) := by
    have h1 : A * (1 + ‖v‖) ^ k * (1 + a x) ≤ A * C * Real.exp (c * a x) := by
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hC _ (ha0 x))) hA0
      have := ha0 x
      gcongr
    have h2 : 0 ≤ 1 + a x := by linarith [ha0 x]
    exact ⟨(mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (norm_nonneg _)).trans (hA v)) h2).trans h1,
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans (hA v)) h2).trans h1⟩
  have hbF (x : X) {v : V} (hv : ‖v‖ ≤ 2 * R⁻¹ * a x) : |F v| ≤ A * C * Real.exp (c * a x) :=
    (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (ha0 x))).trans (hb x hv).1
  have hbD (x : X) {v : V} (hv : ‖v‖ ≤ 2 * R⁻¹ * a x) : ‖fderiv ℝ F v‖ * a x ≤ A * C * Real.exp (c * a x) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans (hb x hv).2
  have hnorm {r : ℝ} (hr : R / 2 < r) (x : X) : ‖r⁻¹ • p x‖ ≤ 2 * R⁻¹ * a x := by
    have hr0 : 0 < r := (half_pos hR).trans hr
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
    refine mul_le_mul ?_ (ha x) (norm_nonneg _) (by positivity)
    rw [inv_le_comm₀ hr0 (by positivity), mul_inv, inv_inv]
    linarith
  have hhalf : R / 2 < R := half_lt_self hR
  have hAC : 0 ≤ A * C := mul_nonneg hA0 hC0
  -- the products are Lipschitz in the length
  have hlip : LipFamily R (fun _ : X => (1 : ℝ)) fun r x => E r x * F (r⁻¹ • p x) := by
    obtain ⟨M, hM, h⟩ := hE
    have hself := h.self_of_nhds
    refine ⟨fun x => (A * C + A * C * (2 / R ^ 2)) * M x, hM.mul_left _, ?_⟩
    filter_upwards [h, lt_mem_nhds hhalf] with r h hr x
    have hr0 : 0 < r := (half_pos hR).trans hr
    have he := Real.exp_pos (c * a x)
    have hM0 : 0 ≤ M x := (mul_nonneg (abs_nonneg _) he.le).trans (h x).1
    have h1 : |E r x| * |F (r⁻¹ • p x)| ≤ A * C * M x := by
      refine (mul_le_mul_of_nonneg_left (hbF x (hnorm hr x)) (abs_nonneg _)).trans ?_
      calc _ = A * C * (|E r x| * Real.exp (c * a x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h x).1 hAC
    have h2 : |E r x - E R x| * |F (r⁻¹ • p x)| ≤ |r - R| * (A * C * M x) := by
      refine (mul_le_mul_of_nonneg_left (hbF x (hnorm hr x)) (abs_nonneg _)).trans ?_
      calc _ = A * C * (|E r x - E R x| * Real.exp (c * a x)) := by ring
        _ ≤ A * C * (|r - R| * M x) := mul_le_mul_of_nonneg_left (h x).2 hAC
        _ = _ := by ring
    -- the mean value theorem on a ball
    have h3 : |F (r⁻¹ • p x) - F (R⁻¹ • p x)| ≤ A * C * Real.exp (c * a x) * (2 / R ^ 2 * |r - R|) := by
      by_cases hx : a x = 0
      · have hp0 : p x = 0 := norm_le_zero_iff.1 ((ha x).trans hx.le)
        rw [hp0, smul_zero, smul_zero, sub_self, abs_zero]
        positivity
      have hax : 0 < a x := lt_of_le_of_ne (ha0 x) (Ne.symm hx)
      have h4 := (convex_closedBall (0 : V) (2 * R⁻¹ * a x)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (C := A * C * Real.exp (c * a x) / a x)
        (fun v _ => (hF1.differentiable one_ne_zero) v) (fun v hv => by
          rw [le_div_iff₀ hax]
          exact hbD x (mem_closedBall_zero_iff.1 hv)) (mem_closedBall_zero_iff.2 (hnorm hhalf x)) (mem_closedBall_zero_iff.2 (hnorm hr x))
      rw [Real.norm_eq_abs] at h4
      refine h4.trans ?_
      have h5 : ‖r⁻¹ • p x - R⁻¹ • p x‖ ≤ 2 / R ^ 2 * |r - R| * a x := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, inv_sub_inv hr0.ne' hR.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hr0 hR)]
        refine mul_le_mul ?_ (ha x) (norm_nonneg _) (by positivity)
        rw [div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
        nlinarith
      calc _ ≤ A * C * Real.exp (c * a x) / a x * (2 / R ^ 2 * |r - R| * a x) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by field_simp
    have h6 : |E R x| * |F (r⁻¹ • p x) - F (R⁻¹ • p x)| ≤ |r - R| * (A * C * (2 / R ^ 2) * M x) := by
      refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
      calc _ = A * C * (2 / R ^ 2) * |r - R| * (|E R x| * Real.exp (c * a x)) := by ring
        _ ≤ A * C * (2 / R ^ 2) * |r - R| * M x := mul_le_mul_of_nonneg_left (hself x).1 (by positivity)
        _ = _ := by ring
    constructor
    · rw [mul_one, abs_mul]
      refine h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM0)
    · rw [mul_one, show E r x * F (r⁻¹ • p x) - E R x * F (R⁻¹ • p x) = (E r x - E R x) * F (r⁻¹ • p x) + E R x * (F (r⁻¹ • p x) - F (R⁻¹ • p x)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact (add_le_add h2 h6).trans_eq (by ring)
  -- the derivative of one term
  have hd' (x : X) : HasDerivAt (fun r => E r x * F (r⁻¹ • p x)) (R⁻¹ * (D x * F (R⁻¹ • p x) - E R x * fderiv ℝ F (R⁻¹ • p x) (R⁻¹ • p x))) R := by
    have h1 : HasDerivAt (fun r : ℝ => r⁻¹ • p x) (-(R⁻¹ • R⁻¹ • p x)) R := by
      refine ((hasDerivAt_inv hR.ne').smul_const (p x)).congr_deriv ?_
      rw [smul_smul, ← neg_smul, sq, mul_inv]
    have h2 := ((hF1.differentiable one_ne_zero) (R⁻¹ • p x)).hasFDerivAt.comp_hasDerivAt R h1
    refine ((hd x).mul h2).congr_deriv ?_
    rw [map_neg, map_smul, smul_eq_mul]
    simp only [Function.comp_apply]
    ring
  have s1 := Present.hasDerivAt_pairing (F := fun x => F (R⁻¹ • p x)) hE hd (fun x => hbF x (hnorm hhalf x)) hAC
  have s2 := Present.hasDerivAt_pairing (F := fun x => fderiv ℝ F (R⁻¹ • p x) (R⁻¹ • p x)) (C := A * C * R⁻¹) hE hd (fun x => by
    refine ((fderiv ℝ F _).le_opNorm _).trans ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
    calc _ ≤ ‖fderiv ℝ F (R⁻¹ • p x)‖ * (R⁻¹ * a x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha x) (by positivity)) (norm_nonneg _)
      _ = R⁻¹ * (‖fderiv ℝ F (R⁻¹ • p x)‖ * a x) := by ring
      _ ≤ R⁻¹ * (A * C * Real.exp (c * a x)) := mul_le_mul_of_nonneg_left (hbD x (hnorm hhalf x)) (by positivity)
      _ = _ := by ring) (by positivity)
  have s3 : Summable fun x => D x * F (R⁻¹ • p x) := (s1.2.1.mul_left R).congr fun x => by field_simp
  have h := (Present.hasDerivAt_pairing (F := fun _ : X => (1 : ℝ)) (C := 1) hlip hd' (fun x => by simp) zero_le_one).2.2
  simp only [mul_one] at h
  refine ⟨s1.1, s3, s2.1, h.congr_deriv ?_⟩
  rw [tsum_mul_left, s3.tsum_sub s2.1]

end Derivative

/-! ### The limit of the equation -/

/-- If `F(R)` and `R F'(R)` converge as `R → ∞`, then `R F'(R) → 0` (line 3542): the mean value theorem on the intervals `[R, eR]`, in the variable `log R`. -/
theorem limit_eq_zero {F G : ℝ → ℝ} {a b : ℝ} (hd : ∀ᶠ R in atTop, HasDerivAt F (R⁻¹ * G R) R) (hF : Tendsto F atTop (𝓝 a)) (hG : Tendsto G atTop (𝓝 b)) : b = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Real.tendsto_exp_atTop.eventually hd))
  have h (t : ℝ) (ht : T ≤ t) : HasDerivAt (fun s => F (Real.exp s)) (G (Real.exp t)) t := by
    refine ((hT t ht).comp t (Real.hasDerivAt_exp t)).congr_deriv ?_
    rw [mul_right_comm, inv_mul_cancel₀ (Real.exp_pos t).ne', one_mul]
  have h1 (t : ℝ) (ht : T ≤ t) : ∃ s, t ≤ s ∧ G (Real.exp s) = F (Real.exp (t + 1)) - F (Real.exp t) := by
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun s => F (Real.exp s)) (fun s => G (Real.exp s)) (lt_add_one t)
      (fun s hs => (h s (ht.trans hs.1)).continuousAt.continuousWithinAt) fun s hs => h s (ht.trans hs.1.le)
    exact ⟨s, hs.1.le, by simpa using he⟩
  choose! s hs he using h1
  have h2 : Tendsto s atTop atTop := tendsto_atTop_mono' _ ((eventually_ge_atTop T).mono hs) tendsto_id
  have h3 := (hG.comp Real.tendsto_exp_atTop).comp h2
  have h4 := ((hF.comp Real.tendsto_exp_atTop).comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub (hF.comp Real.tendsto_exp_atTop)
  rw [sub_self] at h4
  exact tendsto_nhds_unique (h3.congr' ((eventually_ge_atTop T).mono he)) h4

end Phi44Eps.Proofs.FixedStationary
