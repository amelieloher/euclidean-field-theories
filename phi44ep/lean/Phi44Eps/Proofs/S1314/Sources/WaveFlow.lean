module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.S1314.ResponseCoefficient.System
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The equation for the transform at zero source, for real functions

Paper `paper/phi44eps.tex`, lines 5211–5236. If the transforms `t`, `i` at the momentum `p` and `t₀`, `i₀` at `0` solve the linear equations of zero source, then `ϑ = t₀/i₀` and `(t - ϑ i)/i₀` solve (e.therm.vartheta) and the equation above (e.therm.second)
(`hasDerivAt_quotient`). The bound (e.therm.second) follows with a barrier (`wave_barrier`).
-/

public section

open Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

/-- The equations for `ϑ = t₀/i₀` and `(t - ϑ i)/i₀`. -/
theorem hasDerivAt_quotient {t i t₀ i₀ : ℝ → ℝ} {R a b a₀ b₀ k k₀ : ℝ} (h0 : i₀ R ≠ 0) (ht : HasDerivAt t (R⁻¹ * (a / 2 + 2 * k * t R)) R) (hi : HasDerivAt i (R⁻¹ * (b / 2 + 2 * k * i R)) R)
    (ht₀ : HasDerivAt t₀ (R⁻¹ * (a₀ / 2 + 2 * k₀ * t₀ R)) R) (hi₀ : HasDerivAt i₀ (R⁻¹ * (b₀ / 2 + 2 * k₀ * i₀ R)) R) :
    HasDerivAt (fun S => t₀ S / i₀ S) (R⁻¹ * ((a₀ - t₀ R / i₀ R * b₀) / (2 * i₀ R))) R ∧
    HasDerivAt (fun S => (t S - t₀ S / i₀ S * i S) / i₀ S) (R⁻¹ * ((2 * k - 2 * k₀ - b₀ / (2 * i₀ R)) * ((t R - t₀ R / i₀ R * i R) / i₀ R) +
      (((a - t₀ R / i₀ R * b) - (a₀ - t₀ R / i₀ R * b₀)) / (2 * i₀ R) - (a₀ - t₀ R / i₀ R * b₀) / (2 * i₀ R) * ((i R - i₀ R) / i₀ R)))) R := by
  have h1 : HasDerivAt (fun S => t₀ S / i₀ S) (R⁻¹ * ((a₀ - t₀ R / i₀ R * b₀) / (2 * i₀ R))) R := by
    refine (ht₀.div hi₀ h0).congr_deriv ?_
    field_simp
    ring
  refine ⟨h1, ((ht.sub (h1.mul hi)).div hi₀ h0).congr_deriv ?_⟩
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

/-- `(x)²(1+x)²`. -/
@[expose] noncomputable def growth (x : ℝ) : ℝ := x ^ 2 * (1 + x) ^ 2

theorem growth_nonneg (x : ℝ) : 0 ≤ growth x := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem hasDerivAt_damp {r S b : ℝ} (hr : 0 < r) (hS : 0 < S) : HasDerivAt (fun S => (r / S) ^ b) (S⁻¹ * (-(b * (r / S) ^ b))) S := by
  have hq : 0 < r / S := div_pos hr hS
  have h1 : HasDerivAt (fun S : ℝ => r / S) (-(r / S ^ 2)) S := by
    refine ((hasDerivAt_inv hS.ne').const_mul r).congr_deriv ?_
    field_simp
  refine (h1.rpow_const (p := b) (Or.inl hq.ne')).congr_deriv ?_
  rw [Real.rpow_sub hq, Real.rpow_one]
  field_simp

/-- The bound (e.therm.second) for one momentum. -/
theorem wave_barrier {f c E : ℝ → ℝ} {r R b y m K K' : ℝ} (hr : 0 < r) (hb : b ≤ 1) (hy : 0 < y) (hm : 0 < m) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hfc : ContinuousOn f (Icc r R))
    (hf : ∀ S ∈ Ioc r R, HasDerivAt f (S⁻¹ * (c S * f S + E S)) S) (hc : ∀ S ∈ Ioc r R, c S ≤ 1 / 2) (hE : ∀ S ∈ Ioc r R, |E S| ≤ K * m * (r / S) ^ b * growth (S * y))
    (h0 : |f r| ≤ K' * m * growth (r * y)) {S : ℝ} (hS : S ∈ Icc r R) : |f S| ≤ (2 * K + K' + 1) * m * (r / S) ^ b * growth (S * y) := by
  have hrR : r ≤ R := hS.1.trans hS.2
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * K + K' + 1 := ⟨_, rfl⟩
  rw [← hA]
  have hgr {S : ℝ} (hS : 0 < S) : 0 < growth (S * y) := by unfold growth; positivity
  have hpw {S : ℝ} (hS : 0 < S) : 0 < (r / S) ^ b := Real.rpow_pos_of_pos (div_pos hr hS) _
  have hinit : |f r| < A * m * (r / r) ^ b * growth (r * y) := by
    refine h0.trans_lt ?_
    rw [div_self hr.ne', Real.one_rpow, mul_one]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hm) (hgr hr)
  have hhd {S : ℝ} (hS : 0 < S) : HasDerivAt (fun S => A * m * (r / S) ^ b * growth (S * y)) (S⁻¹ * (A * m * (r / S) ^ b * ((2 - b) * growth (S * y) + 2 * (S * y) ^ 3 * (1 + S * y)))) S := by
    have h1 : HasDerivAt (fun S => S * y) y S := by simpa using (hasDerivAt_id S).mul_const y
    have h2 : HasDerivAt (fun S => growth (S * y)) (S⁻¹ * (2 * growth (S * y) + 2 * (S * y) ^ 3 * (1 + S * y))) S := by
      refine ((h1.pow 2).mul ((h1.const_add 1).pow 2)).congr_deriv ?_
      simp only [Pi.pow_apply, growth]
      field_simp
      ring
    refine (((hasDerivAt_damp (b := b) hr hS).const_mul (A * m)).mul h2).congr_deriv ?_
    ring
  rcases hS.1.eq_or_lt with h | hrS
  · rw [← h]
    exact hinit.le
  -- start a little after `r`
  have hcont : ContinuousOn (fun S => A * m * (r / S) ^ b * growth (S * y) - |f S|) (Icc r R) := ContinuousOn.sub (fun S hS => (hhd (hr.trans_le hS.1)).continuousAt.continuousWithinAt) hfc.abs
  have hev : ∀ᶠ t in 𝓝[>] r, 0 < A * m * (r / t) ^ b * growth (t * y) - |f t| := by
    have h1 := (hcont r ⟨le_rfl, hrR⟩).mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT (hrS.trans_le hS.2)))
    exact h1.eventually (lt_mem_nhds (sub_pos.2 hinit))
  obtain ⟨t, ht, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT hrS)).exists
  have ht0 : 0 < t := hr.trans ht1
  have mem {u : ℝ} (hu : u ∈ Icc t S) : u ∈ Ioc r R := ⟨ht1.trans_le hu.1, hu.2.trans hS.2⟩
  refine ResponseWave.abs_le_barrier (r := t) (R := S) (h := fun S => A * m * (r / S) ^ b * growth (S * y)) (c := c) (E := E) ht0 (fun u hu => hf u (mem hu)) (fun u hu => hhd (ht0.trans_le hu.1)) (sub_pos.1 ht).le (fun u hu => ?_) S ⟨ht2.le, le_rfl⟩
  have hu0 := ht0.trans_le hu.1
  have p1 := mul_pos (mul_pos hm (hpw hu0)) (hgr hu0)
  have p2 : 0 ≤ A * m * (r / u) ^ b * (2 * (u * y) ^ 3 * (1 + u * y)) := by
    have := (hpw hu0).le
    have : 0 ≤ A := by rw [hA]; positivity
    positivity
  have p3 : 0 ≤ A * m * (r / u) ^ b * growth (u * y) := by
    have : 0 ≤ A := by rw [hA]; positivity
    have := mul_nonneg this p1.le
    linarith
  have e1 := hE u (mem hu)
  have e2 := mul_le_mul_of_nonneg_right (hc u (mem hu)) p3
  have e3 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 - b) p3
  have e4 : A * m * (r / u) ^ b * growth (u * y) = (2 * K + K' + 1) * (m * (r / u) ^ b * growth (u * y)) := by rw [hA]; ring
  have e5 := mul_nonneg hK' p1.le
  calc |E u| + c u * (A * m * (r / u) ^ b * growth (u * y)) ≤ K * m * (r / u) ^ b * growth (u * y) + 1 / 2 * (A * m * (r / u) ^ b * growth (u * y)) := add_le_add e1 e2
    _ < A * m * (r / u) ^ b * growth (u * y) := by linarith
    _ ≤ (2 - b) * (A * m * (r / u) ^ b * growth (u * y)) + A * m * (r / u) ^ b * (2 * (u * y) ^ 3 * (1 + u * y)) := by linarith
    _ = _ := by ring

/-- The change of a function whose rate is at most `K (r/S)^b`. -/
theorem abs_sub_le_of_damp {f v : ℝ → ℝ} {r R b K : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hb : 0 < b) (hfc : ContinuousOn f (Icc r R)) (hf : ∀ S ∈ Ioo r R, HasDerivAt f (S⁻¹ * v S) S) (hv : ∀ S ∈ Ioo r R, |v S| ≤ K * (r / S) ^ b) (hK : 0 ≤ K) :
    |f R - f r| ≤ K / b := by
  have hd {S : ℝ} (hS : S ∈ Ioo r R) : HasDerivAt (fun S => K / b * (r / S) ^ b) (-(S⁻¹ * (K * (r / S) ^ b))) S := by
    refine ((hasDerivAt_damp (b := b) hr (hr.trans hS.1)).const_mul (K / b)).congr_deriv ?_
    field_simp
  have hcd : ContinuousOn (fun S => K / b * (r / S) ^ b) (Icc r R) := fun S hS => ((hasDerivAt_damp (b := b) hr (hr.trans_le hS.1)).const_mul (K / b)).continuousAt.continuousWithinAt
  have key (f v : ℝ → ℝ) (hfc : ContinuousOn f (Icc r R)) (hf : ∀ S ∈ Ioo r R, HasDerivAt f (S⁻¹ * v S) S) (hv : ∀ S ∈ Ioo r R, v S ≤ K * (r / S) ^ b) : f R - f r ≤ K / b := by
    have h1 : AntitoneOn (fun S => f S + K / b * (r / S) ^ b) (Icc r R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc r R) (hfc.add hcd) (fun S hS => ?_) fun S hS => ?_
      · rw [interior_Icc] at hS
        exact ((hf S hS).add (hd hS)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hS
        have h1 : HasDerivAt (fun S => f S + K / b * (r / S) ^ b) _ S := (hf S hS).add (hd hS)
        rw [h1.deriv, ← sub_eq_add_neg, ← mul_sub]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hr.trans hS.1).le) (sub_nonpos.2 (hv S hS))
    have h2 := h1 ⟨le_rfl, hrR⟩ ⟨hrR, le_rfl⟩ hrR
    have h3 : 0 ≤ K / b * (r / R) ^ b := mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hr.le (hr.le.trans hrR)) _)
    simp only [div_self hr.ne', Real.one_rpow, mul_one] at h2
    linarith
  refine abs_le'.2 ⟨key f v hfc hf fun S hS => (le_abs_self _).trans (hv S hS), ?_⟩
  have h1 := key (fun S => -f S) (fun S => -v S) hfc.neg (fun S hS => (hf S hS).neg.congr_deriv (by ring)) fun S hS => (neg_le_abs _).trans (hv S hS)
  linarith

end Phi44Eps.Proofs.SourceFlow
