module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integration of the power bounds in the proof of Theorem B (lines 2646–2662). -/

public section

open Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.TheoremB

theorem ratio_power_deriv {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (p : ℝ) :
    HasDerivAt (fun t : ℝ => (t / L) ^ p) (r⁻¹ * (p * (r / L) ^ p)) r := by
  have h := ((hasDerivAt_id r).div_const L).rpow_const (p := p) (Or.inl (div_pos hr hL).ne')
  refine h.congr_deriv ?_
  rw [id, Real.rpow_sub_one (div_pos hr hL).ne']
  field_simp

/-- The comparison for a differential inequality on a finite interval. -/
theorem power_barrier {f : ℝ → ℝ} {a s p B L r₀ r₁ : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hB : 0 < B) (hs : 4 * s < B) (hap : a + 1 / 4 ≤ p)
    (h0 : f r₀ ≤ B * (r₀ / L) ^ p)
    (h : ∀ r ∈ Icc r₀ r₁, ∃ d, HasDerivAt f (r⁻¹ * d) r ∧ d ≤ a * f r + s * (r / L) ^ p)
    (hr₁ : r₀ ≤ r₁) : f r₁ ≤ B * (r₁ / L) ^ p := by
  choose! d hd hle using h
  have hpow (r : ℝ) (hr : r₀ ≤ r) := ratio_power_deriv hL (hr₀.trans_le hr) p
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := r₀) (b := r₁) (f := f) (f' := fun r => r⁻¹ * d r)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) (fun r hr => (hd r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
    (B := fun r => B * (r / L) ^ p) (B' := fun r => B * (r⁻¹ * (p * (r / L) ^ p))) h0
    (fun r hr => ((hpow r hr.1).const_mul B).continuousAt.continuousWithinAt)
    (fun r hr => ((hpow r hr.1).const_mul B).hasDerivWithinAt) fun r hr he => ?_
  · exact key ⟨hr₁, le_rfl⟩
  · have hrp := hr₀.trans_le hr.1
    have ht := Real.rpow_pos_of_pos (div_pos hrp hL) p
    rw [mul_left_comm]
    apply mul_lt_mul_of_pos_left _ (inv_pos.2 hrp)
    have h1 := hle r ⟨hr.1, hr.2.le⟩
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_right hap (mul_pos hB ht).le
    have h3 := mul_lt_mul_of_pos_right hs ht
    linarith

private theorem abs_increment {f G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ r ∈ Icc a b, ∃ d e, HasDerivAt f d r ∧ HasDerivAt G e r ∧ |d| ≤ e) :
    |f b - f a| ≤ G b - G a := by
  have hm : MonotoneOn (fun r => G r - f r) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro r hr
      obtain ⟨d, e, hd, he, -⟩ := h r hr
      exact (he.sub hd).continuousAt.continuousWithinAt
    · intro r hr
      obtain ⟨d, e, hd, he, -⟩ := h r (interior_subset hr)
      exact (he.sub hd).differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨d, e, hd, he, hde⟩ := h r (interior_subset hr)
      rw [(he.fun_sub hd).deriv]
      linarith [le_abs_self d]
  have hp : MonotoneOn (fun r => G r + f r) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro r hr
      obtain ⟨d, e, hd, he, -⟩ := h r hr
      exact (he.add hd).continuousAt.continuousWithinAt
    · intro r hr
      obtain ⟨d, e, hd, he, -⟩ := h r (interior_subset hr)
      exact (he.add hd).differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨d, e, hd, he, hde⟩ := h r (interior_subset hr)
      rw [(he.fun_add hd).deriv]
      linarith [neg_le_abs d]
  have h1 := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hp ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Integrating a derivative bounded on the two sides of the observation length. -/
theorem increment_to_limit {f : ℝ → ℝ} {v A L r₀ : ℝ} (hA : 0 ≤ A) (hr₀ : 0 < r₀) (hL : r₀ ≤ L)
    (hlim : Tendsto f atTop (𝓝 v))
    (hshort : ∀ r ∈ Icc r₀ L, ∃ d, HasDerivAt f (r⁻¹ * d) r ∧ |d| ≤ A * (r / L))
    (hlong : ∀ r ≥ L, ∃ d, HasDerivAt f (r⁻¹ * d) r ∧ |d| ≤ A * (r / L) ^ (-(1 / 2 : ℝ))) :
    |v - f r₀| ≤ 3 * A := by
  have hL0 := hr₀.trans_le hL
  have h1 : |f L - f r₀| ≤ A := by
    have h := abs_increment (f := f) (G := fun r => A * (r / L)) hL fun r hr => by
      obtain ⟨d, hd, hde⟩ := hshort r hr
      have hr0 := hr₀.trans_le hr.1
      refine ⟨_, _, hd, ((hasDerivAt_id r).div_const L).const_mul A, ?_⟩
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hr0.le)]
      refine (mul_le_mul_of_nonneg_left hde (inv_nonneg.2 hr0.le)).trans_eq ?_
      field_simp
    rw [div_self hL0.ne', mul_one] at h
    linarith [mul_nonneg hA (div_nonneg hr₀.le hL0.le)]
  have h2 (r : ℝ) (hr : L ≤ r) : |f r - f L| ≤ 2 * A := by
    have h := abs_increment (f := f) (G := fun t => -(2 * A) * (t / L) ^ (-(1 / 2 : ℝ))) hr fun t ht => by
      obtain ⟨d, hd, hde⟩ := hlong t ht.1
      have ht0 := hL0.trans_le ht.1
      refine ⟨_, _, hd, (ratio_power_deriv hL0 ht0 (-(1 / 2 : ℝ))).const_mul (-(2 * A)), ?_⟩
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 ht0.le)]
      refine (mul_le_mul_of_nonneg_left hde (inv_nonneg.2 ht0.le)).trans_eq ?_
      ring
    rw [div_self hL0.ne', Real.one_rpow, mul_one] at h
    linarith [mul_nonneg (show 0 ≤ 2 * A by positivity) (Real.rpow_nonneg (div_nonneg (hL0.trans_le hr).le hL0.le) (-(1 / 2 : ℝ)))]
  have h3 : |v - f L| ≤ 2 * A := le_of_tendsto ((hlim.sub_const _).abs) ((eventually_ge_atTop L).mono h2)
  calc |v - f r₀| = |(v - f L) + (f L - f r₀)| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans (by linarith)

end Phi44Eps.Proofs.TheoremB
