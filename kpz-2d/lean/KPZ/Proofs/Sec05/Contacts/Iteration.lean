module

public import KPZ.Statements.Sec05.Contacts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric oscillation iteration

The exponent in the proof of Lemma 5.7 is the quotient of the logarithms of
the contraction and the scale. Passing from geometric scales to arbitrary
radii costs one inverse contraction.
-/

open Metric Set

namespace KPZ.Contacts

/-- Smaller positive radii give smaller contact cylinders. -/
public theorem contact_cylinder_mono {k : ℕ} (y₀ : Fin k → Plane)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    contactCylinder s y₀ ⊆ contactCylinder r y₀ := by
  apply Set.prod_mono
  · exact Ioc_subset_Ioc_left (neg_le_neg (pow_le_pow_left₀ hs.le hsr 2))
  · exact prod_mono (pi_mono fun j _ => ball_subset_ball hsr)
      (prod_mono (ball_subset_ball hsr) (ball_subset_ball hsr))

/-- A monotone oscillation with a uniform contraction on a geometric scale has power decay. -/
public theorem contact_oscillation_iteration {θ γ r : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hr : 0 < r)
    {B : ℝ → ℝ} (hB : 0 ≤ B r) (hmono : MonotoneOn B (Ioc 0 r))
    (hstep : ∀ t ∈ Ioc 0 r, B (θ * t) ≤ γ * B t)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    B s ≤ γ⁻¹ * (s / r) ^ (Real.log γ / Real.log θ) * B r := by
  let ω := Real.log γ / Real.log θ
  have hω : 0 < ω := div_pos_of_neg_of_neg (Real.log_neg hγ₀ hγ₁) (Real.log_neg hθ₀ hθ₁)
  have he : θ ^ ω = γ := by
    rw [Real.rpow_def_of_pos hθ₀]
    have hn := (Real.log_neg hθ₀ hθ₁).ne
    rw [show Real.log θ * ω = Real.log γ by dsimp [ω]; field_simp, Real.exp_log hγ₀]
  have hpow (n : ℕ) : γ ^ n = (θ ^ n) ^ ω := by
    calc
      γ ^ n = (θ ^ ω) ^ n := congrArg (fun x : ℝ => x ^ n) he.symm
      _ = θ ^ (ω * (n : ℝ)) := (Real.rpow_mul_natCast hθ₀.le ω n).symm
      _ = (θ ^ n) ^ ω := by rw [mul_comm, Real.rpow_natCast_mul hθ₀.le]
  have hm (n : ℕ) : θ ^ n * r ∈ Ioc 0 r :=
    ⟨mul_pos (pow_pos hθ₀ _) hr, mul_le_of_le_one_left hr.le (pow_le_one₀ hθ₀.le hθ₁.le)⟩
  have hit (n : ℕ) : B (θ ^ n * r) ≤ γ ^ n * B r := by
    induction n with
    | zero => simp only [pow_zero, one_mul, le_refl]
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (hstep _ (hm n)).trans (mul_le_mul_of_nonneg_left ih hγ₀.le)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hs hr) hθ₁
  let hfound : ∃ n : ℕ, θ ^ n < s / r := ⟨N, hN⟩
  let m := Nat.find hfound
  have hm₀ : m ≠ 0 := by
    intro hz
    have hh := Nat.find_spec hfound
    rw [← show m = Nat.find hfound from rfl, hz, pow_zero] at hh
    exact (not_lt_of_ge ((div_le_one₀ hr).mpr hsr)) hh
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
  have hsn : s / r ≤ θ ^ n := by
    apply le_of_not_gt
    exact Nat.find_min hfound (by omega : n < Nat.find hfound)
  have hns : θ ^ (n + 1) < s / r := by
    change θ ^ n.succ < s / r
    exact hn ▸ Nat.find_spec hfound
  have hz : γ ^ (n + 1) ≤ (s / r) ^ ω :=
    (hpow _).trans_le (Real.rpow_le_rpow (pow_nonneg hθ₀.le _) hns.le hω.le)
  have hc : γ ^ n ≤ γ⁻¹ * (s / r) ^ ω := by
    rw [pow_succ'] at hz
    rw [inv_mul_eq_div, le_div_iff₀ hγ₀, mul_comm]
    exact hz
  calc
    B s ≤ B (θ ^ n * r) := hmono ⟨hs, hsr⟩ (hm n) ((div_le_iff₀ hr).mp hsn)
    _ ≤ γ ^ n * B r := hit n
    _ ≤ γ⁻¹ * (s / r) ^ ω * B r := mul_le_mul_of_nonneg_right hc hB

end KPZ.Contacts
