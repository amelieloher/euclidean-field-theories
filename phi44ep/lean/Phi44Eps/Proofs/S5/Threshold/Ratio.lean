module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.S5.Interaction.Decay
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic

/-!
# The quotients `J_R(0,x)/J_∞(0,x)`

Paper `paper/phi44eps.tex`, line 1123. All these quotients, `x ≠ 0`, are less than one, and they tend to zero as `|x| → ∞`: `J_R` has exponential moments, and `J_∞(0,x) ≥ c|x|^{-3-α}`. So their supremum is
less than one. The masses are on the diagonal only and do not matter here.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Threshold

variable {ε : ℝ}

theorem cutInteraction_of_ne (ε lam : ℝ) (R : ℝ≥0∞) {x : Site} (hx : x ≠ 0) : cutInteraction ε lam R x = cutInteraction ε 0 R x := by
  rw [cutInteraction, cutInteraction, Interaction.interactionKernel_of_ne hx, Interaction.interactionKernel_of_ne hx]

/-- A power of `r ≥ 1` with exponent at least `-5` is at least `e^{-r}/120`. -/
private theorem exp_neg_le_rpow {r p : ℝ} (hr : 1 ≤ r) (hp : -5 ≤ p) : Real.exp (-r) / 120 ≤ r ^ p := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : r ^ (-5 : ℝ) ≤ r ^ p := Real.rpow_le_rpow_of_exponent_le hr hp
  refine le_trans ?_ h1
  have h2 := Real.pow_div_factorial_le_exp r hr0.le 5
  have h3 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h3, div_le_iff₀ (by norm_num)] at h2
  have h4 : r ^ (-5 : ℝ) = (r ^ 5)⁻¹ := by
    rw [Real.rpow_neg hr0.le]
    norm_cast
  rw [h4, Real.exp_neg, ← one_div, ← one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) h2

/-- Outside a finite set the quotients are at most `1/2`. -/
private theorem eventually_le_half (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ x : Site in cofinite, x ≠ 0 → cutInteraction ε 0 (ENNReal.ofReal R) x ≤ 1 / 2 * cutInteraction ε 0 ⊤ x := by
  obtain ⟨c, hc, C, hC⟩ := kineticKernelBounds
  obtain ⟨C', hC'⟩ := interactionDecay 1 R
  have hs := (hC' ε hε 0 1 R le_rfl hR le_rfl).1
  filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const (show (0 : ℝ) < c / 240 by positivity)] with x hx h0
  have hr := DynWeight.one_le_siteNorm h0
  have h1 : c * siteNorm x ^ (-3 - alphaExp ε) ≤ cutInteraction ε 0 ⊤ x := by
    refine ((hC ε hε).1 x h0).1.trans (le_of_eq ?_)
    simp [cutInteraction, interactionKernel, cutKernelTop]
  have h2 : cutInteraction ε 0 (ENNReal.ofReal R) x = interactionKernel ε 0 (cutKernel ε R) x := by
    simp [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le]
  simp only [h0, ite_false, one_mul] at hx
  rw [← lt_div_iff₀ (Real.exp_pos _), ← h2, div_eq_mul_inv, ← Real.exp_neg] at hx
  have h3 := mul_le_mul_of_nonneg_left (exp_neg_le_rpow (p := -3 - alphaExp ε) hr (by unfold alphaExp; linarith [hε.2])) hc.le
  linarith

/-- `θ_R < 1` (line 1123). -/
theorem exists_ratio (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 0 < R) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ x : Site, x ≠ 0 → cutInteraction ε 0 (ENNReal.ofReal R) x ≤ θ * cutInteraction ε 0 ⊤ x := by
  have hfin := eventually_cofinite.1 (eventually_le_half hε hR)
  have h1 : ∀ᶠ θ : ℝ in 𝓝 1, ∀ x ∈ hfin.toFinset, cutInteraction ε 0 (ENNReal.ofReal R) x < θ * cutInteraction ε 0 ⊤ x := by
    refine (eventually_all_finset _).2 fun x _ => ?_
    have hlim : Tendsto (fun θ : ℝ => θ * cutInteraction ε 0 ⊤ x) (𝓝 1) (𝓝 (1 * cutInteraction ε 0 ⊤ x)) := tendsto_id.mul_const _
    rw [one_mul] at hlim
    exact hlim.eventually_const_lt (Interaction.cutInteraction_lt hε 0 (ENNReal.ofReal_pos.2 hR) ENNReal.ofReal_lt_top x)
  obtain ⟨θ, ⟨h2, h3⟩, h4⟩ := (((h1.and (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] 1)).exists
  refine ⟨θ, by linarith, h4, fun x hx => ?_⟩
  by_cases h : x ∈ hfin.toFinset
  · exact (h2 x h).le
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    exact (h hx).trans (mul_le_mul_of_nonneg_right h3.le (Interaction.cutInteraction_pos hε 0 ENNReal.zero_lt_top hx).le)

end Phi44Eps.Proofs.Threshold
