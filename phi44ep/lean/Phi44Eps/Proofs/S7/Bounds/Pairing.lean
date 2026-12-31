module

public import Phi44Eps.Proofs.S7.Bounds.Slow
public import Phi44Eps.Proofs.S7.Norms.Family
import Phi44Eps.Proofs.S7.Compare.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The derivative of an integral, and the comparison with a power of the coupling

Paper `paper/phi44eps.tex`, lines 2092–2108 and 2159. `exists_compare` is Lemma 7.9 with `a = 1/4` and the weight `w = g_R^j`, which satisfies the second condition of (e.flow.compare) by (e.flow.slow).
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Present

/-- The derivative of `∑ₓ E_r(x) F(x)` if `F` is bounded by the weight of the family. -/
theorem hasDerivAt_pairing {X : Type} {R C : ℝ} {ω : X → ℝ} {E : ℝ → X → ℝ} {D F : X → ℝ} (h : NormFlow.LipFamily R ω E) (hd : ∀ x, HasDerivAt (fun r => E r x) (D x) R)
    (hF : ∀ x, |F x| ≤ C * ω x) (hC : 0 ≤ C) :
    (Summable fun x => E R x * F x) ∧ (Summable fun x => D x * F x) ∧ HasDerivAt (fun r => ∑' x, E r x * F x) (∑' x, D x * F x) R := by
  obtain ⟨M, hM, h⟩ := h
  have hE : ∀ᶠ r in 𝓝 R, ∀ x, ‖E r x * F x‖ ≤ C * M x := h.mono fun r h x => by
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |E r x| * (C * ω x) := mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
      _ = C * (|E r x| * ω x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h x).1 hC
  have hs : ∀ᶠ r in 𝓝 R, Summable fun x => E r x * F x := hE.mono fun r h => Summable.of_norm_bounded (hM.mul_left C) h
  have hq : ∀ᶠ r in 𝓝[≠] R, ∀ x, ‖slope (fun r => E r x) R r * F x‖ ≤ C * M x := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h hr x
    have h0 : 0 < |r - R| := abs_pos.2 (sub_ne_zero.2 hr)
    have h1 : |slope (fun r => E r x) R r| * ω x ≤ M x := by
      rw [slope_def_field, abs_div, div_mul_eq_mul_div, div_le_iff₀ h0, mul_comm (M x)]
      exact (h x).2
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |slope (fun r => E r x) R r| * (C * ω x) := mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
      _ = C * (|slope (fun r => E r x) R r| * ω x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC
  have ht (x : X) : Tendsto (fun r => slope (fun r => E r x) R r * F x) (𝓝[≠] R) (𝓝 (D x * F x)) :=
    (hasDerivAt_iff_tendsto_slope.1 (hd x)).mul_const _
  have hD (x : X) : ‖D x * F x‖ ≤ C * M x := le_of_tendsto (ht x).norm (hq.mono fun r h => h x)
  refine ⟨hs.self_of_nhds, Summable.of_norm_bounded (hM.mul_left C) hD, hasDerivAt_iff_tendsto_slope.2 ?_⟩
  refine (tendsto_tsum_of_dominated_convergence (hM.mul_left C) ht hq).congr' ?_
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with r hr
  rw [slope_def_field, ← hr.tsum_sub hs.self_of_nhds, ← tsum_div_const]
  exact tsum_congr fun x => by rw [slope_def_field]; ring

/-- A power is bounded by an exponential. -/
theorem pow_le_exp {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (k : ℕ) : t ^ k ≤ k.factorial / c ^ k * Real.exp (c * t) := by
  have h := Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le ht) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- An upper right derivative that is at most a larger number. -/
theorem upperRight_mono {u : ℝ → ℝ} {R c d : ℝ} (h : UpperRightDerivLE u R c) (hcd : c ≤ d) : UpperRightDerivLE u R d := fun c' hc' => h c' (hcd.trans_lt hc')

/-- The comparison with a power of the present coupling. -/
theorem exists_compare (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {θ r₀ ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, θ ≤ 1 → 1 ≤ r₀ → InRange θ r₀ ε g lam R₁ →
    ∀ (u : ℝ → ℝ) (K b : ℝ), 0 ≤ K → 0 ≤ b →
      (∀ R ∈ Set.Icc r₀ R₁, 0 ≤ u R ∧ ContinuousAt u R ∧ UpperRightDerivLE u R (R⁻¹ * (-(1 / 4) * u R + b * runningCoupling ε g lam R ^ j))) →
      u r₀ ≤ K * runningCoupling ε g lam r₀ ^ j → ∀ R ∈ Set.Icc r₀ R₁, u R ≤ C * (K + 8 * b) * runningCoupling ε g lam R ^ j := by
  obtain ⟨C, hC, hslow⟩ := exists_slow j
  refine ⟨C, hC, fun {θ r₀ ε g lam R₁} hθ h1 hh u K b hK hb hu hstart R hR => ?_⟩
  have hr0 : 0 < r₀ := one_pos.trans_le h1
  have hrun (t : ℝ) (ht : t ∈ Set.Icc r₀ R₁) := runningEquations ε g lam t hh.param (hr0.trans_le ht.1) (hh.strip t ht).1
  have hpos (t : ℝ) (ht : t ∈ Set.Icc r₀ R₁) : 0 < runningCoupling ε g lam t ^ j := pow_pos (hrun t ht).1.coupling_pos j
  have h := flowComparison (1 / 4) b C r₀ R₁ u (fun t => runningCoupling ε g lam t ^ j) (by norm_num) hb hC hr0
    (fun t ht => (hu t ht).2.1.continuousWithinAt) (fun t ht => ((hrun t ht).2.2.2.2.2.2.continuousAt.pow j).continuousWithinAt)
    (fun t ht => ⟨(hu t ht).1, hpos t ht⟩) (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).2.2)
    (fun r t hr hrt ht => by
      have := hslow hθ h1 hh r t hr hrt ht
      norm_num at this ⊢
      exact this) R hR
  have hR0 : 0 < R := hr0.trans_le hR.1
  have hmem : r₀ ∈ Set.Icc r₀ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  have h2 : u r₀ / runningCoupling ε g lam r₀ ^ j ≤ K := (div_le_iff₀ (hpos _ hmem)).2 hstart
  have h3 : (r₀ / R) ^ (1 / 4 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (div_nonneg hr0.le hR0.le) ((div_le_one hR0).2 hR.1) (by norm_num)
  have h4 : 0 ≤ u r₀ / runningCoupling ε g lam r₀ ^ j := div_nonneg (hu _ hmem).1 (hpos _ hmem).le
  have h5 : (r₀ / R) ^ (1 / 4 / 2 : ℝ) * (u r₀ / runningCoupling ε g lam r₀ ^ j) ≤ K := (mul_le_of_le_one_left h4 h3).trans h2
  rw [div_le_iff₀ (hpos R hR)] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)) (hpos R hR).le)
  linarith

end Phi44Eps.Proofs.Present
