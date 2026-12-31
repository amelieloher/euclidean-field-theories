module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The derivative of a midpoint convex function increases

For the function `c(t) = 𝔼[F(φ(0)) F(φ(t))] = |e^{t𝓛/2} F|²` of a reversible dynamics `2 c(s+t) ≤ c(2s) + c(2t)`. So `-c'` does not increase, and a bound `-c'(t) ≤ N e^{-λt}` for small `t` gives `-c' ≤ N` at all
times, for every sign of `λ`. This replaces the first moment of the spectral measure in the proof of Lemma 15.7 (paper `paper/phi44eps.tex`, lines 5740 and 5750).
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.Correlation

variable {c c' : ℝ → ℝ}

private theorem difference_mono (hc : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 2 * c (s + t) ≤ c (2 * s) + c (2 * t)) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (j : ℕ) :
    c (a + δ) - c a ≤ c (a + j * δ + δ) - c (a + j * δ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hb : 0 ≤ a + j * δ := by positivity
    have h := hc ((a + j * δ) / 2) ((a + j * δ + δ + δ) / 2) (by positivity) (by positivity)
    rw [show (a + j * δ) / 2 + (a + j * δ + δ + δ) / 2 = a + j * δ + δ by ring, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero] at h
    rw [show a + ((j + 1 : ℕ) : ℝ) * δ = a + j * δ + δ by push_cast; ring]
    linarith only [ih, h]

private theorem deriv_mono (hc : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 2 * c (s + t) ≤ c (2 * s) + c (2 * t)) (hd : ∀ t, 0 < t → HasDerivAt c (c' t) t) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) : c' s ≤ c' t := by
  let δ : ℕ → ℝ := fun k => (t - s) / (k + 1)
  have hδ (k : ℕ) : 0 < δ k := div_pos (sub_pos.2 hst) k.cast_add_one_pos
  have hlim : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t - s), .of_forall fun k => (hδ k).ne'⟩
  refine le_of_tendsto_of_tendsto' ((hasDerivAt_iff_tendsto_slope_zero.1 (hd s hs)).comp hlim) ((hasDerivAt_iff_tendsto_slope_zero.1 (hd t (hs.trans hst))).comp hlim)
    fun k => ?_
  have h := difference_mono hc hs.le (hδ k).le (k + 1)
  have e : s + ((k + 1 : ℕ) : ℝ) * δ k = t := by
    have : (k : ℝ) + 1 ≠ 0 := k.cast_add_one_ne_zero
    simp only [δ]
    push_cast
    rw [mul_div_cancel₀ _ this]
    ring
  rw [e] at h
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 (hδ k).le)

/-- A bound for `-c'` at small times holds at all times. -/
theorem neg_deriv_le (hc : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 2 * c (s + t) ≤ c (2 * s) + c (2 * t)) (hd : ∀ t, 0 < t → HasDerivAt c (c' t) t) {N lam : ℝ}
    (hb : ∀ t, 0 < t → -c' t ≤ N * Real.exp (-lam * t)) {t : ℝ} (ht : 0 < t) : -c' t ≤ N := by
  have hlim : Tendsto (fun s : ℝ => N * Real.exp (-lam * s)) (𝓝[>] 0) (𝓝 N) := by
    have h : Continuous fun s : ℝ => N * Real.exp (-lam * s) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact (neg_le_neg (deriv_mono hc hd hs.1 hs.2)).trans (hb s hs.1)

end Phi44Eps.Proofs.Correlation
