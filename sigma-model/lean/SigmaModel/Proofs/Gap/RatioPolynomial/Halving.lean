module

public import SigmaModel.Defs.Gap.Annulus

/-!
# Finitely many halvings

Target: `GapRatioPolynomial`, P2:L6031–6033. The one-step contraction of the rare mass
(P2:L6025) is iterated until the exponent drops to the logarithmic scale `σ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapRatioPolynomial

open Gap

variable {I Y : Type*} [MeasurableSpace Y]

theorem rareBound_mono {π ρ : Measure (I → Y)} {Z : Finset I} {s s' : ℝ} {p p' : ℝ≥0∞}
    (h : rareBound π ρ Z s p) (hs : s ≤ s') (hp : p ≤ p') : rareBound π ρ Z s' p' :=
  fun E hE hρ => (h E hE (hρ.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (neg_le_neg hs))))).trans hp

/-- `ring l b` is the set of `b` layers starting at depth `l`; each step removes the same
number of layers at both ends. The window is `[lo, hi]` and at least `lo` layers remain. -/
theorem rareBound_iterate (π ρ : Measure (I → Y)) (ring : ℕ → ℕ → Finset I)
    {lo hi : ℕ} {B σ top : ℝ} {δ : ℝ≥0∞} (hB : 0 < B) (hσ : 1 ≤ σ)
    (step : ∀ l b : ℕ, lo ≤ l → l + b ≤ hi → lo ≤ b → ∀ s, σ ≤ s → s ≤ top →
      ∃ k : ℕ, 2 * k < b ∧ (k : ℝ) ≤ B * (s + 1) ∧
        ∀ p, rareBound π ρ (ring l b) s p →
          rareBound π ρ (ring (l + k) (b - 2 * k)) (s / 2) (p + δ))
    (n : ℕ) : ∀ (l b : ℕ) (s : ℝ) (p : ℝ≥0∞), lo ≤ l → l + b ≤ hi → 0 ≤ s → s ≤ top →
      (lo : ℝ) + 8 * B * s ≤ b → s ≤ 2 ^ n * σ → rareBound π ρ (ring l b) s p →
      ∃ l' b', lo ≤ l' ∧ l' + b' ≤ hi ∧ lo ≤ b' ∧
        rareBound π ρ (ring l' b') σ (p + n * δ) := by
  induction n with
  | zero =>
    intro l b s p hl hlb hs0 _ hb hsn h
    rw [pow_zero, one_mul] at hsn
    have hlob : (lo : ℝ) ≤ b := le_trans (le_add_of_nonneg_right (by positivity)) hb
    exact ⟨l, b, hl, hlb, by exact_mod_cast hlob,
      rareBound_mono h hsn le_self_add⟩
  | succ n ih =>
    intro l b s p hl hlb hs0 hst hb hsn h
    have hlob : (lo : ℝ) ≤ b := le_trans (le_add_of_nonneg_right (by positivity)) hb
    have hlobn : lo ≤ b := by exact_mod_cast hlob
    by_cases hs : s ≤ σ
    · exact ⟨l, b, hl, hlb, hlobn, rareBound_mono h hs le_self_add⟩
    have hs' : σ ≤ s := (not_le.mp hs).le
    obtain ⟨k, hk, hkB, hstep⟩ := step l b hl hlb hlobn s hs' hst
    have hcast : ((b - 2 * k : ℕ) : ℝ) = b - 2 * k := by
      rw [Nat.cast_sub hk.le]
      push_cast
      ring
    have hb' : (lo : ℝ) + 8 * B * (s / 2) ≤ ((b - 2 * k : ℕ) : ℝ) := by
      rw [hcast]
      nlinarith [mul_le_mul_of_nonneg_left (hσ.trans hs') hB.le]
    have hsn' : s / 2 ≤ 2 ^ n * σ := by
      rw [pow_succ] at hsn
      linarith
    obtain ⟨l', b', h1, h2, h3, h4⟩ := ih (l + k) (b - 2 * k) (s / 2) (p + δ)
      (by omega) (by omega) (by linarith) (by linarith) hb' hsn' (hstep p h)
    refine ⟨l', b', h1, h2, h3, rareBound_mono h4 le_rfl (le_of_eq ?_)⟩
    push_cast
    ring

end SigmaModel.GapRatioPolynomial
