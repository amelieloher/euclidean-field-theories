module

public import Phi44Eps.Statements.Foundations.FndB.GammaTwo
import Phi44Eps.Proofs.Foundations.GammaDigits.Moments
import Phi44Eps.Proofs.Foundations.GammaTwo.Square
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Certified digits for γ₂

At `paper/phi44eps.tex:409,8080`, the reported numerical value gives the
interval `[0.0463, 0.0464)`. Use the square representation, integrate six
terms of a geometric series exactly, and bound the nonnegative remainder.
-/

open MeasureTheory Set
open Phi44Eps.Proofs.GammaDigits

namespace Phi44Eps.Proofs

private theorem gammaDigits_cube_bounds {p : ℝ × ℝ} (hp : p ∈ outerSquare) :
    1 / 2 ≤ p.1 ^ 3 + p.2 ^ 3 ∧ p.1 ^ 3 + p.2 ^ 3 ≤ 2 := by
  obtain ⟨⟨hs₀, hs₁⟩, ⟨hu₀, hu₁⟩, hsu⟩ := hp
  have hc (s : ℝ) (hs : 0 ≤ s) : 3 * s ^ 2 - 1 ≤ 2 * s ^ 3 := by
    have h : 0 ≤ 2 * s + 1 := by positivity
    nlinarith only [mul_nonneg (sq_nonneg (s - 1)) h]
  have hs : p.1 ^ 3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hs₀ hs₁ 3
  have hu : p.2 ^ 3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hu₀ hu₁ 3
  exact ⟨by linarith only [hc p.1 hs₀, hc p.2 hu₀, hsu], by linarith only [hs, hu]⟩

private theorem gammaDigits_geometric_bounds {x : ℝ} (hx₀ : 1 / 2 ≤ x) (hx₁ : x ≤ 2) :
    lowerPolynomial x ≤ 1 / (1 + x) ∧
      1 / (1 + x) ≤ lowerPolynomial x + 2 / 2187 := by
  let r : ℝ := (5 / 4 - x) / (9 / 4)
  have hr : |r| ≤ 1 / 3 := by
    dsimp only [r]
    rw [abs_le]
    constructor <;> linarith only [hx₀, hx₁]
  have hd : 0 < 1 + x := by linarith only [hx₀]
  have hexact : 1 / (1 + x) = lowerPolynomial x + r ^ 6 / (1 + x) := by
    dsimp only [lowerPolynomial, r]
    field_simp [hd.ne']
    ring
  have hr₆ : r ^ 6 ≤ (1 / 3 : ℝ) ^ 6 :=
    (le_abs_self _).trans (by rw [← pow_abs]; exact pow_le_pow_left₀ (abs_nonneg r) hr 6)
  have hrem : r ^ 6 / (1 + x) ≤ 2 / 2187 := calc
    _ ≤ (1 / 3 : ℝ) ^ 6 / (1 + x) := div_le_div_of_nonneg_right hr₆ hd.le
    _ ≤ (1 / 3 : ℝ) ^ 6 / (3 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hx₀])
    _ = _ := by norm_num
  rw [hexact]
  exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_right hrem _⟩

public theorem gammaTwoDigits : GammaTwoDigits.Stmt := by
  let x : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 + p.2 ^ 3
  let P : ℝ × ℝ → ℝ := fun p => lowerPolynomial (x p)
  let G : ℝ × ℝ → ℝ := fun p => 1 / (1 + x p)
  have hP : IntegrableOn P outerSquare :=
    ContinuousOn.integrableOn_compact isCompact_outerSquare (by
      dsimp only [P, lowerPolynomial, x]
      fun_prop)
  have hG : IntegrableOn G outerSquare := by
    refine ContinuousOn.integrableOn_compact isCompact_outerSquare
      (continuousOn_const.div (by dsimp only [x]; fun_prop) fun p hp => ?_)
    have hx := (gammaDigits_cube_bounds hp).1
    change 1 + (p.1 ^ 3 + p.2 ^ 3) ≠ 0
    linarith only [hx]
  have hC : IntegrableOn (fun _ => (2 / 2187 : ℝ)) outerSquare :=
    ContinuousOn.integrableOn_compact isCompact_outerSquare continuousOn_const
  have hpoint (p : ℝ × ℝ) (hp : p ∈ outerSquare) :
      P p ≤ G p ∧ G p ≤ P p + 2 / 2187 :=
    let ⟨hx₀, hx₁⟩ := gammaDigits_cube_bounds hp
    gammaDigits_geometric_bounds hx₀ hx₁
  have hlo := setIntegral_mono_on hP hG isCompact_outerSquare.measurableSet
    fun p hp => (hpoint p hp).1
  have hhi := setIntegral_mono_on hG (hP.add hC) isCompact_outerSquare.measurableSet
    fun p hp => (hpoint p hp).2
  have hcint : (∫ _ : ℝ × ℝ in outerSquare, (2 / 2187 : ℝ)) = 2 / 2187 * (1 - Real.pi / 4) := by
    simpa only [mul_one, integral_outerSquare_one] using
      integral_const_mul (μ := volume.restrict outerSquare) (2 / 2187 : ℝ) (fun _ => 1)
  have hs : gammaTwo = 4 / 9 * ∫ p in outerSquare, G p := by
    simpa only [GammaTwoSquare.Stmt, outerSquare, G, x, add_assoc] using gammaTwoSquare
  change (∫ p in outerSquare, G p) ≤ ∫ p in outerSquare, P p + 2 / 2187 at hhi
  rw [integral_add hP hC, hcint] at hhi
  dsimp only [P, x] at hlo hhi
  rw [integral_lowerPolynomial] at hlo hhi
  change 0.0463 ≤ gammaTwo ∧ gammaTwo < 0.0464
  exact ⟨by linarith only [hlo, hs, Real.pi_lt_d6],
    by linarith only [hhi, hs, Real.pi_gt_d6]⟩

end Phi44Eps.Proofs
