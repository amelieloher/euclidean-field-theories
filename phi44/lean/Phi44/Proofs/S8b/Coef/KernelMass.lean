module

public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S7.ReferenceZ4
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the lattice mass in the short kernels

The mass derivative and the two separate decay bounds in paper line 2164
combine to give a difference with exponential decay.
-/

namespace Phi44.Proofs

private theorem coef_interpolate_mass {f : ℝ → ℝ} {a B s d t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hder : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ D, HasDerivWithinAt f D (Set.Ici 0) τ ∧ |D| ≤ B * s)
    (hdecay : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |f τ| ≤ a * s * Real.exp (-d)) :
    |f t - f 0| ≤ √(2 * a * B) * s * √t * Real.exp (-(d / 2)) := by
  classical
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let D (τ : ℝ) := if hτ : τ ∈ Set.Icc (0 : ℝ) 1 then (hder τ hτ).choose else 0
  have hd (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (D τ) (Set.Icc (0 : ℝ) 1) τ ∧ ‖D τ‖ ≤ B * s := by
    simp only [D, dite_eq_left hτ, Real.norm_eq_abs]
    exact ⟨(hder τ hτ).choose_spec.1.mono fun _ h => h.1, (hder τ hτ).choose_spec.2⟩
  have hsmall : |f t - f 0| ≤ B * s * t := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ => (hd τ hτ).1) (fun τ hτ => (hd τ hτ).2) (convex_Icc 0 1) hz ht
  have hlocal : |f t - f 0| ≤ 2 * a * s * Real.exp (-d) :=
    (abs_sub _ _).trans ((add_le_add (hdecay t ht) (hdecay 0 hz)).trans_eq (by ring))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  calc
    |f t - f 0| ^ 2 ≤ (B * s * t) * (2 * a * s * Real.exp (-d)) := by
      rw [pow_two]
      exact mul_le_mul hsmall hlocal (abs_nonneg _) (mul_nonneg (mul_nonneg hB hs) ht.1)
    _ = (√(2 * a * B) * s * √t * Real.exp (-(d / 2))) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a * B), Real.sq_sqrt ht.1]
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(d / 2) = -d by ring]
      ring

/-- On the lattice, the conditional mean and conditional covariance change by
`O(√t)` in pointwise exponentially weighted bounds. -/
public theorem coef_short_kernel_mass
    (hd : ReferenceKernels.massDerivative.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ (m : ℕ) (ν : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Site,
        |condMeanZ4 b 0 m ν t x y - condMeanZ4 b 0 m ν 0 x y| ≤
          A * ((b : ℝ) ^ m)⁻¹ * √t *
            Real.exp (-c * siteNorm (x - (↑(b ^ m) : ℤ) • y) / (b : ℝ) ^ m) ∧
        |refGammaZ4 b m ν t x y - refGammaZ4 b m ν 0 x y| ≤
          A * √t * Real.exp (-c * siteNorm (x - y) / b) := by
  obtain ⟨M, hM, hd⟩ := hd
  obtain ⟨Mb, hMb, hd⟩ := hd b hb hodd
  obtain ⟨c, hc, C, hC, hg⟩ := hg
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let A := √(2 * C * M) + √(2 * C * Mb)
  refine ⟨c / 2, half_pos hc, A, by dsimp [A]; positivity, ?_⟩
  intro m ν hν t ht x y
  have hm (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :=
    (hg b hb hodd m ν hν τ hτ).2.2.2.2.2.1 0 (Nat.zero_le m) x y
  have hΓ (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :=
    (hg b hb hodd m ν hν τ hτ).2.2.2.2.2.2.1 x y
  constructor
  · have hJ (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
        |condMeanZ4 b 0 m ν τ x y| ≤ C * ((b : ℝ) ^ m)⁻¹ *
          Real.exp (-(c * siteNorm (x - (↑(b ^ m) : ℤ) • y) / (b : ℝ) ^ m)) := by
      have hh := hm τ hτ
      simp only [Nat.sub_zero, neg_div, neg_mul] at hh ⊢
      exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤
        |deriv (fun ν' => condMeanZ4 b 0 m ν' τ x y) ν| +
        (b : ℝ) ^ m * ∑ k, |condMeanZ4 b 0 m ν τ (x + unitVec k) y - condMeanZ4 b 0 m ν τ x y|))
        (by simpa only [add_assoc] using hh)
    have H := coef_interpolate_mass ht hC.le hM.le (by positivity)
      (fun τ hτ => (hd m ν hν τ hτ).2.1 x y) hJ
    refine H.trans ?_
    rw [show -(c * siteNorm (x - (↑(b ^ m) : ℤ) • y) / (b : ℝ) ^ m / 2) =
      -(c / 2) * siteNorm (x - (↑(b ^ m) : ℤ) • y) / (b : ℝ) ^ m by ring]
    have hA : √(2 * C * M) ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    gcongr
  · have hder (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ∃ D,
        HasDerivWithinAt (fun μ => refGammaZ4 b m ν μ x y) D (Set.Ici 0) τ ∧ |D| ≤ Mb * 1 := by
      obtain ⟨D, hD, hD', -⟩ := (hd m ν hν τ hτ).2.2 x y
      exact ⟨D, hD, by simpa only [mul_one] using hD'⟩
    have H := coef_interpolate_mass ht hC.le hMb.le zero_le_one hder
      (d := c * siteNorm (x - y) / b) (fun τ hτ => by
        simpa only [mul_one, neg_div, neg_mul] using hΓ τ hτ)
    refine H.trans ?_
    rw [mul_one, show -(c * siteNorm (x - y) / (b : ℝ) / 2) =
      -(c / 2) * siteNorm (x - y) / b by ring]
    have hA : √(2 * C * Mb) ≤ A := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    gcongr

end Phi44.Proofs
