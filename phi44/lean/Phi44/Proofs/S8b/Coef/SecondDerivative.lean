module

public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
# Differentiating the displacement symbol in Proposition 8.12

The second derivative at zero of the cosine series on the first coordinate reads
the negative second moment, with the factor `ℓ⁻²` in paper lines 2152 and 2160.
-/

namespace Phi44.Proofs

/-- Two termwise differentiations of the cosine series along the first coordinate.
The derivative bounds are summable uniformly in the momentum. -/
public theorem coef_cosine_second_derivative (f : Site → ℝ) (s : ℝ)
    (h0 : Summable f)
    (h1 : Summable (fun z : Site => (z 0 : ℝ) * f z))
    (h2 : Summable (fun z : Site => (z 0 : ℝ) ^ 2 * f z)) :
    HasDerivAt (deriv (fun q : ℝ => ∑' z : Site, f z * Real.cos (q * ((z 0 : ℝ) / s))))
      (-(s ^ 2)⁻¹ * ∑' z : Site, (z 0 : ℝ) ^ 2 * f z) 0 := by
  let w (z : Site) := (z 0 : ℝ) / s
  let g (z : Site) (q : ℝ) := f z * Real.cos (q * w z)
  let gp (z : Site) (q : ℝ) := -(f z * w z) * Real.sin (q * w z)
  let gpp (z : Site) (q : ℝ) := -(f z * w z ^ 2) * Real.cos (q * w z)
  have hg (z : Site) (q : ℝ) : HasDerivAt (g z) (gp z q) q := by
    have hh := (((hasDerivAt_id q).mul_const (w z)).cos.const_mul (f z))
    convert hh using 1
    · rfl
    · dsimp [gp, id]
      ring
  have hgp (z : Site) (q : ℝ) : HasDerivAt (gp z) (gpp z q) q := by
    have hh := (((hasDerivAt_id q).mul_const (w z)).sin.const_mul (-(f z * w z)))
    convert hh using 1
    · rfl
    · dsimp [gpp, id]
      ring
  have h1' : Summable (fun z : Site => |f z * w z|) := by
    apply Summable.abs
    refine (h1.mul_right s⁻¹).congr fun z => ?_
    dsimp [w]
    rw [div_eq_mul_inv]
    ring
  have h2' : Summable (fun z : Site => |f z * w z ^ 2|) := by
    apply Summable.abs
    refine (h2.mul_right (s ^ 2)⁻¹).congr fun z => ?_
    dsimp [w]
    rw [div_pow, div_eq_mul_inv]
    ring
  have hg0 : Summable (fun z : Site => g z 0) := by simpa [g] using h0
  have hgp0 : Summable (fun z : Site => gp z 0) := by simp [gp]
  have hg_sum : ∀ q, deriv (fun q => ∑' z, g z q) q = ∑' z, gp z q := by
    intro q
    refine (hasDerivAt_tsum h1' hg (fun z y => ?_) hg0 q).deriv
    rw [Real.norm_eq_abs, show gp z y = -(f z * w z) * Real.sin (y * w z) from rfl, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hgp_sum : HasDerivAt (fun q => ∑' z, gp z q) (∑' z, gpp z 0) 0 := by
    refine hasDerivAt_tsum h2' hgp (fun z y => ?_) hgp0 0
    rw [Real.norm_eq_abs, show gpp z y = -(f z * w z ^ 2) * Real.cos (y * w z) from rfl, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  change HasDerivAt (deriv (fun q => ∑' z, g z q)) _ 0
  rw [funext hg_sum, ← tsum_mul_left]
  convert hgp_sum using 1
  apply tsum_congr
  intro z
  simp only [gpp, w, zero_mul, Real.cos_zero, mul_one, div_eq_mul_inv]
  ring

end Phi44.Proofs
