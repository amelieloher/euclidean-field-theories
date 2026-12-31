module

public import Phi44.Proofs.S12.Transfers.QuadraticBounds

/-!
# The complex version of the metric estimate

The real bound (e.metric) is applied to the real and imaginary parts
with the same shifted Hessian, paper lines 4052–4066.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Transfers

private theorem scale_transferSq (Ch : ObservationChain) (J : Ch.LinkFamily)
    (e : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∀ d (h : e + d ≤ Ch.M + 1)
      (v : TorusSite (Ch.extSide (e + d)) → ℝ) (φ : TorusField (Ch.extSide (e + d))),
    Ch.transferSq J e d h (r • v) φ = ENNReal.ofReal (r ^ 2) * Ch.transferSq J e d h v φ := by
  intro d
  induction d with
  | zero =>
    intro h v φ
    simp only [ObservationChain.transferSq, Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, Finset.mul_sum]
    rw [← ofReal_norm, Real.norm_of_nonneg hr, ENNReal.ofReal_pow hr]
  | succ d ih =>
    intro h v φ
    simp only [ObservationChain.transferSq, mulVec_smul, ih]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The conditional Gram bound, enlarged to a common shift and extended
to complex vectors. -/
public theorem metric_complex (Ch : ObservationChain) (J : Ch.LinkFamily)
    (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
    (hJ : ∀ i ≤ Ch.M, ∀ u v,
      Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
        J i p.1 p.2 u v))
    (hp : ∀ i (hi : i ≤ Ch.M) z, IsProbabilityMeasure (Ch.stepLaw i hi z))
    (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1) (φ : TorusField (Ch.extSide (e + (d + 1))))
    (H : Matrix (TorusSite (Ch.extSide (e + (d + 1)))) (TorusSite (Ch.extSide (e + (d + 1)))) ℝ)
    {r C L g : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hCL : C ≤ L) (hg : 0 ≤ g)
    (hMetric : ∀ v : TorusSite (Ch.extSide (e + (d + 1))) → ℝ,
      let n := ∑ x, v x ^ 2
      let q := v ⬝ᵥ (H *ᵥ v) + C * g * n
      0 ≤ q ∧ ENNReal.ofReal (r ^ 2) * Ch.transferSq J e (d + 1) h v φ ≤
        ENNReal.ofReal (n + C * Real.sqrt n * Real.sqrt q))
    (v : TorusSite (Ch.extSide (e + (d + 1))) → ℂ) :
    gramC Ch J e (d + 1) h (fun j => (r : ℂ) * v j) φ ≤
      ENNReal.ofReal (energy v + C * Real.sqrt (energy v) *
        Real.sqrt (quadratic H v + L * g * energy v)) := by
  let I := TorusSite (Ch.extSide (e + (d + 1)))
  let u (i : I) := (v i).re
  let w (i : I) := (v i).im
  let n (a : I → ℝ) := ∑ x, a x ^ 2
  let q (a : I → ℝ) := a ⬝ᵥ (H *ᵥ a) + L * g * n a
  have hn (a : I → ℝ) : 0 ≤ n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq (a : I → ℝ) : a ⬝ᵥ (H *ᵥ a) + C * g * n a ≤ q a := by
    dsimp only [q]
    rw [mul_assoc C, mul_assoc L]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hCL (mul_nonneg hg (hn a))) _
  have hQ (a : I → ℝ) : 0 ≤ q a := (hMetric a).1.trans (hq a)
  have hM (a : I → ℝ) : ENNReal.ofReal (r ^ 2) * Ch.transferSq J e (d + 1) h a φ ≤
      ENNReal.ofReal (n a + C * Real.sqrt (n a) * Real.sqrt (q a)) :=
    (hMetric a).2.trans (ENNReal.ofReal_le_ofReal (add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hq a)) (mul_nonneg hC (Real.sqrt_nonneg _))) _))
  have hnorm : energy v = n u + n w := energy_split v
  have hform : quadratic H v + L * g * energy v = q u + q w := by
    rw [quadratic_split, hnorm]
    dsimp only [q, u, w]
    ring
  have he (a : I → ℝ) : 0 ≤ n a + C * Real.sqrt (n a) * Real.sqrt (q a) :=
    add_nonneg (hn a) (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [gramC_eq Ch J hK hJ hp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  change Ch.transferSq J e (d + 1) h (r • u) φ + Ch.transferSq J e (d + 1) h (r • w) φ ≤ _
  rw [scale_transferSq Ch J e hr, scale_transferSq Ch J e hr, hform, hnorm]
  refine (add_le_add (hM u) (hM w)).trans ?_
  rw [← ENNReal.ofReal_add (he u) (he w)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = n u + n w + C * (Real.sqrt (n u) * Real.sqrt (q u) + Real.sqrt (n w) * Real.sqrt (q w)) := by ring
    _ ≤ n u + n w + C * (Real.sqrt (n u + n w) * Real.sqrt (q u + q w)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (sqrt_two_sum_le (hn u) (hn w) (hQ u) (hQ w)) hC) _
    _ = _ := by ring

end Phi44.Proofs.Transfers
