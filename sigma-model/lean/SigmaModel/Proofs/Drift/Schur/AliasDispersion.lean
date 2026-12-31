module

public import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The fine symbol on a tilted alias

The second moment controls the variation in L2321–L2323. Real ellipticity
then gives a quadratic lower bound for nonprincipal aliases on the tilt.
-/

public section

namespace SigmaModel.DriftSchur

open FreeStep

private theorem norm_sq_le_coordinate_energy (q : Fin 2 → ℝ) :
    ‖q‖ ^ 2 ≤ ∑ i, q i ^ 2 := by
  have hn : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h (i : Fin 2) : ‖q i‖ ≤ √(∑ j, q j ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) hn, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hp := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr h
  exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (Real.sq_sqrt hn)

theorem tiltedDispersionLower {κ : Lattice → ℝ} {r B b τ : ℝ}
    (hB : 0 ≤ B) (hb : 0 < b) (hτ₁ : τ ≤ 1)
    (hsmall : 2 * B * τ ≤ b * (4 / Real.pi ^ 2) / 2)
    (hs : Summable (fun x => |κ x|))
    (hm : Summable (fun x => |κ x| * (latticeSize x ^ 2 * Real.exp (r * latticeSize x))))
    (hM : (∑' x, |κ x| * (latticeSize x ^ 2 * Real.exp (r * latticeSize x))) ≤ B)
    (q : Fin 2 → ℝ) (hq : ∀ i, |q i| ≤ Real.pi) (hell : b * latticeSymbol q ≤ formSymbol κ q)
    {v : Fin 2 → ℂ} (hv : ‖v‖ ≤ r) (htilt : ‖v‖ ≤ τ * ‖q‖) :
    b * (4 / Real.pi ^ 2) / 2 * ‖q‖ ^ 2 ≤ ‖driftStripSymbol κ (realMomentum q + v)‖ := by
  have hz := (stripSymbolTilt hm hs q hv).trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have htilt₀ : ‖v‖ ≤ ‖q‖ := htilt.trans (mul_le_of_le_one_left (norm_nonneg _) hτ₁)
  have htilt₁ : B * (‖v‖ ^ 2 + ‖q‖ * ‖v‖) ≤ (b * (4 / Real.pi ^ 2) / 2) * ‖q‖ ^ 2 := by
    calc
      _ ≤ B * (‖q‖ * ‖v‖ + ‖q‖ * ‖v‖) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right htilt₀ (norm_nonneg _)) le_rfl) hB
      _ = (2 * B * ‖q‖) * ‖v‖ := by ring
      _ ≤ (2 * B * ‖q‖) * (τ * ‖q‖) := mul_le_mul_of_nonneg_left htilt (by positivity)
      _ = (2 * B * τ) * ‖q‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  have hq₀ : b * (4 / Real.pi ^ 2) * ‖q‖ ^ 2 ≤ formSymbol κ q := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ hb.le).trans hell
    exact (mul_le_mul_of_nonneg_left (norm_sq_le_coordinate_energy q)
      (by positivity : 0 ≤ 4 / Real.pi ^ 2)).trans (latticeSymbol_ge_square q hq)
  have hre := (Complex.abs_re_le_norm
    (driftStripSymbol κ (realMomentum q + v) - (formSymbol κ q : ℂ))).trans (hz.trans htilt₁)
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith only [hq₀, (abs_le.mp hre).1,
    Complex.re_le_norm (driftStripSymbol κ (realMomentum q + v))]

theorem tiltedDispersionUpper {κ : Lattice → ℝ} {r B A s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hs : Summable (fun x => |κ x|))
    (hm : Summable (fun x => |κ x| * (latticeSize x ^ 2 * Real.exp (r * latticeSize x))))
    (hM : (∑' x, |κ x| * (latticeSize x ^ 2 * Real.exp (r * latticeSize x))) ≤ B)
    (q : Fin 2 → ℝ) (hqs : ‖q‖ ≤ s) (hreal : 0 ≤ formSymbol κ q)
    (hup : formSymbol κ q ≤ A * latticeSymbol q)
    {v : Fin 2 → ℂ} (hv : ‖v‖ ≤ r) (htilt : ‖v‖ ≤ s) :
    ‖driftStripSymbol κ (realMomentum q + v)‖ ≤ (2 * A + 2 * B) * s ^ 2 := by
  have hs₀ := (norm_nonneg q).trans hqs
  have hω : latticeSymbol q ≤ 2 * s ^ 2 := by
    refine (latticeSymbol_le_square q).trans ?_
    calc
      _ ≤ ∑ _ : Fin 2, s ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (q i), ← Real.norm_eq_abs (q i)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm q i).trans hqs) 2
      _ = _ := by simp
  have ht := (stripSymbolTilt hm hs q hv).trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have ht' : B * (‖v‖ ^ 2 + ‖q‖ * ‖v‖) ≤ 2 * B * s ^ 2 := by
    have h := add_le_add (pow_le_pow_left₀ (norm_nonneg _) htilt 2)
      (mul_le_mul hqs htilt (norm_nonneg _) hs₀)
    exact (mul_le_mul_of_nonneg_left h hB).trans_eq (by ring)
  have h := (norm_add_le
    (driftStripSymbol κ (realMomentum q + v) - (formSymbol κ q : ℂ)) (formSymbol κ q : ℂ))
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hreal] at h
  exact (h.trans (add_le_add (ht.trans ht')
    (hup.trans (mul_le_mul_of_nonneg_left hω hA)))).trans_eq (by ring)

end SigmaModel.DriftSchur
