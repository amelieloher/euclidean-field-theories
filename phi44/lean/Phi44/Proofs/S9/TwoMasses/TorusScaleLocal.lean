module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Dispersion bounds for the covariance comparison at paper line 2845. -/

namespace Phi44.Proofs.S9.TwoMassesLocal

private theorem scalar_dispersion_comparison {p : ℝ} (hp : |p| ≤ Real.pi) :
    p ^ 2 / 4 ≤ 2 * (1 - Real.cos p) ∧ 2 * (1 - Real.cos p) ≤ p ^ 2 := by
  have hh : |p / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hp (by norm_num)
  have hc : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).2
    (by linarith only [Real.pi_div_two_le_two])
  have hlo : |p / 2| / 2 ≤ |Real.sin (p / 2)| :=
    (show |p / 2| / 2 ≤ (2 / Real.pi) * |p / 2| by
      simpa only [div_eq_mul_inv, mul_comm, one_mul] using
        mul_le_mul_of_nonneg_right hc (abs_nonneg (p / 2))).trans
      (Real.mul_abs_le_abs_sin hh)
  have hhi : |Real.sin (p / 2)| ≤ |p / 2| := Real.abs_sin_le_abs
  have hlo' := pow_le_pow_left₀ (by positivity) hlo 2
  have hhi' := pow_le_pow_left₀ (abs_nonneg _) hhi 2
  rw [div_pow, sq_abs, div_pow, sq_abs] at hlo'
  rw [sq_abs, sq_abs, div_pow] at hhi'
  have he := Real.cos_two_mul' (p / 2)
  rw [show 2 * (p / 2) = p by ring] at he
  constructor <;> nlinarith only [hlo', hhi', he, Real.sin_sq_add_cos_sq (p / 2)]

/-- Comparison of the lattice dispersion and the squared centered momentum
on a finite torus. The upper bound by sixteen also covers the base scale. -/
public theorem torus_dispersion {N : ℕ} [NeZero N] (j : TorusSite N) :
    momNorm j ^ 2 / 4 ≤ omegaSymbol (torusMomentum j) ∧
      omegaSymbol (torusMomentum j) ≤ momNorm j ^ 2 ∧
      omegaSymbol (torusMomentum j) ≤ 16 := by
  let p (i : Fin 4) := 2 * Real.pi * ((j i).valMinAbs : ℝ) / (N : ℝ)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hcos (i : Fin 4) : Real.cos (torusMomentum j i) = Real.cos (p i) := by
    have hv := ZMod.val_eq_ite_valMinAbs (j i)
    split_ifs at hv with hi
    · simp only [Nat.cast_zero, add_zero] at hv
      have hh : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) := by exact_mod_cast hv
      rw [torusMomentum, hh]
    · have hh : ((j i).val : ℝ) = ((j i).valMinAbs : ℝ) + N := by exact_mod_cast hv
      have he : torusMomentum j i = p i + 2 * Real.pi := by
        unfold torusMomentum p
        rw [hh]
        field_simp [hN.ne']
      rw [he, Real.cos_add_two_pi]
  have hnorm (i : Fin 4) : |p i| ≤ Real.pi := by
    have hi := (j i).valMinAbs_mem_Ioc
    have hlo : -(N : ℝ) < ((j i).valMinAbs : ℝ) * 2 := by exact_mod_cast hi.1
    have hhi : ((j i).valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast hi.2
    rw [abs_le]
    constructor
    · change -Real.pi ≤ 2 * Real.pi * ((j i).valMinAbs : ℝ) / N
      apply (le_div_iff₀ hN).2
      nlinarith only [mul_le_mul_of_nonneg_left hlo.le Real.pi_pos.le]
    · change 2 * Real.pi * ((j i).valMinAbs : ℝ) / N ≤ Real.pi
      apply (div_le_iff₀ hN).2
      nlinarith only [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
  have hs : momNorm j ^ 2 = ∑ i, p i ^ 2 := Real.sq_sqrt (by positivity)
  rw [hs, omegaSymbol]
  simp_rw [hcos]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (scalar_dispersion_comparison (hnorm i)).1
  · exact Finset.sum_le_sum fun i _ => (scalar_dispersion_comparison (hnorm i)).2
  · calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ =>
        by linarith only [Real.neg_one_le_cos (p i)]
      _ = 16 := by norm_num

end Phi44.Proofs.S9.TwoMassesLocal
