module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The lattice dispersion in terms of the centered momentum

The comparison at paper line 654, used in Proposition 8.22 at
lines 2622 and 2658–2662.
-/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private noncomputable def centeredMomentum (p : TorusSite N) (i : Fin 4) : ℝ :=
  2 * Real.pi * ((p i).valMinAbs : ℝ) / N

private theorem centeredMomentum_abs (p : TorusSite N) (i : Fin 4) :
    |centeredMomentum p i| ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h : ((p i).valMinAbs.natAbs : ℝ) * 2 ≤ N := by
    exact_mod_cast (Nat.le_div_two_iff_mul_two_le.mp (p i).natAbs_valMinAbs_le)
  unfold centeredMomentum
  rw [abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    ← Int.cast_abs, ← Nat.cast_natAbs]
  apply (div_le_iff₀ hN).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

private theorem centeredMomentum_cos (p : TorusSite N) (i : Fin 4) :
    Real.cos (centeredMomentum p i) = Real.cos (torusMomentum p i) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold centeredMomentum torusMomentum
  rw [ZMod.valMinAbs_def_pos]
  split_ifs
  · push_cast
    ring_nf
  · push_cast
    have h : 2 * Real.pi * ((↑(p i).val : ℝ) - ↑N) / ↑N =
        2 * Real.pi * (↑(p i).val : ℝ) / ↑N + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp
      ring
    rw [h, Real.cos_add_int_mul_two_pi]

/-- Comparison of the lattice symbol with the squared momentum in ((-pi,pi]^4). -/
public theorem exports_omega_bounds (p : TorusSite N) :
    (4 / Real.pi ^ 2) * momNorm p ^ 2 ≤ omegaSymbol (torusMomentum p) ∧
      omegaSymbol (torusMomentum p) ≤ momNorm p ^ 2 ∧
      omegaSymbol (torusMomentum p) ≤ 16 := by
  have hnorm : momNorm p ^ 2 = ∑ i, centeredMomentum p i ^ 2 := by
    unfold momNorm centeredMomentum
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hω : omegaSymbol (torusMomentum p) = omegaSymbol (centeredMomentum p) := by
    unfold omegaSymbol
    simp only [centeredMomentum_cos]
  have hωs : omegaSymbol (centeredMomentum p) = ∑ i, 4 * Real.sin (centeredMomentum p i / 2) ^ 2 := by
    unfold omegaSymbol
    apply Finset.sum_congr rfl
    intro i _
    rw [show centeredMomentum p i = 2 * (centeredMomentum p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
    ring_nf
  rw [hω, hnorm]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hh := Real.cos_le_one_sub_mul_cos_sq (centeredMomentum_abs p i)
    calc
      _ = 2 * (2 / Real.pi ^ 2 * centeredMomentum p i ^ 2) := by ring
      _ ≤ _ := by linarith only [hh]
  · rw [hωs]
    exact Finset.sum_le_sum fun i _ => by linarith only [Real.sin_sq_le_sq (x := centeredMomentum p i / 2)]
  · unfold omegaSymbol
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) :=
        Finset.sum_le_sum fun i _ => by linarith only [Real.neg_one_le_cos (centeredMomentum p i)]
      _ = _ := by norm_num

end Phi44.Proofs
