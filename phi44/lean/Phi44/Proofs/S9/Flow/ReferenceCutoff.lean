module

public import Phi44.Defs.S7.Reference
import Phi44.Proofs.S7.Ref.BlockGeometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform small-momentum bound for the reference Fourier sums

In paper line 2934, the nonzero momenta near the origin obey a
uniform quadratic bound in the radius of the cutoff. The zero
mode is excluded from this estimate and is handled separately.
-/

open Finset

namespace Phi44.Proofs

private theorem reference_spectral_axis {N : ℕ} [NeZero N] (x : ZMod N) :
    16 * (cdist x 0 : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ 2 * (1 - Real.cos (2 * Real.pi * x.val / N)) := by
  let z : ℤ := x.valMinAbs
  let a : ℝ := 2 * Real.pi * (z : ℝ) / N
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hlo : -(N : ℝ) ≤ (z : ℝ) * 2 := by exact_mod_cast x.valMinAbs_mem_Ioc.1.le
  have hhi : (z : ℝ) * 2 ≤ N := by exact_mod_cast x.valMinAbs_mem_Ioc.2
  have ha : |a| ≤ Real.pi := by
    refine abs_le.mpr ⟨(le_div_iff₀ hn).2 ?_, (div_le_iff₀ hn).2 ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
  have hcos : Real.cos (2 * Real.pi * x.val / N) = Real.cos a := by
    have hh := ZMod.val_eq_ite_valMinAbs x
    split_ifs at hh
    · have h : (x.val : ℝ) = (z : ℝ) := by
        exact_mod_cast (show (x.val : ℤ) = z by simpa only [Nat.cast_zero, add_zero] using hh)
      rw [h]
    · have h : (x.val : ℝ) = (z : ℝ) + N := by exact_mod_cast hh
      rw [h, show 2 * Real.pi * ((z : ℝ) + N) / N = a + 2 * Real.pi by
        dsimp only [a]; field_simp, Real.cos_add_two_pi]
  have hd : (cdist x 0 : ℝ) = |(z : ℝ)| := by
    rw [cdist_eq_valMinAbs, sub_zero, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  rw [hcos, hd, sq_abs]
  calc
    _ = 2 * (2 / Real.pi ^ 2 * a ^ 2) := by dsimp only [a]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ _ := by linarith only [Real.cos_le_one_sub_mul_cos_sq ha]

private theorem reference_spectral_graph {N : ℕ} [NeZero N] (j : TorusSite N) :
    (torusDist1 j 0 : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ omegaSymbol (torusMomentum j) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4)))
    (f := fun i => (cdist (j i) 0 : ℝ))
  have hs : (torusDist1 j 0 : ℝ) ^ 2 ≤ 4 * ∑ i, (cdist (j i) 0 : ℝ) ^ 2 := by
    simpa only [torusDist1, Pi.zero_apply, Nat.cast_sum, card_univ, Fintype.card_fin,
      Nat.cast_ofNat] using h
  have hω : ∑ i, 16 * (cdist (j i) 0 : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤
      omegaSymbol (torusMomentum j) := sum_le_sum fun i _ => reference_spectral_axis (j i)
  calc
    _ ≤ (4 * ∑ i, (cdist (j i) 0 : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ ≤ (16 * ∑ i, (cdist (j i) 0 : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
    _ = ∑ i, 16 * (cdist (j i) 0 : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := hω

/-- The nonzero modes in a grid ball of radius `R` contribute at most
`1024 ((R+1)/N)²` to the normalized sum of the reciprocal dispersion. -/
public theorem criticalFlow_smallMomentum {N : ℕ} [NeZero N] (R : ℕ) :
    (∑ j ∈ univ.filter (fun j : TorusSite N => j ≠ 0 ∧ torusDist1 j 0 ≤ R),
      (omegaSymbol (torusMomentum j))⁻¹) / (N : ℝ) ^ 4 ≤
      1024 * (((R : ℝ) + 1) / N) ^ 2 := by
  classical
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hpoint (j : TorusSite N) (hj : j ≠ 0) :
      (omegaSymbol (torusMomentum j))⁻¹ ≤
        4 * (N : ℝ) ^ 2 * (1 + (torusDist1 j 0 : ℝ))⁻¹ ^ 2 := by
    have hd : 1 ≤ torusDist1 j 0 := by
      by_contra! h
      apply hj
      funext i
      have hh : cdist (j i) 0 ≤ torusDist1 j 0 :=
        single_le_sum (f := fun k => cdist (j k) 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hh' : cdist (j i) 0 = 0 := by omega
      rw [cdist_eq_valMinAbs, sub_zero, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at hh'
      exact hh'
    let d : ℝ := torusDist1 j 0
    have hd₁ : 1 ≤ d := by dsimp only [d]; exact_mod_cast hd
    have hd₀ : 0 < d := by linarith
    have hω := reference_spectral_graph j
    have hω₀ : 0 < d ^ 2 / (N : ℝ) ^ 2 := by positivity
    calc
      _ ≤ (d ^ 2 / (N : ℝ) ^ 2)⁻¹ := inv_anti₀ hω₀ hω
      _ = (N : ℝ) ^ 2 * d⁻¹ ^ 2 := by rw [inv_div, div_eq_mul_inv, inv_pow]
      _ ≤ _ := by
        change (N : ℝ) ^ 2 * d⁻¹ ^ 2 ≤ 4 * (N : ℝ) ^ 2 * (1 + d)⁻¹ ^ 2
        have hu : d⁻¹ ≤ 2 / (1 + d) := by
          rw [← one_div]
          apply (div_le_div_iff₀ hd₀ (by positivity : 0 < 1 + d)).2
          linarith only [hd₁]
        calc
          _ ≤ (N : ℝ) ^ 2 * (2 / (1 + d)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hd₀.le) hu 2) (sq_nonneg _)
          _ = _ := by ring
  have h := torusDist1_ball_inv_sq_sum R (0 : TorusSite N)
  have hsym (j : TorusSite N) : torusDist1 j 0 = torusDist1 (0 : TorusSite N) j := by
    simp only [torusDist1, cdist, min_comm]
  simp_rw [← hsym] at h
  have hsum : ∑ j ∈ univ.filter (fun j : TorusSite N => j ≠ 0 ∧ torusDist1 j 0 ≤ R),
      (omegaSymbol (torusMomentum j))⁻¹ ≤ 4 * (N : ℝ) ^ 2 * (256 * ((R : ℝ) + 1) ^ 2) := by
    refine (sum_le_sum (fun j hj => hpoint j (mem_filter.mp hj).2.1)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans h
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2⟩
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  field_simp [hn.ne']
  ring

end Phi44.Proofs
