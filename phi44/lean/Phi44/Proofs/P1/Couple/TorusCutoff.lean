module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SpecificLimits.Basic

/-! The finite-size cutoff at zero and at nonzero grid points, paper line 3352. -/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- A nonzero torus momentum has magnitude at least one grid spacing. -/
public theorem coupling_momentum_spacing {N : ℕ} [NeZero N] {j : TorusSite N} (hj : j ≠ 0) :
    2 * Real.pi / (N : ℝ) ≤ momNorm j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
  have hz : (j i).valMinAbs ≠ 0 := fun h => hi ((ZMod.valMinAbs_eq_zero _).mp h)
  have ha : (1 : ℝ) ≤ |((j i).valMinAbs : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hz (Int.natAbs_eq_zero.mp h))
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  let p (x : Fin 4) := 2 * Real.pi * ((j x).valMinAbs : ℝ) / (N : ℝ)
  have hraw : 2 * Real.pi / (N : ℝ) ≤ |p i| := by
    dsimp only [p]
    rw [abs_div, abs_of_pos hN, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * Real.pi)) hN.le
  refine hraw.trans ?_
  change |p i| ≤ Real.sqrt (∑ x, p x ^ 2)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => p x ^ 2)
    (fun x _ => sq_nonneg _) (Finset.mem_univ i))

/-- The nonzero modes are bounded away from zero relative to the inverse
torus length, so the finite-size cutoff is bounded by the uncut length
and bounds the inverse momentum up to a fixed factor. -/
public theorem coupling_cutoff_at_nonzero {s Q : ℕ} [NeZero s] [NeZero Q]
    {j : TorusSite (Q * s)} (hj : j ≠ 0) {ω : ℝ} (hω : 0 < ω)
    (hω' : ω ≤ momNorm j ^ 2) :
    let ρ := (Real.sqrt (ω + ((s : ℝ)⁻¹) ^ 2))⁻¹
    ((1 + (Q : ℝ)) * momNorm j)⁻¹ ≤ ρ ∧ ρ ≤ (Real.sqrt ω)⁻¹ := by
  intro ρ
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos _)
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.one_le_pi_div_two]
  have hr : 0 < momNorm j := momNorm_pos hj
  have h := coupling_momentum_spacing hj
  rw [Nat.cast_mul, div_le_iff₀ (mul_pos hQ hs)] at h
  have hsinv : (s : ℝ)⁻¹ ≤ (Q : ℝ) * momNorm j := by
    rw [← one_div, div_le_iff₀ hs]
    linarith only [hπ, show (2 * Real.pi) ≤ ((Q : ℝ) * momNorm j) * s by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h]
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hsinv 2
  have he : ω + ((s : ℝ)⁻¹) ^ 2 ≤ ((1 + (Q : ℝ)) * momNorm j) ^ 2 := by
    calc
      _ ≤ momNorm j ^ 2 + ((Q : ℝ) * momNorm j) ^ 2 := add_le_add hω' hsq
      _ ≤ _ := by nlinarith only [mul_nonneg hr.le (mul_nonneg hQ.le hr.le)]
  have he' := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq (by positivity : 0 ≤ (1 + (Q : ℝ)) * momNorm j)] at he'
  exact ⟨inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) he',
    inv_anti₀ (Real.sqrt_pos.mpr hω) (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))⟩

/-- The zero-mode contribution in the normalized four-dimensional grid
sum tends to zero when the ratio of the torus side to the largest block is fixed. -/
public theorem coupling_zero_mode_vanishes {b Q : ℝ} (hb : 1 < b) (hQ : 0 < Q) :
    Tendsto (fun M : ℕ => (Q * b ^ M)⁻¹ ^ 4 * (b ^ M) ^ 2) atTop (𝓝 0) := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hc : ‖b⁻¹ ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ (inv_nonneg.mpr hb₀.le) (inv_lt_one_of_one_lt₀ hb) (by decide)
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).const_mul (Q⁻¹ ^ 4)
  simp only [mul_zero] at h
  refine h.congr fun M => ?_
  have hh : (b⁻¹ ^ 2) ^ M = (b ^ M)⁻¹ ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, inv_pow]
  rw [hh]
  have hbM : b ^ M ≠ 0 := pow_ne_zero _ hb₀.ne'
  field_simp [hQ.ne', hbM]

end Phi44.Proofs
