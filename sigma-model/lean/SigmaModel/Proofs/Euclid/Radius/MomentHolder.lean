module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Hölder for a power times a test
P2:L2557, and the scalar inequality that turns a power-moment bound into an Lp bound.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

theorem euclidLp_nat_power {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → ℝ) (n : ℕ) (hn : 0 < n) (hH : ∀ z, 0 ≤ H z)
    (hMem : MemLp H (n : ℝ≥0∞) μ) :
    euclidLp μ (n : ℝ≥0) H ^ n = ∫ z, H z ^ n ∂μ := by
  have hI0 : 0 ≤ ∫ z, H z ^ n ∂μ := integral_nonneg (fun z => pow_nonneg (hH z) _)
  unfold euclidLp
  have hp0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have h := hMem.eLpNorm_eq_integral_rpow_norm hp0 (ENNReal.natCast_ne_top n)
  have heq (z) : ‖H z‖ ^ ((n : ℝ≥0∞).toReal) = H z ^ n := by
    simp [Real.norm_of_nonneg (hH z), Real.rpow_natCast]
  rw [show ((n : ℝ≥0) : ℝ≥0∞) = (n : ℝ≥0∞) by norm_cast, h]
  simp_rw [heq]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _), ← Real.rpow_natCast, ← Real.rpow_mul hI0]
  simp only [ENNReal.toReal_natCast]
  rw [show (n : ℝ)⁻¹ * (n : ℝ) = 1 by field_simp, Real.rpow_one]

theorem integral_power_mul_le_lp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H L : Ω → ℝ) (j : ℕ) (hH : ∀ z, 0 ≤ H z) (hL : ∀ z, 0 ≤ L z)
    (hMemH : MemLp H ((j+1 : ℕ) : ℝ≥0∞) μ)
    (hMemL : MemLp L ((j+1 : ℕ) : ℝ≥0∞) μ) :
    (∫ z, H z^j * L z ∂μ) ≤
      euclidLp μ ((j+1 : ℕ) : ℝ≥0) H ^ j * euclidLp μ ((j+1 : ℕ) : ℝ≥0) L := by
  cases j with
  | zero =>
    have h := euclidLp_nat_power μ L 1 (by omega) hL (by simpa using hMemL)
    simpa using h.symm.le
  | succ j =>
    let n : ℝ := (j+1 : ℕ)
    let p := n+1
    have hn : 0 < n := by dsimp [n]; positivity
    have hp : 0 < p := by dsimp [p]; positivity
    have hconj : (p/n).HolderConjugate p := by
      refine Real.holderConjugate_iff.mpr ⟨(lt_div_iff₀ hn).mpr (by dsimp [p]; linarith), ?_⟩
      field_simp
      dsimp [p]
    have hp_eq : p = ((j+1+1 : ℕ) : ℝ) := by simp [p, n]
    have hHp : MemLp H (ENNReal.ofReal p) μ := by
      rw [hp_eq, ENNReal.ofReal_natCast]
      exact hMemH
    have hLp : MemLp L (ENNReal.ofReal p) μ := by
      rw [hp_eq, ENNReal.ofReal_natCast]
      exact hMemL
    have hm := hHp.norm_rpow_div (ENNReal.ofReal n)
    rw [ENNReal.toReal_ofReal hn.le, ← ENNReal.ofReal_div_of_pos hn] at hm
    have hm' : MemLp (fun z => H z ^ n) (ENNReal.ofReal (p/n)) μ :=
      by
        change MemLp (fun z => ‖H z‖ ^ n) (ENNReal.ofReal (p/n)) μ at hm
        exact (memLp_congr_ae (ae_of_all μ fun z => by
          simp [Real.norm_of_nonneg (hH z)] : (fun z => ‖H z‖ ^ n) =ᵐ[μ] (fun z => H z ^ n))).mp hm
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (ae_of_all _ fun z => Real.rpow_nonneg (hH z) n) (ae_of_all _ hL) hm' hLp
    have he (z) : (H z ^ n) ^ (p/n) = H z ^ p := by
      rw [← Real.rpow_mul (hH z), show n*(p/n) = p by field_simp]
    simp_rw [he] at h
    have hHpow := euclidLp_nat_power μ H (j+1+1) (by omega) hH hMemH
    have hLpow := euclidLp_nat_power μ L (j+1+1) (by omega) hL hMemL
    have hn_eq : n = ((j+1 : ℕ) : ℝ) := rfl
    rw [hp_eq, hn_eq] at h
    simp only [Real.rpow_natCast] at h
    rw [← hHpow, ← hLpow, ← Real.rpow_natCast (euclidLp μ _ H),
      ← Real.rpow_natCast (euclidLp μ _ L),
      ← Real.rpow_mul (show 0 ≤ euclidLp μ _ H from ENNReal.toReal_nonneg),
      ← Real.rpow_mul (show 0 ≤ euclidLp μ _ L from ENNReal.toReal_nonneg)] at h
    have hn' : (0 : ℝ) < (j+1 : ℕ) := by positivity
    have hp' : (0 : ℝ) < (j+1+1 : ℕ) := by positivity
    rw [show ((j+1+1 : ℕ) : ℝ) * (1 / (((j+1+1 : ℕ) : ℝ) / (j+1 : ℕ))) =
      ((j+1 : ℕ) : ℝ) by field_simp,
      show ((j+1+1 : ℕ) : ℝ) * (1 / (j+1+1 : ℕ)) = 1 by field_simp,
      Real.rpow_natCast, Real.rpow_one] at h
    exact h

theorem power_bound_to_root (j : ℕ) {X Y C : ℝ} (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (h : X^(j+1) ≤ 2*Y*X^j+C) : X ≤ 2*Y+C^(1/((j+1 : ℕ) : ℝ)) := by
  let r := C^(1/((j+1 : ℕ) : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg hC _
  have hrpow : r^(j+1) = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC,
      show (1/((j+1 : ℕ) : ℝ))*((j+1 : ℕ) : ℝ) = 1 by field_simp, Real.rpow_one]
  by_contra! hbad
  change 2*Y+r < X at hbad
  have hrX : r ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have h1 := mul_lt_mul_of_pos_right hbad (pow_pos hXpos j)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrX j) hr
  rw [pow_succ] at hrpow h
  nlinarith

end SigmaModel
