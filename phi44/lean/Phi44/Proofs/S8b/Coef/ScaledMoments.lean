module

public import Phi44.Statements.S8a.StepKernels
import Phi44.Proofs.S8b.Coef.LatticeSums
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform sums of the exponentially localized decreases

The lattice measure on scale `L` contributes `L⁴`, and the displacement
weight contributes `Lᵖ`. In paper lines 2148 and 2168 the choices
`p = 2(k-2)` exactly cancel `L⁻²ᵏ`.
-/

open Filter Real

namespace Phi44.Proofs

private theorem coef_weighted_exp_envelope {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (p : ℕ) (z : Site) :
    |(z 0 : ℝ)| ^ p * exp (-a * (siteNorm z / L)) ≤
      ((p.factorial : ℝ) / (a / 2) ^ p) * L ^ p * exp (-(a / 2) * (siteNorm z / L)) := by
  let c := (p.factorial : ℝ) / (a / 2) ^ p
  let r := siteNorm z / L
  have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) hL.le
  have hfac : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hpoly : r ^ p ≤ c * exp (a / 2 * r) := by
    have h := pow_div_factorial_le_exp (a / 2 * r) (by positivity) p
    have hh := (div_le_iff₀ hfac).mp h
    dsimp only [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos ha) _), mul_comm, ← mul_pow]
    simpa only [mul_comm (a / 2) r, mul_comm (exp _) (p.factorial : ℝ)] using hh
  have hw : |(z 0 : ℝ)| ^ p ≤ L ^ p * (c * exp (a / 2 * r)) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (refZ4_abs_le_siteNorm z 0) _).trans ?_
    have he : siteNorm z = L * r := by dsimp [r]; rw [mul_div_cancel₀ _ hL.ne']
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  calc
    _ ≤ (L ^ p * (c * exp (a / 2 * r))) * exp (-a * r) :=
      mul_le_mul_of_nonneg_right hw (exp_nonneg _)
    _ = _ := by
      change _ = c * L ^ p * exp (-(a / 2) * r)
      rw [mul_assoc (L ^ p), mul_assoc c, ← exp_add, show a / 2 * r + -a * r = -(a / 2) * r by ring]
      ring

/-- Uniform moment and tail bounds on the scale of a lattice kernel.
The tail bound keeps half of the decay left after absorbing the polynomial
weight. -/
public theorem coef_scaled_lattice_moment {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ∃ C > (0 : ℝ), ∀ (L A R : ℝ), 1 ≤ L → 0 ≤ A → 0 ≤ R →
      ∀ (f : Site → ℝ), (∀ z, |f z| ≤ A * exp (-a * (siteNorm z / L))) →
      Summable (fun z : Site => (z 0 : ℝ) ^ p * f z) ∧
      ∑' z : Site, |(z 0 : ℝ) ^ p * f z| ≤ C * A * L ^ (p + 4) ∧
      ∑' z : Site, (if R ≤ siteNorm z then |(z 0 : ℝ) ^ p * f z| else 0) ≤
        C * A * L ^ (p + 4) * exp (-(a / 4) * (R / L)) := by
  obtain ⟨B, hB, hBsum⟩ := coef_lattice_exp_sum (c := a / 4) (by positivity)
  let c := (p.factorial : ℝ) / (a / 2) ^ p
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * B, by positivity, ?_⟩
  intro L A R hL hA hR f hf
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let H (z : Site) := L⁻¹ ^ 4 * exp (-(a / 4) * (siteNorm z / L))
  let M := c * A * L ^ (p + 4)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let g (z : Site) := |(z 0 : ℝ) ^ p * f z|
  have hg (z : Site) : g z ≤ M * H z * exp (-(a / 4) * (siteNorm z / L)) := by
    have hh := coef_weighted_exp_envelope ha hL₀ p z
    dsimp only [g]
    rw [abs_mul, abs_pow]
    calc
      _ ≤ |(z 0 : ℝ)| ^ p * (A * exp (-a * (siteNorm z / L))) :=
        mul_le_mul_of_nonneg_left (hf z) (by positivity)
      _ ≤ A * (c * L ^ p * exp (-(a / 2) * (siteNorm z / L))) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hh hA
      _ = _ := by
        dsimp only [M, H]
        simp only [pow_add, mul_assoc, ← exp_add, inv_pow]
        rw [show -(a / 4) * (siteNorm z / L) + -(a / 4) * (siteNorm z / L) =
          -(a / 2) * (siteNorm z / L) by ring]
        field_simp [hL₀.ne']
  have hfit z : g z ≤ M * H z := (hg z).trans (mul_le_of_le_one_right (by dsimp [H]; positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (sqrt_nonneg _) hL₀.le))))
  have hHs : Summable H := (hBsum L hL).1
  have hsum : Summable (fun z : Site => (z 0 : ℝ) ^ p * f z) :=
    (hHs.mul_left M).of_norm_bounded fun z => by simpa only [Real.norm_eq_abs] using hfit z
  have htotal : ∑' z, g z ≤ M * B := calc
    _ ≤ ∑' z, M * H z := hsum.abs.tsum_le_tsum hfit (hHs.mul_left M)
    _ = M * ∑' z, H z := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (hBsum L hL).2 hM
  let T (z : Site) := if R ≤ siteNorm z then g z else 0
  let ε := exp (-(a / 4) * (R / L))
  have hT (z : Site) : T z ≤ (M * ε) * H z := by
    dsimp only [T]
    split_ifs with h
    · refine (hg z).trans ?_
      rw [mul_right_comm M]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right h hL₀.le) (by linarith))) hM)
        (by dsimp [H]; positivity)
    · exact mul_nonneg (mul_nonneg hM (exp_nonneg _)) (by dsimp [H]; positivity)
  have hTs : Summable T :=
    (hHs.mul_left (M * ε)).of_nonneg_of_le (fun z => by dsimp [T, g]; split_ifs <;> positivity) hT
  refine ⟨hsum, htotal.trans_eq (by dsimp only [M]; ring), ?_⟩
  calc
    _ ≤ ∑' z, (M * ε) * H z := hTs.tsum_le_tsum hT (hHs.mul_left (M * ε))
    _ = (M * ε) * ∑' z, H z := tsum_mul_left
    _ ≤ (M * ε) * B := mul_le_mul_of_nonneg_left (hBsum L hL).2 (by dsimp [ε]; positivity)
    _ = _ := by dsimp only [M, ε]; ring

/-- Both displacement moments used for the normalized lattice coefficients
are absolutely bounded uniformly in the level, block position and mass. -/
public theorem coef_uniform_lattice_drop_moment (h : StepKernels.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (ν t : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      t ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ → ∀ (x : Site) (k : ℕ), k = 2 ∨ k = 3 →
      Summable (fun z : Site => (z 0 : ℝ) ^ (2 * (k - 2)) * stepDecreaseZ4 b m ν t k x (x + z)) ∧
      ∑' z : Site, |(z 0 : ℝ) ^ (2 * (k - 2)) * stepDecreaseZ4 b m ν t k x (x + z)| ≤ C := by
  obtain ⟨a, ha, B, hB, h⟩ := h b hb ho
  obtain ⟨C₀, hC₀, hmoment₀⟩ := coef_scaled_lattice_moment (a := a / b) (by positivity) 0
  obtain ⟨C₂, hC₂, hmoment₂⟩ := coef_scaled_lattice_moment (a := a / b) (by positivity) 2
  refine ⟨(C₀ + C₂) * B, by positivity, ?_⟩
  intro m ν t hν ht x k hk
  let L := (b : ℝ) ^ m
  have hL : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hD (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) (z : Site) :
      |stepDecreaseZ4 b m ν t k x (x + z)| ≤ B * (L ^ (2 * k))⁻¹ * exp (-(a / b) * (siteNorm z / L)) := by
    have hh := (h m ν hν t ht).2.2.2.2 k hk x (x + z)
    rw [show x - (x + z) = -z by abel, refZ4_siteNorm_neg, pow_succ] at hh
    convert hh using 2
    rw [show -(a / b) * (siteNorm z / L) = -a * siteNorm z / (L * b) by ring]
  rcases hk with rfl | rfl
  · have hh := hmoment₀ L (B * (L ^ 4)⁻¹) 0 hL (by positivity) le_rfl _ (hD 2 (by simp))
    refine ⟨hh.1, hh.2.1.trans ?_⟩
    rw [zero_add, show C₀ * (B * (L ^ 4)⁻¹) * L ^ 4 = C₀ * B by field_simp]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) hB.le
  · have hh := hmoment₂ L (B * (L ^ 6)⁻¹) 0 hL (by positivity) le_rfl _ (hD 3 (by simp))
    refine ⟨hh.1, hh.2.1.trans ?_⟩
    rw [show (2 + 4 : ℕ) = 6 by norm_num, show C₂ * (B * (L ^ 6)⁻¹) * L ^ 6 = C₂ * B by field_simp]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hB.le

end Phi44.Proofs
