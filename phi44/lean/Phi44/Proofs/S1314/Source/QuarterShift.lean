module

public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S7.Ref.Form
import Mathlib.Algebra.Order.Floor.Ring

/-! The axial translation used to detect the spin Fourier sector
in Lemma 13.4, paper line 4605. -/

namespace Phi44.Proofs.Source

private noncomputable def centered {N : ℕ} [NeZero N] (p : TorusSite N) (k : Fin 4) : ℝ :=
  2 * Real.pi * ((p k).valMinAbs : ℝ) / N

private theorem centered_abs {N : ℕ} [NeZero N] (p : TorusSite N) (k : Fin 4) :
    |centered p k| ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h : ((p k).valMinAbs.natAbs : ℝ) * 2 ≤ N := by
    exact_mod_cast (Nat.le_div_two_iff_mul_two_le.mp (p k).natAbs_valMinAbs_le)
  unfold centered
  rw [abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_iff₀ hN).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])

private theorem formWave_axial {N : ℕ} [NeZero N] (p : TorusSite N) (k : Fin 4) (m : ℕ) :
    formWave p (m • unitSite k) =
      Complex.exp ((((m : ℝ) * centered p k : ℝ) : ℂ) * Complex.I) := by
  have hh (i : Fin 4) :
      (m • (unitSite k : TorusSite N)) i = if i = k then (m : ZMod N) else 0 := by
    by_cases h : i = k
    · simp [Pi.smul_apply, unitSite, h]
    · simp [Pi.smul_apply, unitSite, h]
  rw [formWave_char]
  have hsum : ∑ i, p i * (m • unitSite k) i = p k * (m : ZMod N) := by
    simp [hh, mul_ite]
  rw [hsum, ← ZMod.coe_valMinAbs (p k), ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold centered
  push_cast
  ring_nf

/-- Some axial shift by at most (π + 1) b ℓ_i has phase difference at least one.
The coordinate is chosen to maximize the absolute centered momentum. -/
public theorem exists_quarterShift {N b : ℕ} [NeZero N] (hb : 2 ≤ b) {p : TorusSite N} (hp : p ≠ 0) :
    let i := momentumLevel b (momNorm p)
    ∃ (k : Fin 4) (m : ℕ), 0 < m ∧
      (m : ℝ) ≤ (Real.pi + 1) * (b : ℝ) * (b : ℝ) ^ i ∧
      1 ≤ ‖1 - formWave p (m • unitSite k)‖ := by
  intro i
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun l => |centered p l|) Finset.univ_nonempty
  let a := |centered p k|
  have hpa : momNorm p ≤ 2 * a := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold momNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ _ : Fin 4, a ^ 2 := by
        apply Finset.sum_le_sum
        intro l hl
        have h := pow_le_pow_left₀ (abs_nonneg _) (hk l hl) 2
        simpa only [sq_abs, centered, a] using h
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]; ring
  have hp₀ := momNorm_pos hp
  have ha : 0 < a := by linarith only [hp₀, hpa]
  let m := ⌈Real.pi / (2 * a)⌉₊
  have hlow : Real.pi / (2 * a) ≤ m := Nat.le_ceil _
  have hhigh : (m : ℝ) < Real.pi / (2 * a) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hMin : (b : ℝ)⁻¹ ≤ (b : ℝ) ^ i * momNorm p := (momentumLevel_spec hb hp₀).1
  have hScale : (momNorm p)⁻¹ ≤ b * (b : ℝ) ^ i := by
    apply (inv_le_comm₀ hp₀ (by positivity)).2
    rw [mul_inv, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hb₀ i)]
    exact hMin.trans_eq (mul_comm _ _)
  have hbscale : 1 ≤ (b : ℝ) * (b : ℝ) ^ i :=
    one_le_mul_of_one_le_of_one_le hb₁ (one_le_pow₀ hb₁)
  refine ⟨k, m, ?_, ?_, ?_⟩
  · exact_mod_cast (div_pos Real.pi_pos (by positivity : 0 < 2 * a)).trans_le hlow
  · have hh : Real.pi / (2 * a) ≤ Real.pi * (b * (b : ℝ) ^ i) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (((inv_le_inv₀ (by positivity) hp₀).2 hpa).trans hScale)
        Real.pi_pos.le
    have := add_le_add hh hbscale
    linarith only [this, hhigh, show (Real.pi + 1) * (b : ℝ) * (b : ℝ) ^ i =
      Real.pi * (b * (b : ℝ) ^ i) + b * (b : ℝ) ^ i by ring]
  · have hangle₁ : Real.pi / 2 ≤ (m : ℝ) * a := by
      have := (div_le_iff₀ (show 0 < 2 * a by positivity)).1 hlow
      linarith
    have hangle₂ : (m : ℝ) * a ≤ Real.pi + Real.pi / 2 := by
      have := (lt_div_iff₀ (show 0 < 2 * a by positivity)).1
        (show (m : ℝ) - 1 < Real.pi / (2 * a) by linarith only [hhigh])
      nlinarith only [this, centered_abs p k]
    have hcos₀ := Real.cos_nonpos_of_pi_div_two_le_of_le hangle₁ hangle₂
    have hcos : Real.cos ((m : ℝ) * centered p k) ≤ 0 := by
      have ha' : |(m : ℝ) * centered p k| = (m : ℝ) * a := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [← ha', Real.cos_abs] at hcos₀
      exact hcos₀
    rw [formWave_axial]
    let z := Complex.exp ((((m : ℝ) * centered p k : ℝ) : ℂ) * Complex.I)
    have hz : z.re ≤ 0 := by
      dsimp [z]
      rw [Complex.exp_ofReal_mul_I_re]
      exact hcos
    calc
      1 ≤ (1 - z).re := by simp only [Complex.sub_re, Complex.one_re]; linarith only [hz]
      _ ≤ ‖1 - z‖ := Complex.re_le_norm _

end Phi44.Proofs.Source
