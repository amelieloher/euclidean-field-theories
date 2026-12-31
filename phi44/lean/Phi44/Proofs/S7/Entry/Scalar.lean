module

public import Phi44.Defs.S7.FirstEnergy
public import Phi44.Proofs.S7.Entry.Mode
public import Phi44.Proofs.S7.Entry.Moments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar potential at the first observation, rewritten using the
stationary point and the centered integral of paper lines 902 and 920–926. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.Entry

@[expose] public noncomputable def saddleEnergy (mass : ℝ) (hmass : -64 < mass) (u : ℝ) : ℝ :=
  let m := mode mass hmass u
  32 * (m - u) ^ 2 + mass / 2 * m ^ 2 + m ^ 4 / 4

@[expose] public noncomputable def cubic (mass g : ℝ) (hmass : -64 < mass) (u : ℝ) : ℝ :=
  √g * mode mass hmass u * inverseScale mass hmass u ^ 3

@[expose] public noncomputable def quartic (mass g : ℝ) (hmass : -64 < mass) (u : ℝ) : ℝ :=
  g * inverseScale mass hmass u ^ 4 / 4

public theorem hasDerivAt_saddleEnergy (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    HasDerivAt (saddleEnergy mass hmass) (64 * (u - mode mass hmass u)) u := by
  let m := mode mass hmass u
  let d := 64 / precision mass m
  have hd : HasDerivAt (mode mass hmass) d u := hasDerivAt_mode mass hmass u
  have hD := (((hd.sub (hasDerivAt_id u)).pow 2).const_mul 32).add
    (((hd.pow 2).const_mul (mass / 2)).add ((hd.pow 4).div_const 4))
  have hs : 64 * (m - u) + mass * m + m ^ 3 = 0 := by
    linarith only [mode_spec mass hmass u]
  convert hD using 1
  · ext v
    simp only [saddleEnergy, Pi.add_apply, Pi.pow_apply, Pi.sub_apply, id_eq]
    ring
  · change 64 * (u - m) = _
    simp only [Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change 64 * (u - m) = 32 * (2 * (m - u) * (d - 1)) +
      (mass / 2 * (2 * m * d) + 4 * m ^ 3 * d / 4)
    linear_combination -d * hs

public theorem iteratedDeriv_two_saddleEnergy (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    iteratedDeriv 2 (saddleEnergy mass hmass) u =
      64 - 4096 * inverseScale mass hmass u ^ 2 := by
  have hD : deriv (saddleEnergy mass hmass) = fun v => 64 * (v - mode mass hmass v) :=
    funext fun v => (hasDerivAt_saddleEnergy mass hmass v).deriv
  have h := (((hasDerivAt_id u).sub (hasDerivAt_mode mass hmass u)).const_mul 64).deriv
  rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_succ',
    iteratedDeriv_zero, hD]
  simp only [Pi.sub_apply, id_eq] at h
  rw [h]
  change 64 * (1 - 64 / precision mass (mode mass hmass u)) =
    64 - 4096 * inverseScale mass hmass u ^ 2
  have hs := inverseScale_sq mass hmass u
  have hp := precision_pos hmass (mode mass hmass u)
  field_simp [hp.ne']
  nlinarith only [hs]

public theorem site_unnormalized_eq (mass g : ℝ) (hg : 0 < g) (hmass : -64 < mass) (u : ℝ) :
    (∫ s : ℝ, Real.exp (-32 * (s - u / √g) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)) =
      inverseScale mass hmass u * Real.exp (-(saddleEnergy mass hmass u / g)) *
        centeredMoment 0 (cubic mass g hmass u) (quartic mass g hmass u) := by
  let m := mode mass hmass u
  let σ := inverseScale mass hmass u
  let x := m / √g
  let y := u / √g
  let V := fun s : ℝ => 32 * (s - y) ^ 2 + mass / 2 * s ^ 2 + g / 4 * s ^ 4
  let A := cubic mass g hmass u
  let B := quartic mass g hmass u
  have hr := Real.sqrt_pos.mpr hg
  have hsq := Real.sq_sqrt hg.le
  have hu : √g * y = u := mul_div_cancel₀ _ hr.ne'
  have he := centeredQuartic_identity mass g y hg hmass
  dsimp only at he
  rw [hu] at he
  change 0 < σ ∧ 0 < B ∧ A ^ 2 ≤ 4 * B / 3 ∧
    ∀ z, V (x + σ * z) - V x = z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4 at he
  have hV : V x = saddleEnergy mass hmass u / g := by
    change 32 * (m / √g - u / √g) ^ 2 + mass / 2 * (m / √g) ^ 2 + g / 4 * (m / √g) ^ 4 =
      (32 * (m - u) ^ 2 + mass / 2 * m ^ 2 + m ^ 4 / 4) / g
    have hfour : √g ^ 4 = g ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    rw [← sub_div, div_pow, div_pow, div_pow, hsq, hfour]
    field_simp [hg.ne']
  have hc : (∫ z : ℝ, Real.exp (-V (x + σ * z))) =
      σ⁻¹ * (∫ s : ℝ, Real.exp (-V s)) := by
    have hh := Measure.integral_comp_mul_left (fun s => Real.exp (-V (x + s))) σ
    rw [abs_of_pos (inv_pos.mpr he.1)] at hh
    rw [integral_add_left_eq_self x (f := fun s => Real.exp (-V s))] at hh
    simpa only [smul_eq_mul] using hh
  have hz (z : ℝ) :
      Real.exp (-V (x + σ * z)) = Real.exp (-V x) * centeredKernel A B z := by
    rw [centeredKernel, ← Real.exp_add]
    congr 1
    linarith only [he.2.2.2 z]
  simp_rw [hz] at hc
  rw [integral_const_mul, hV] at hc
  have hcancel := congrArg (σ * ·) hc
  rw [← mul_assoc σ σ⁻¹, mul_inv_cancel₀ he.1.ne', one_mul] at hcancel
  change (∫ s : ℝ, Real.exp (-32 * (s - y) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)) =
    σ * Real.exp (-(saddleEnergy mass hmass u / g)) * centeredMoment 0 A B
  rw [show (fun s : ℝ => Real.exp (-32 * (s - y) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)) =
      (fun s => Real.exp (-V s)) from funext fun _ => by unfold V; congr 1; ring]
  rw [← hcancel, mul_assoc]
  simp only [centeredMoment, pow_zero, one_mul]

public theorem sitePotential_decomposition (mass g : ℝ) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hmass : -64 < mass) (hlower : -1 ≤ mass) (u : ℝ) :
    singleSitePotential mass g (u / √g) =
      saddleEnergy mass hmass u / g - Real.log (inverseScale mass hmass u) -
        Real.log (centeredMoment 0 (cubic mass g hmass u) (quartic mass g hmass u)) := by
  let m := mode mass hmass u
  let σ := inverseScale mass hmass u
  let q := scaledMode mass hmass u
  let A := cubic mass g hmass u
  let B := quartic mass g hmass u
  obtain ⟨hσ, hσ₁, hq⟩ := scale_le_one mass hmass hlower u
  have hr := Real.sqrt_pos.mpr hg
  have hr₁ : √g ≤ 1 := by
    have hs := Real.sq_sqrt hg.le
    nlinarith only [hs, hg₁, hr]
  have hσp (k : ℕ) : σ ^ k ≤ 1 := pow_le_one₀ hσ.le hσ₁
  have hA : |A| ≤ 1 := by
    have heq : A = √g * (q * σ ^ 2) := by
      change √g * m * σ ^ 3 = √g * ((m * σ) * σ ^ 2)
      ring
    rw [heq, abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (sq_nonneg σ)]
    have hh := mul_le_mul hq (hσp 2) (sq_nonneg σ) zero_le_one
    exact (mul_le_mul hr₁ hh (by positivity) zero_le_one).trans (by norm_num)
  have hB : |B| ≤ 1 := by
    have h₀ : 0 ≤ g * σ ^ 4 / 4 := by positivity
    change |g * σ ^ 4 / 4| ≤ 1
    rw [abs_of_nonneg h₀]
    have hh := mul_le_mul hg₁ (hσp 4) (pow_nonneg hσ.le _) zero_le_one
    linarith only [hh]
  have he := centeredQuartic_identity mass g (u / √g) hg hmass
  dsimp only at he
  rw [mul_div_cancel₀ _ hr.ne'] at he
  have hd : ∀ z, z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4 :=
    centeredQuartic_lower he.2.1.le he.2.2.1
  have hZ := (show 0 < 2 * Real.exp (-3) by positivity).trans_le
    (centeredMoment_zero_lower hA hB hd)
  rw [singleSitePotential, site_unnormalized_eq mass g hg hmass,
    Real.log_mul (mul_ne_zero hσ.ne' (Real.exp_pos _).ne') hZ.ne',
    Real.log_mul hσ.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

end Phi44.Proofs.Entry
