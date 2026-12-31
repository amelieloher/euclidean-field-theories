module

public import Phi44Eps.Proofs.S20.Kernels.Key
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Pieces
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The multipliers of `Ψ_{t,t}`, `𝒞ᵘ_{t,t'}` and `k_t k_{t'}` (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9148–9153 and 9160. On the support of `f_t` the multiplier of `D_t` is close to `d_t`, since `d_t - A ≤ D_t ≤ d_t` and `A ≤ C Ξ^{-1/2} d_t`; and `D_0 ≤ d_0 = e^{-αt} d_t ≤ C Ξ³ e^{-αt} A`. So the three
multipliers are `f_t/A`, `f_t f_{t'}/A` and `f_t f_{t'}`, times a factor `θ ∈ [0,k]` with `|θ - 1| ≤ k (Ξ^{-1/2} + Ξ³ e^{-t})`, where `t` is the smaller level.
-/

public section

namespace Phi44Eps.Proofs.LowerConst

open LowerKernel

/-- The relative error at the level `t`. -/
@[expose] noncomputable def levelErr (B : LowerBlock) (t : ℝ) : ℝ := B.Ξ ^ (-(1 / 2) : ℝ) + B.Ξ ^ 3 * Real.exp (-t)

theorem levelErr_nonneg {B : LowerBlock} (hB : Valid B) (t : ℝ) : 0 ≤ levelErr B t := by
  have := hB.two_le
  unfold levelErr; positivity

/-- A factor that is close to one. -/
@[expose] def NearOne (k : ℝ) (B : LowerBlock) (t θ : ℝ) : Prop := 0 ≤ θ ∧ θ ≤ k ∧ |θ - 1| ≤ k * levelErr B t

private theorem nearOne_one {k : ℝ} (hk : 1 ≤ k) {B : LowerBlock} (hB : Valid B) (t : ℝ) : NearOne k B t 1 :=
  ⟨zero_le_one, hk, by rw [sub_self, abs_zero]; exact mul_nonneg (by linarith) (levelErr_nonneg hB t)⟩

section

variable {B : LowerBlock} (hB : Valid B)
include hB

/-- On the support of `f_t` the number `r_t² X` lies between `Ξ⁻³` and `2/Ξ`. -/
theorem support_symF {t X : ℝ} (h : B.symF t X ≠ 0) : 1 < B.Ξ ^ 3 * (B.len t ^ 2 * X) ∧ B.Ξ * (B.len t ^ 2 * X) < 2 := by
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  constructor
  · by_contra h1
    exact h (by rw [symF_eq]; exact cutSym_eq_zero_of_le (not_lt.1 h1))
  · by_contra h1
    refine h ?_
    have h2 : 2 ≤ (B.Ξ * B.len t) ^ 2 * X / B.Ξ := by
      rw [show (B.Ξ * B.len t) ^ 2 * X / B.Ξ = B.Ξ * (B.len t ^ 2 * X) by field_simp]
      exact not_lt.1 h1
    rw [LowerBlock.symF, cubicProfile, bump_of_two_le h2, mul_zero]

private theorem symA_eq (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symA X * cutoffProfile B.ε 0 = B.d t * (B.len t ^ 2 * X) ^ (B.α / 2) := by
  have hl := B.len_pos hB.r_pos t
  rw [LowerBlock.symA, LowerBlock.d, cutMass_eq_mul_cutoffProfile, Real.mul_rpow (sq_nonneg _) hX, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, LowerBlock.α]
  have h : B.len t ^ (-alphaExp B.ε) * B.len t ^ (((2 : ℕ) : ℝ) * (alphaExp B.ε / 2)) = 1 := by
    rw [← Real.rpow_add hl, show -alphaExp B.ε + ((2 : ℕ) : ℝ) * (alphaExp B.ε / 2) = 0 by push_cast; ring, Real.rpow_zero]
  linear_combination -(cutoffProfile B.ε 0 * X ^ (alphaExp B.ε / 2)) * h

theorem symD_le (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symD t X ≤ B.d t := Cutoff.cutMultiplier_le hB.ε_pos.le hB.ε_le (B.len_pos hB.r_pos t) hX

theorem symD_nonneg (t X : ℝ) : 0 ≤ B.symD t X := Cutoff.cutMultiplier_nonneg hB.ε_pos.le hB.ε_le (B.len_pos hB.r_pos t) X

theorem d_le_den (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.d t ≤ B.symA X + B.symD t X := by
  have h0 := Cutoff.cutoffProfile_zero_pos hB.ε_pos.le hB.ε_le
  rw [den_eq hB t hX, profA]
  refine le_mul_of_one_le_right (d_pos hB.ε_pos hB.ε_le hB.r_pos t).le ?_
  rw [← div_eq_mul_inv, one_le_div h0]
  exact Cutoff.monotone_cutoffProfile hB.ε_pos.le hB.ε_le (by positivity)

theorem symD_mono {s t : ℝ} (h : s ≤ t) {X : ℝ} (hX : 0 ≤ X) : B.symD s X ≤ B.symD t X := by
  have hd (t : ℝ) := hasDerivAt_symD hB.ε_pos hB.ε_le hB.r_pos t hX
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) (fun t => ?_) h
  rw [(hd t).deriv]
  exact mul_nonneg (mul_nonneg (by linarith [(alpha_bounds hB.ε_pos hB.ε_le).1]) (d_pos hB.ε_pos hB.ε_le hB.r_pos t).le) (Real.exp_pos _).le

end

/-- `A ≤ K Ξ^{-1/2} d_t` and `d_t ≤ K Ξ³ A` on the support of `f_t`. -/
private theorem exists_ratio : ∃ K : ℝ, 0 < K ∧ ∀ B : LowerBlock, Valid B → ∀ t X : ℝ, 0 ≤ X → B.symF t X ≠ 0 →
    0 < B.symA X ∧ B.symA X ≤ K * B.Ξ ^ (-(1 / 2) : ℝ) * B.d t ∧ B.d t ≤ K * B.Ξ ^ 3 * B.symA X := by
  obtain ⟨K, hK, h⟩ := exists_profile_zero_bounds
  refine ⟨2 * K, by positivity, fun B hB t X hX hF => ?_⟩
  obtain ⟨h1, h2⟩ := h B.ε hB.ε_pos hB.ε_le
  obtain ⟨s1, s2⟩ := support_symF hB hF
  obtain ⟨a1, a2⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hB.two_le]
  have hd := d_pos hB.ε_pos hB.ε_le hB.r_pos t
  have hP := Cutoff.cutoffProfile_zero_pos hB.ε_pos.le hB.ε_le
  have he := symA_eq hB t hX
  set u := B.len t ^ 2 * X with hu
  have hu0 : 0 < u := by
    by_contra h0
    have : B.Ξ ^ 3 * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h0)
    linarith
  have hu2 : u ≤ 2 * B.Ξ⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hΞ]; linarith
  have hu1 : u ≤ 1 := by nlinarith [hB.two_le]
  have p1 : u ^ (B.α / 2) ≤ 2 * B.Ξ ^ (-(1 / 2) : ℝ) := by
    calc u ^ (B.α / 2) ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
      _ ≤ (2 * B.Ξ⁻¹) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu0.le hu2 (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * B.Ξ ^ (-(1 / 2) : ℝ) := by rw [Real.mul_rpow zero_le_two (inv_nonneg.2 hΞ.le), Real.inv_rpow hΞ.le, ← Real.rpow_neg hΞ.le]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  have p2 : 1 ≤ B.Ξ ^ 3 * u ^ (B.α / 2) := by
    have h3 : u ≤ u ^ (B.α / 2) := by
      have := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (show B.α / 2 ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    exact s1.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hA : B.symA X = B.d t * u ^ (B.α / 2) * (cutoffProfile B.ε 0)⁻¹ := by rw [← he, mul_inv_cancel_right₀ hP.ne']
  have hp0 : 0 < u ^ (B.α / 2) := Real.rpow_pos_of_pos hu0 _
  have hA0 : 0 < B.symA X := by rw [hA]; positivity
  refine ⟨hA0, ?_, ?_⟩
  · calc B.symA X ≤ B.d t * (2 * B.Ξ ^ (-(1 / 2) : ℝ)) * K := by rw [hA]; gcongr
      _ = _ := by ring
  · calc B.d t ≤ B.d t * (B.Ξ ^ 3 * u ^ (B.α / 2)) := le_mul_of_one_le_right hd.le p2
      _ = B.Ξ ^ 3 * (B.symA X * cutoffProfile B.ε 0) := by rw [he]; ring
      _ ≤ B.Ξ ^ 3 * (B.symA X * K) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (mul_pos (pow_pos hΞ 3) hA0) hK]

/-- The factor `d_t⁻¹ (D_t - D_0) A (A + D_0)⁻¹`. -/
private theorem exists_factor : ∃ k : ℝ, 1 ≤ k ∧ ∀ B : LowerBlock, Valid B → ∀ t X : ℝ, 0 ≤ t → 0 ≤ X → B.symF t X ≠ 0 →
    0 ≤ (B.d t)⁻¹ * (B.symD t X - B.symD 0 X) * (B.symA X * B.symG 0 X) ∧ (B.d t)⁻¹ * (B.symD t X - B.symD 0 X) * (B.symA X * B.symG 0 X) ≤ 1 ∧
      1 - (B.d t)⁻¹ * (B.symD t X - B.symD 0 X) * (B.symA X * B.symG 0 X) ≤ k * levelErr B t := by
  obtain ⟨K, hK, h⟩ := exists_ratio
  refine ⟨2 * K + 1, by linarith, fun B hB t X ht hX hF => ?_⟩
  obtain ⟨hA, h1, h2⟩ := h B hB t X hX hF
  have hd := d_pos hB.ε_pos hB.ε_le hB.r_pos t
  have hd0 := d_pos hB.ε_pos hB.ε_le hB.r_pos 0
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hB.two_le]
  have hD := symD_le hB t hX
  have hD0 := symD_le hB 0 hX
  have hDn := symD_nonneg hB 0 X
  have hm := symD_mono hB ht hX
  have hl := d_le_den hB t hX
  have hde : B.d 0 ≤ B.d t * Real.exp (-t) := by
    rw [d_eq_mul hB.r_pos 0 t]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hd.le
    nlinarith [(alpha_bounds hB.ε_pos hB.ε_le).1]
  set A := B.symA X
  set D := B.symD t X
  set D₀ := B.symD 0 X
  set d := B.d t
  have hden : 0 < A + D₀ := by linarith
  have hq : (d)⁻¹ * (D - D₀) * (A * B.symG 0 X) = (D - D₀) / d * (A / (A + D₀)) := by
    change (d)⁻¹ * (D - D₀) * (A * (A + D₀)⁻¹) = _
    ring
  rw [hq]
  have q1 : (D - D₀) / d ≤ 1 := by rw [div_le_one hd]; linarith
  have q2 : A / (A + D₀) ≤ 1 := by rw [div_le_one hden]; linarith
  have q0 : 0 ≤ (D - D₀) / d := div_nonneg (by linarith) hd.le
  have q3 : 0 ≤ A / (A + D₀) := by positivity
  refine ⟨mul_nonneg q0 q3, (mul_le_mul q1 q2 q3 zero_le_one).trans_eq (one_mul 1), ?_⟩
  have t1 : 1 - (D - D₀) / d ≤ K * B.Ξ ^ (-(1 / 2) : ℝ) + Real.exp (-t) := by
    rw [one_sub_div hd.ne', div_le_iff₀ hd]
    linarith
  have t2 : 1 - A / (A + D₀) ≤ K * B.Ξ ^ 3 * Real.exp (-t) := by
    rw [one_sub_div hden.ne', div_le_iff₀ hden]
    have h3 : D₀ ≤ K * B.Ξ ^ 3 * A * Real.exp (-t) := (hD0.trans hde).trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    have h4 : 0 ≤ K * B.Ξ ^ 3 * Real.exp (-t) * D₀ := by positivity
    linarith
  have t3 : Real.exp (-t) ≤ B.Ξ ^ 3 * Real.exp (-t) := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hΞ1)
  have t4 : 0 ≤ B.Ξ ^ (-(1 / 2) : ℝ) := by positivity
  have t5 : 1 - (D - D₀) / d * (A / (A + D₀)) ≤ (1 - (D - D₀) / d) + (1 - A / (A + D₀)) := by nlinarith
  have t6 : 0 ≤ B.Ξ ^ 3 * Real.exp (-t) := by positivity
  unfold levelErr
  nlinarith

/-- The three multipliers. -/
theorem exists_multipliers : ∃ k : ℝ, 1 ≤ k ∧ ∀ B : LowerBlock, Valid B → ∀ t t' X : ℝ, 0 ≤ t → t ≤ t' → 0 ≤ X →
    (∃ θ, NearOne k B t θ ∧ B.symPsi t t X = B.symF t X * (B.symA X)⁻¹ * θ) ∧
    (∃ θ, NearOne k B t θ ∧ B.symCovU t t' X = B.symF t X * B.symF t' X * (B.symA X)⁻¹ * θ) ∧
    ∃ θ, NearOne k B t θ ∧ B.symk t X * B.symk t' X = B.symF t X * B.symF t' X * θ := by
  obtain ⟨k₁, hk₁, h₁⟩ := exists_factor
  obtain ⟨K, hK, h₂⟩ := exists_ratio
  have hk : 1 ≤ k₁ * (1 + K) + 2 * K + 1 := by nlinarith
  refine ⟨k₁ * (1 + K) + 2 * K + 1, hk, fun B hB t t' X ht htt hX => ?_⟩
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hB.two_le]
  have hd := d_pos hB.ε_pos hB.ε_le hB.r_pos t
  have hd' := d_pos hB.ε_pos hB.ε_le hB.r_pos t'
  have g0 := symG_mul_den hB.ε_pos hB.ε_le hB.r_pos 0 hX
  have gt := symG_mul_den hB.ε_pos hB.ε_le hB.r_pos t hX
  have hE := levelErr_nonneg hB t
  have hΞe : B.Ξ ^ (-(1 / 2) : ℝ) ≤ levelErr B t := by
    have : 0 ≤ B.Ξ ^ 3 * Real.exp (-t) := by positivity
    unfold levelErr; linarith
  have hΞ' : B.Ξ ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΞ1 (by norm_num)
  have hΞ0 : 0 ≤ B.Ξ ^ (-(1 / 2) : ℝ) := by positivity
  by_cases hF : B.symF t X = 0
  · refine ⟨⟨1, nearOne_one hk hB t, ?_⟩, ⟨1, nearOne_one hk hB t, ?_⟩, 1, nearOne_one hk hB t, ?_⟩
    · simp [LowerBlock.symPsi, hF]
    · simp [LowerBlock.symCovU, min_eq_left htt, hF]
    · simp [LowerBlock.symk, hF]
  obtain ⟨a0, a1, a2⟩ := h₁ B hB t X ht hX hF
  obtain ⟨hA, b1, -⟩ := h₂ B hB t X hX hF
  set q := (B.d t)⁻¹ * (B.symD t X - B.symD 0 X) * (B.symA X * B.symG 0 X) with hq
  have hkE : k₁ * levelErr B t ≤ (k₁ * (1 + K) + 2 * K + 1) * levelErr B t := mul_le_mul_of_nonneg_right (by nlinarith) hE
  have hA1 : B.symA X * (B.symA X)⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
  refine ⟨⟨q, ⟨a0, a1.trans hk, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact a2.trans hkE
  · rw [LowerBlock.symPsi, hq]
    linear_combination (-(B.d t)⁻¹ * B.symF t X) * gt + (B.d t)⁻¹ * B.symF t X * g0 -
      (B.symF t X * (B.d t)⁻¹ * (B.symD t X - B.symD 0 X) * B.symG 0 X) * hA1
  · by_cases hF' : B.symF t' X = 0
    · refine ⟨1, nearOne_one hk hB t, ?_⟩
      simp [LowerBlock.symCovU, LowerBlock.symCov, min_eq_left htt, max_eq_right htt, hF']
    obtain ⟨-, c1, -⟩ := h₂ B hB t' X hX hF'
    have e1 := d_le_den hB t' hX
    have e2 := symD_le hB t' hX
    set q' := (B.symA X + B.symD t' X) / B.d t' with hq'
    have f1 : 1 ≤ q' := by rw [hq', one_le_div hd']; exact e1
    have f2 : q' ≤ 1 + K * B.Ξ ^ (-(1 / 2) : ℝ) := by rw [hq', div_le_iff₀ hd']; linarith
    have f3 : K * B.Ξ ^ (-(1 / 2) : ℝ) ≤ K := mul_le_of_le_one_right hK.le hΞ'
    refine ⟨q * q', ⟨mul_nonneg a0 (by linarith), ?_, ?_⟩, ?_⟩
    · calc q * q' ≤ 1 * (1 + K) := mul_le_mul a1 (by linarith) (by linarith) zero_le_one
        _ ≤ _ := by nlinarith
    · have g1 : |q * q' - 1| ≤ k₁ * levelErr B t * (1 + K) + K * levelErr B t := by
        have g2 : K * B.Ξ ^ (-(1 / 2) : ℝ) ≤ K * levelErr B t := mul_le_mul_of_nonneg_left hΞe hK.le
        have g3 : (1 - q) * q' ≤ k₁ * levelErr B t * (1 + K) := mul_le_mul a2 (by linarith) (by linarith) (by positivity)
        have g4 : 0 ≤ (1 - q) * q' := mul_nonneg (by linarith) (by linarith)
        have g5 : 0 ≤ K * levelErr B t := by positivity
        have g6 : 0 ≤ k₁ * levelErr B t * (1 + K) := by positivity
        rw [abs_le]
        constructor <;> nlinarith
      refine g1.trans ?_
      nlinarith
    · rw [LowerBlock.symCovU, min_eq_left htt, max_eq_right htt, LowerBlock.symCov, hq, hq', div_eq_mul_inv]
      linear_combination -(B.symF t X * B.symF t' X * (B.d t)⁻¹ * (B.d t')⁻¹ * (B.symA X + B.symD t' X) * (B.symD t X - B.symD 0 X) * B.symG 0 X) * hA1
  · by_cases hF' : B.symF t' X = 0
    · exact ⟨1, nearOne_one hk hB t, by simp [LowerBlock.symk, hF']⟩
    obtain ⟨-, c1, -⟩ := h₂ B hB t' X hX hF'
    have e1 := d_le_den hB t hX
    have e2 := symD_le hB t hX
    have e3 := symD_nonneg hB t X
    have e1' := d_le_den hB t' hX
    have e2' := symD_le hB t' hX
    have e3' := symD_nonneg hB t' X
    set q₁ := B.symD t X / B.d t with hq₁
    set q₂ := B.symD t' X / B.d t' with hq₂
    have i1 : q₁ ≤ 1 := by rw [hq₁, div_le_one hd]; exact e2
    have i2 : q₂ ≤ 1 := by rw [hq₂, div_le_one hd']; exact e2'
    have i3 : 1 - K * B.Ξ ^ (-(1 / 2) : ℝ) ≤ q₁ := by rw [hq₁, le_div_iff₀ hd]; linarith
    have i4 : 1 - K * B.Ξ ^ (-(1 / 2) : ℝ) ≤ q₂ := by rw [hq₂, le_div_iff₀ hd']; linarith
    have i5 : 0 ≤ q₁ := div_nonneg e3 hd.le
    have i6 : 0 ≤ q₂ := div_nonneg e3' hd'.le
    have i7 : q₁ * q₂ ≤ 1 := (mul_le_mul i1 i2 i6 zero_le_one).trans_eq (one_mul 1)
    refine ⟨q₁ * q₂, ⟨mul_nonneg i5 i6, i7.trans hk, ?_⟩, ?_⟩
    · have g2 : K * B.Ξ ^ (-(1 / 2) : ℝ) ≤ K * levelErr B t := mul_le_mul_of_nonneg_left hΞe hK.le
      have g3 : 1 - q₁ * q₂ ≤ (1 - q₁) + (1 - q₂) := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have g4 : 0 ≤ (k₁ * (1 + K) + 1) * levelErr B t := by positivity
      linarith
    · rw [LowerBlock.symk, LowerBlock.symk, hq₁, hq₂]
      ring

end Phi44Eps.Proofs.LowerConst
