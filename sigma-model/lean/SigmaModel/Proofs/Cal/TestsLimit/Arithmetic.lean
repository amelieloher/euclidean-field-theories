module

public import SigmaModel.Proofs.Cal.TestsLimit.General
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The arithmetic of the error terms of `CalTestsLimit` (P2:L5184–5189)

The averaging of the bounds over the windows, and the smallness of the error terms at large depth.
-/

public section

open Filter Finset

namespace SigmaModel.CalTestsLimit

/-- The mean of square roots is at most the square root of the mean. -/
theorem sum_sqrt_div_le {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) (hy : ∀ z, 0 ≤ y z) :
    (∑ z, Real.sqrt (y z)) / m ≤ Real.sqrt ((∑ z, y z) / m) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun z => Real.sqrt (y z))
  simp only [Real.sq_sqrt (hy _), card_univ, Fintype.card_fin] at h
  rw [div_pow, div_le_div_iff₀ (pow_pos hm' 2) hm']
  nlinarith [mul_le_mul_of_nonneg_right h hm'.le]

/-- Regrouping of the last term of the bound of one window. -/
theorem le_add_mul_regroup {x A C σ S K : ℝ} (h : x ≤ A + C * (σ * S)) (hK : C * σ = K) :
    x ≤ A + K * S := by
  rwa [← hK, mul_assoc]

/-- The average over the windows of the bounds of the single windows. -/
theorem average_bound_le {m : ℕ} (hm : 0 < m) (x a b : Fin m → ℝ)
    {P Q K E0 E1 τ α β : ℝ} (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1)
    (hb : ∀ z, 0 ≤ b z)
    (h : ∀ z, x z ≤ P + Q * a z + K * Real.sqrt (2*(E0 + E1 * b z) + 2*τ^2))
    (hα : (∑ z, a z) / m ≤ α) (hβ : (∑ z, b z) / m ≤ β) :
    (∑ z, x z) / m ≤ P + Q * α + K * Real.sqrt (2*(E0 + E1 * β) + 2*τ^2) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  set y : Fin m → ℝ := fun z => 2*(E0 + E1 * b z) + 2*τ^2 with hy
  have hy0 : ∀ z, 0 ≤ y z := fun z => by
    have := mul_nonneg hE1 (hb z)
    positivity
  have h1 : (∑ z, x z) / m ≤ P + Q * ((∑ z, a z) / m) + K * ((∑ z, Real.sqrt (y z)) / m) := by
    refine (div_le_div_of_nonneg_right (sum_le_sum fun z _ => h z) hm'.le).trans_eq ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [hy]
    field_simp
  have h2 : (∑ z, y z) / m = 2*(E0 + E1 * ((∑ z, b z) / m)) + 2*τ^2 := by
    have : ∑ z, y z = m * (2*E0 + 2*τ^2) + 2*E1 * ∑ z, b z := by
      have e : ∀ z, y z = (2*E0 + 2*τ^2) + 2*E1 * b z := fun z => by
        simp only [hy]
        ring
      rw [sum_congr rfl fun z _ => e z, sum_add_distrib, sum_const, ← mul_sum, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [this]
    field_simp
    ring
  refine h1.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hα hQ))
    (mul_le_mul_of_nonneg_left ?_ hK))
  refine (sum_sqrt_div_le hm y hy0).trans (Real.sqrt_le_sqrt ?_)
  rw [h2]
  have := mul_le_mul_of_nonneg_left hβ hE1
  linarith

/-- The error of the posterior near the average, at a strength between `(H+k)/CL` and `Cb k`. -/
theorem posterior_error_le (k q PA n : ℕ) (hk : 1 ≤ k)
    {b Cb C4 CA cA Bm cm c0 N : ℝ} (hb : 0 ≤ b) (hbk : b ≤ Cb * k) (hCb : 0 ≤ Cb)
    (hC4 : 0 ≤ C4) (hCA : 0 ≤ CA) (hBm : 0 ≤ Bm) (hN : 0 ≤ N) (hNk : N ≤ C4 * (Cb * k) ^ q)
    (hcA : c0 ≤ cA) (hcm : c0 * k ≤ cm * b) :
    2*N*(n * (N * (CA * b^PA * 2^PA * Real.exp (-cA*k))) +
        4*N*((2*k+1 : ℝ)^2*(Bm * Real.exp (-cm * b)))) ≤
      (2 * C4 * Cb^(2*q) * (n * C4 * CA * Cb^PA * 2^PA + 36 * C4 * Bm)) *
        (k:ℝ)^(2*q+PA+2) * Real.exp (-c0*k) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : Real.exp (-cA*k) ≤ Real.exp (-c0*k) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hcA hk0]
  have h2 : Real.exp (-cm * b) ≤ Real.exp (-c0*k) := by
    refine Real.exp_le_exp.2 ?_
    linarith
  have h3 : (2*k+1 : ℝ)^2 ≤ 9 * (k:ℝ)^(PA+2) := by
    have : (2*k+1 : ℝ)^2 ≤ 9 * (k:ℝ)^2 := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk1 (Nat.le_add_left _ _)) (by norm_num))
  have h4 : b^PA ≤ Cb^PA * (k:ℝ)^(PA+2) := by
    refine (pow_le_pow_left₀ hb hbk PA).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (Nat.le_add_right _ _))
      (pow_nonneg hCb _)
  set Nk := C4 * (Cb * k) ^ q with hNk'
  have hNk0 : 0 ≤ Nk := hN.trans hNk
  set X := (k:ℝ)^(PA+2) with hX
  have hX0 : 0 ≤ X := pow_nonneg hk0 _
  set e := Real.exp (-c0*k) with he
  have hin1 : n * (N * (CA * b^PA * 2^PA * Real.exp (-cA*k))) ≤
      n * (Nk * (CA * (Cb^PA * X) * 2^PA * e)) := by
    gcongr
  have hin2 : 4*N*((2*k+1 : ℝ)^2*(Bm * Real.exp (-cm * b))) ≤
      4*Nk*((9 * X)*(Bm * e)) := by
    gcongr
  have hin0 : 0 ≤ n * (N * (CA * b^PA * 2^PA * Real.exp (-cA*k))) +
      4*N*((2*k+1 : ℝ)^2*(Bm * Real.exp (-cm * b))) := by
    have := pow_nonneg hb PA
    positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hNk zero_le_two) (add_le_add hin1 hin2) hin0
    (mul_nonneg zero_le_two hNk0)).trans_eq ?_
  have e1 : (k:ℝ)^(2*q+PA+2) = (k:ℝ)^q * (k:ℝ)^q * X := by
    rw [hX, ← pow_add, ← pow_add]
    congr 1
    omega
  have e2 : Cb^(2*q) = Cb^q * Cb^q := by
    rw [two_mul, pow_add]
  rw [e1, e2, hNk', mul_pow]
  ring

/-- The locality error is small at large depth. -/
theorem eventually_locality_error (q d PL : ℕ) (Cf C4 Cb σ CL : ℝ) {cL ε : ℝ} (hcL : 0 < cL)
    (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, Cf * ((1+C4) * (Cb*k)^q)^d *
      (σ * (CL * (Cb*k)^PL * Real.exp (-cL*k))) ≤ ε/4 := by
  refine (eventually_pow_mul_exp_le (Cf * (1+C4)^d * Cb^(q*d) * σ * CL * Cb^PL) (q*d+PL)
    hcL (show 0 < ε/4 by positivity)).mono fun k hk => le_trans (le_of_eq ?_) hk
  simp only [mul_pow, ← pow_mul, pow_add]
  ring

/-- The error of the posterior means is small at large depth. -/
theorem eventually_posterior_error (q d PA : ℕ) (Cbar C4 Cb E0c : ℝ) {c0 ε : ℝ} (hc0 : 0 < c0)
    (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, (Cbar * ((1+C4) * (Cb*k)^q)^d)^2 *
      (2 * (E0c * (k:ℝ)^(2*q+PA+2) * Real.exp (-c0*k))) ≤ ε^2/16 := by
  refine (eventually_pow_mul_exp_le (Cbar^2 * (1+C4)^(2*d) * Cb^(2*(q*d)) * 2 * E0c)
    (2*(q*d) + (2*q+PA+2)) hc0 (show 0 < ε^2/16 by positivity)).mono
    fun k hk => le_trans (le_of_eq ?_) hk
  have e1 : ∀ x : ℝ, x^(2*(q*d)) = ((x^q)^d)^2 := fun x => by
    rw [mul_comm 2, pow_mul, pow_mul]
  have e2 : (1+C4)^(2*d) = ((1+C4)^d)^2 := by rw [mul_comm 2, pow_mul]
  rw [pow_add (k:ℝ) (2*(q*d)), e1, e1, e2, mul_pow Cb, mul_pow (1+C4), mul_pow (Cb^q)]
  ring

/-- The scalar tail error is small at large depth. -/
theorem tail_error_le (q d : ℕ) {Cbar C4 CT b CL H ε : ℝ} {k : ℕ} (hCbar : 0 ≤ Cbar)
    (hC4 : 0 ≤ C4) (hCT : 0 ≤ CT) (hb : 1 ≤ b) (hCL : 0 < CL) (hH : 0 ≤ H) (hk : 1 ≤ k)
    (hε : 0 < ε) (hbk : (H + k) / CL ≤ b)
    (hbig : 8 * (Cbar * (1+C4)^d * CT * CL + 1) / ε ≤ k) :
    Cbar * ((1+C4) * b^q)^d * (CT * b^(-((q*d+1 : ℕ) : ℝ))) ≤ ε/8 := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hbne : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have e1 : Cbar * ((1+C4) * b^q)^d * (CT * b^(-((q*d+1 : ℕ) : ℝ))) =
      (Cbar * (1+C4)^d * CT) / b := by
    rw [Real.rpow_neg hb0, Real.rpow_natCast, mul_pow, ← pow_mul, pow_succ]
    field_simp
  have e2 : (k:ℝ) / CL ≤ b :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hH) hCL.le).trans hbk
  rw [e1]
  refine (div_le_div_of_nonneg_left (by positivity) (div_pos hk0 hCL) e2).trans ?_
  rw [div_div_eq_mul_div, div_le_iff₀ hk0]
  rw [div_le_iff₀ hε] at hbig
  nlinarith

/-- The total error at one depth, from the bounds which hold uniformly in the strength. -/
theorem total_error_le (d : ℕ) {Cf Cbar Ba Bahi N Nhi E0 E0hi τ η ηhi σ ε : ℝ}
    (hCf : 0 ≤ Cf) (hCbar : 0 ≤ Cbar) (hσ : 0 ≤ σ) (hε : 0 < ε) (hBa : 0 ≤ Ba)
    (hBab : Ba ≤ Bahi) (hN : 0 ≤ N) (hNN : N ≤ Nhi) (hE0 : 0 ≤ E0) (hE0b : E0 ≤ E0hi)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hηb : η ≤ ηhi)
    (h1 : Cf * Bahi^d * (σ * ηhi) ≤ ε/4) (h2 : (Cbar * Bahi^d)^2 * (2 * E0hi) ≤ ε^2/16)
    (h3 : Cbar * Ba^d * τ ≤ ε/8) :
    Cf * Ba^d * (σ * η) + 2 * (Cf * Ba^d + 1) * (ε / (8 * (Cf * Bahi^d + 1))) +
      Cbar * Ba^d * Real.sqrt (2*(E0 + 4*N^2 *
        (ε^2 / (32 * ((Cbar * Bahi^d)^2+1) * (4*Nhi^2+1)))) + 2*τ^2) ≤ ε := by
  set ε₃ : ℝ := ε^2 / (32 * ((Cbar * Bahi^d)^2+1) * (4*Nhi^2+1)) with hε₃
  have hε₃0 : 0 ≤ ε₃ := by positivity
  have hBahi : 0 ≤ Bahi := hBa.trans hBab
  have hBad : Ba^d ≤ Bahi^d := pow_le_pow_left₀ hBa hBab d
  have hP : Cf * Ba^d * (σ * η) ≤ ε/4 := by
    refine le_trans ?_ h1
    gcongr
  have hQ : 2 * (Cf * Ba^d + 1) * (ε / (8 * (Cf * Bahi^d + 1))) ≤ ε/4 := by
    have h4 : Cf * Ba^d + 1 ≤ Cf * Bahi^d + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hBad hCf) le_rfl
    have h5 : 0 < Cf * Bahi^d + 1 := by positivity
    have h6 : (Cf * Bahi^d + 1) * (ε / (8 * (Cf * Bahi^d + 1))) = ε/8 := by
      field_simp
    have h7 : 0 ≤ ε / (8 * (Cf * Bahi^d + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h4 h7]
  have hK : Cbar * Ba^d * Real.sqrt (2*(E0 + 4*N^2 * ε₃) + 2*τ^2) ≤ ε/2 := by
    have hKle : Cbar * Ba^d ≤ Cbar * Bahi^d := mul_le_mul_of_nonneg_left hBad hCbar
    have hK0 : 0 ≤ Cbar * Ba^d := by positivity
    have k1 : (Cbar * Ba^d)^2 * (2*E0) ≤ ε^2/16 := by
      refine le_trans ?_ h2
      exact mul_le_mul (pow_le_pow_left₀ hK0 hKle 2)
        (mul_le_mul_of_nonneg_left hE0b zero_le_two) (by positivity) (sq_nonneg _)
    have k2 : (Cbar * Ba^d)^2 * (2*(4*N^2*ε₃)) ≤ ε^2/16 := by
      have hE1 : 4*N^2 ≤ 4*Nhi^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN hNN 2) (by norm_num)
      have k3 : (Cbar * Ba^d)^2 * (2*(4*N^2*ε₃)) ≤
          ((Cbar * Bahi^d)^2+1) * (2*((4*Nhi^2+1)*ε₃)) := by
        refine mul_le_mul ((pow_le_pow_left₀ hK0 hKle 2).trans (le_add_of_nonneg_right
          zero_le_one)) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hE1.trans (le_add_of_nonneg_right zero_le_one)) hε₃0) zero_le_two
      refine k3.trans_eq ?_
      rw [hε₃]
      have k4 : (Cbar * Bahi^d)^2+1 ≠ 0 := by positivity
      have k5 : 4*Nhi^2+1 ≠ 0 := by positivity
      field_simp
      ring
    have k3 : (Cbar * Ba^d)^2 * (2*τ^2) ≤ ε^2/16 := by
      have k4 := pow_le_pow_left₀ (mul_nonneg hK0 hτ) h3 2
      rw [mul_pow] at k4
      nlinarith [sq_nonneg ε]
    have hsum : (Cbar * Ba^d)^2 * (2*(E0 + 4*N^2 * ε₃) + 2*τ^2) ≤ (ε/2)^2 := by
      nlinarith [sq_nonneg ε]
    have e : ∀ X : ℝ, Cbar * Ba^d * Real.sqrt X = Real.sqrt ((Cbar * Ba^d)^2 * X) := fun X => by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
    rw [e]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (half_pos hε).le)
  linarith

/-- A strength of at most `CL (H+k)` is at most linear in the depth. -/
theorem level_strength_le {b CL H : ℝ} {k : ℕ} (hCL : 0 ≤ CL) (hH : 0 ≤ H) (hk : 1 ≤ k)
    (hb : b ≤ CL * (H + k)) : b ≤ CL * (H+1) * k := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine hb.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCL
  have := le_mul_of_one_le_right hH h1
  rw [add_mul, one_mul]
  linarith only [this]

/-- The exponential rate in the strength is a rate in the depth. -/
theorem rate_le (cA : ℝ) {b CL H cm : ℝ} {k : ℕ} (hCL : 0 < CL) (hcm : 0 ≤ cm) (hH : 0 ≤ H)
    (hb : (H + k) / CL ≤ b) : min cA (cm / CL) * k ≤ cm * b := by
  have h1 : min cA (cm / CL) * k ≤ (cm / CL) * k :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have h2 : (k:ℝ) / CL ≤ b :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hH) hCL.le).trans hb
  refine h1.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 hcm))
  ring

/-- There is a radius at which an exponential error is as small as wanted. -/
theorem exists_radius (C : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ C * Real.exp (-c * ρ) ≤ ε := by
  obtain ⟨ρ, h1, h2⟩ := ((eventually_ge_atTop 1).and
    (eventually_pow_mul_exp_le C 0 hc hε)).exists
  refine ⟨ρ, h1, ?_⟩
  rwa [pow_zero, mul_one] at h2

end SigmaModel.CalTestsLimit
