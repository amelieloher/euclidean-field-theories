module

public import YMFlow.M2.Proofs.TorusMoment.EAff

/-!
# The moments of order `≤ 2` vanish; the cubic bound
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}
variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- The weighted entries `w(e) w'(e') D²E_X[ξδ_e, ξδ_{e'}]`. -/
def wH (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (ξ : Lie N)
    (w w' : Dir → ℝ) (e e' : Link (Torus L)) : ℝ :=
  w e.2 * w' e'.2 * hessE d X ![atLink e ξ, atLink e' ξ]

section Moments

variable (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
  (hP : 4 ≤ (L : ℕ)) (hX : 10 * sdiam X ≤ (L : ℕ)) {e₀ : Link (Torus L)} (he₀ : e₀ ∈ X)
  (ξ : Lie N) (w w' cf : Dir → ℝ) (ℓ : Pt ℤ →+ ℝ)

include hP hX he₀

theorem moment0 : ∑ e, ∑ e', wH d X ξ w w' e e' = 0 := by
  have h := (hess_gauge d X hP hX he₀ ξ (fun e => w e.2) w').1
  rw [hessE_fld] at h
  exact h

theorem moment1 :
    ∑ e, ∑ e', wH d X ξ w w' e e' * (affF cf ℓ e₀ e' - affF cf ℓ e₀ e) = 0 := by
  have h1 := (hess_gauge d X hP hX he₀ ξ (fun e => w' e.2 * affF cf ℓ e₀ e) w).2
  have h2 := (hess_gauge d X hP hX he₀ ξ (fun e => w e.2 * affF cf ℓ e₀ e) w').1
  rw [hessE_fld] at h1 h2
  have e1 : ∀ e e', wH d X ξ w w' e e' * (affF cf ℓ e₀ e' - affF cf ℓ e₀ e) =
      w e.2 * (w' e'.2 * affF cf ℓ e₀ e') * hessE d X ![atLink e ξ, atLink e' ξ] -
        w e.2 * affF cf ℓ e₀ e * w' e'.2 * hessE d X ![atLink e ξ, atLink e' ξ] := by
    intro e e'; unfold wH; ring
  simp only [e1, Finset.sum_sub_distrib]
  rw [h1, h2, sub_zero]

theorem moment2 :
    ∑ e, ∑ e', wH d X ξ w w' e e' * (affF cf ℓ e₀ e' - affF cf ℓ e₀ e) ^ 2 = 0 := by
  have h1 := (hess_gauge d X hP hX he₀ ξ (fun e => w' e.2 * affF cf ℓ e₀ e ^ 2) w).2
  have h2 := (hess_gauge d X hP hX he₀ ξ (fun e => w e.2 * affF cf ℓ e₀ e ^ 2) w').1
  have h3 : hessE d X ![fld ξ (fun e => w e.2 * affF cf ℓ e₀ e),
      fld ξ (fun e => w' e.2 * affF cf ℓ e₀ e)] = 0 := by
    rw [hessE_eq_derivX]
    exact d.E_affine X hX e₀ he₀ _ _ (isAffine_fld X e₀ ξ w cf ℓ) (isAffine_fld X e₀ ξ w' cf ℓ)
  rw [hessE_fld] at h1 h2 h3
  have e1 : ∀ e e', wH d X ξ w w' e e' * (affF cf ℓ e₀ e' - affF cf ℓ e₀ e) ^ 2 =
      w e.2 * (w' e'.2 * affF cf ℓ e₀ e' ^ 2) * hessE d X ![atLink e ξ, atLink e' ξ] -
        2 * (w e.2 * affF cf ℓ e₀ e * (w' e'.2 * affF cf ℓ e₀ e') *
          hessE d X ![atLink e ξ, atLink e' ξ]) +
        w e.2 * affF cf ℓ e₀ e ^ 2 * w' e'.2 * hessE d X ![atLink e ξ, atLink e' ξ] := by
    intro e e'; unfold wH; ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3]
  ring

end Moments

/-! ## The cubic bound -/

theorem re_im_taylor (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2 =
      ((Real.cos θ - 1 + θ ^ 2 / 2 : ℝ) : ℂ) + ((Real.sin θ - θ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem cos_taylor_le (θ : ℝ) : |Real.cos θ - 1 + θ ^ 2 / 2| ≤ 4 * |θ| ^ 3 := by
  by_cases h : |θ| ≤ 1
  · have hb := Real.cos_bound h
    have e1 : Real.cos θ - 1 + θ ^ 2 / 2 = Real.cos θ - (1 - θ ^ 2 / 2) := by ring
    rw [e1]
    refine hb.trans ?_
    have h0 := abs_nonneg θ
    have : |θ| ^ 4 ≤ |θ| ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h0 3) h
    nlinarith [pow_nonneg h0 3]
  · push Not at h
    have h3 : 1 ≤ |θ| ^ 3 := one_le_pow₀ h.le
    have h2 : θ ^ 2 ≤ |θ| ^ 3 := by
      rw [← sq_abs, pow_succ]
      exact le_mul_of_one_le_right (sq_nonneg _) h.le
    have hc := Real.abs_cos_le_one θ
    calc |Real.cos θ - 1 + θ ^ 2 / 2| ≤ |Real.cos θ| + 1 + θ ^ 2 / 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 2 / 2)]
          have := abs_sub (Real.cos θ) 1
          rw [abs_one] at this
          linarith
      _ ≤ 4 * |θ| ^ 3 := by linarith

theorem sin_taylor_le (θ : ℝ) : |Real.sin θ - θ| ≤ 4 * |θ| ^ 3 := by
  by_cases h : |θ| ≤ 1
  · have hb := Real.sin_bound h
    have h0 := abs_nonneg θ
    have h5 : |θ| ^ 5 ≤ |θ| ^ 3 := pow_le_pow_of_le_one h0 h (by norm_num)
    have e1 : Real.sin θ - θ = (Real.sin θ - (θ - θ ^ 3 / 6)) - θ ^ 3 / 6 := by ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    have : |θ ^ 3 / 6| = |θ| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
    rw [this]
    nlinarith [pow_nonneg h0 3, pow_nonneg h0 5]
  · push Not at h
    have h3 : |θ| ≤ |θ| ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have hs := Real.abs_sin_le_one θ
    have h1 : (1 : ℝ) ≤ |θ| ^ 3 := one_le_pow₀ h.le
    calc |Real.sin θ - θ| ≤ |Real.sin θ| + |θ| := abs_sub _ _
      _ ≤ 4 * |θ| ^ 3 := by linarith

theorem cexp_taylor (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I + (θ : ℂ) ^ 2 / 2‖ ≤ 8 * |θ| ^ 3 := by
  rw [re_im_taylor]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have := cos_taylor_le θ
  have := sin_taylor_le θ
  linarith

/-- **The cubic bound**: `|Σ w w' D²E_X[ξδ_e, ξδ_{e'}] e^{i(φ e' - φ e)}| ≤ 8 Σ |…| |φ e' - φ e|³`. -/
theorem wH_symbol_le (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (hP : 4 ≤ (L : ℕ)) (hX : 10 * sdiam X ≤ (L : ℕ)) {e₀ : Link (Torus L)} (he₀ : e₀ ∈ X)
    (ξ : Lie N) (w w' cf : Dir → ℝ) (ℓ : Pt ℤ →+ ℝ) :
    ‖∑ e, ∑ e', (wH d X ξ w w' e e' : ℂ) *
        Complex.exp (((affF cf ℓ e₀ e' - affF cf ℓ e₀ e : ℝ) : ℂ) * Complex.I)‖ ≤
      ∑ e, ∑ e', |wH d X ξ w w' e e'| * (8 * |affF cf ℓ e₀ e' - affF cf ℓ e₀ e| ^ 3) := by
  set T := wH d X ξ w w'
  set θ : Link (Torus L) → Link (Torus L) → ℝ := fun e e' => affF cf ℓ e₀ e' - affF cf ℓ e₀ e
  have m0 := moment0 d X hP hX he₀ ξ w w'
  have m1 := moment1 d X hP hX he₀ ξ w w' cf ℓ
  have m2 := moment2 d X hP hX he₀ ξ w w' cf ℓ
  have key : ∀ e e', (T e e' : ℂ) * Complex.exp ((θ e e' : ℂ) * Complex.I) =
      (T e e' : ℂ) * (Complex.exp ((θ e e' : ℂ) * Complex.I) - 1 - (θ e e' : ℂ) * Complex.I +
        (θ e e' : ℂ) ^ 2 / 2) + (((T e e' : ℝ) : ℂ) + ((T e e' * θ e e' : ℝ) : ℂ) * Complex.I -
          ((T e e' * θ e e' ^ 2 : ℝ) : ℂ) / 2) := by
    intro e e'; push_cast; ring
  simp only [θ] at key
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, ← Complex.ofReal_sum]
  rw [m0, m1, m2]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero, zero_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e' _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (cexp_taylor _) (abs_nonneg _)

end YMFlow.M2.Proofs.TorusMoment
