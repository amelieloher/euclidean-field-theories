module

public import YMFlow.M456.Proofs.QuadApprox.Scalar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# l.quadapprox, helper: the two real estimates of the core (13:326-330)

`E_eq`: `Σ_{m,m'} D_m D_{m'} x^{m₁+m'₀} y^{m'₁+m₀} = p(y+x) p(x+y)` for `D = p(X₀+X₁)`.
`g_pt`: with eigenvalues `λ_i, μ_i ∈ [0, λ_*/2]`, weights `w, w' ≥ 0`, `λ_i ≥ A` where `w_i ≠ 0`,
`cΣw ≤ A` (and the same with primes), and `|χ(t)| ≤ C_P(1+j²t)⁻³` on `[0,λ_*]`:
`Σ_{m,m'} D_m D_{m'} (Σ_i λ_i^{m₁+m'₀} λ_i⁻¹ w_i)(Σ_i μ_i^{m'₁+m₀} μ_i⁻¹ w'_i) ≤ C_P² c⁻² ρ(A) ρ(A')`,
`ρ(A) = (1+j²A)⁻³`. `iter_bound`: a pointwise bound `Σ_i f_i(k) g_i(k') ≤ B ρ(k) ρ(k')` (a.e. in `k`, then
a.e. in `k'`) gives `Σ_i ∫f_i ∫g_i ≤ B (∫ρ)²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

/-- `D = p(X₀ + X₁)`. -/
abbrev DP (P : ℝ[X]) : MvPolynomial (Fin 2) ℝ :=
  aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) P

theorem E_eq (P : ℝ[X]) (x y : ℝ) :
    ∑ mm ∈ (DP P).support ×ˢ (DP P).support, (DP P).coeff mm.1 * (DP P).coeff mm.2 *
        (x ^ (mm.1 1 + mm.2 0) * y ^ (mm.2 1 + mm.1 0)) = P.eval (y + x) * P.eval (x + y) := by
  rw [← sum_coeff_eval P y x, ← sum_coeff_eval P x y, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [pow_add, pow_add]
  ring

theorem g_pt {P : ℝ[X]} {L CP c A A' : ℝ} {j : ℕ}
    (hP : ∀ t, 0 ≤ t → t ≤ L → |P.eval t| ≤ CP * ((1 + (j : ℝ) ^ 2 * t) ^ 3)⁻¹)
    (hc : 0 < c) (hA : 0 < A) (hA' : 0 < A') {l w l' w' : Dir → ℝ}
    (hlL : ∀ i, 2 * l i ≤ L) (hw0 : ∀ i, 0 ≤ w i) (hlow : ∀ i, w i ≠ 0 → A ≤ l i)
    (hsw : c * ∑ i, w i ≤ A)
    (hlL' : ∀ i, 2 * l' i ≤ L) (hw0' : ∀ i, 0 ≤ w' i)
    (hlow' : ∀ i, w' i ≠ 0 → A' ≤ l' i) (hsw' : c * ∑ i, w' i ≤ A') :
    ∑ mm ∈ (DP P).support ×ˢ (DP P).support, (DP P).coeff mm.1 * (DP P).coeff mm.2 *
        (∑ i, l i ^ (mm.1 1 + mm.2 0) * (l i)⁻¹ * w i) * (∑ i, l' i ^ (mm.2 1 + mm.1 0) * (l' i)⁻¹ * w' i) ≤
      CP ^ 2 * (c⁻¹) ^ 2 * ((1 + (j : ℝ) ^ 2 * A) ^ 3)⁻¹ * ((1 + (j : ℝ) ^ 2 * A') ^ 3)⁻¹ := by
  set s := (DP P).support ×ˢ (DP P).support
  set ρA := ((1 + (j : ℝ) ^ 2 * A) ^ 3)⁻¹
  set ρA' := ((1 + (j : ℝ) ^ 2 * A') ^ 3)⁻¹
  have hρA : 0 ≤ ρA := by positivity
  have hρA' : 0 ≤ ρA' := by positivity
  -- the identity
  have hid : ∑ mm ∈ s, (DP P).coeff mm.1 * (DP P).coeff mm.2 *
        (∑ i, l i ^ (mm.1 1 + mm.2 0) * (l i)⁻¹ * w i) * (∑ i, l' i ^ (mm.2 1 + mm.1 0) * (l' i)⁻¹ * w' i) =
      ∑ i', ∑ i, w i * (l i)⁻¹ * (w' i' * (l' i')⁻¹) * (P.eval (l' i' + l i) * P.eval (l i + l' i')) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← E_eq P (l i) (l' i'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun mm _ => ?_
    ring
  rw [hid, Finset.sum_comm]
  -- termwise
  have hterm : ∀ i i', w i * (l i)⁻¹ * (w' i' * (l' i')⁻¹) * (P.eval (l' i' + l i) * P.eval (l i + l' i')) ≤
      (w i / A) * (w' i' / A') * (CP ^ 2 * ρA * ρA') := by
    intro i i'
    by_cases h0 : w i = 0
    · rw [h0]; simp only [zero_mul, zero_div]; exact le_rfl
    by_cases h0' : w' i' = 0
    · rw [h0']; simp only [zero_mul, mul_zero, zero_div]; exact le_rfl
    have hl := hlow i h0
    have hl' := hlow' i' h0'
    have hlpos : 0 < l i := hA.trans_le hl
    have hlpos' : 0 < l' i' := hA'.trans_le hl'
    have h1 : w i * (l i)⁻¹ ≤ w i / A := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hA hl) (hw0 i)
    have h1' : w' i' * (l' i')⁻¹ ≤ w' i' / A' := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hA' hl') (hw0' i')
    set t := l i + l' i'
    have ht0 : 0 ≤ t := by positivity
    have htL : t ≤ L := by have := hlL i; have := hlL' i'; linarith
    have hb := hP t ht0 htL
    have hj : 0 ≤ (j : ℝ) ^ 2 := by positivity
    have hsq : P.eval (l' i' + l i) * P.eval (l i + l' i') ≤ (CP * ((1 + (j : ℝ) ^ 2 * t) ^ 3)⁻¹) ^ 2 := by
      rw [add_comm (l' i'), ← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hprod : (((1 + (j : ℝ) ^ 2 * t) ^ 3)⁻¹) ^ 2 ≤ ρA * ρA' := by
      have e1 : (1 + (j : ℝ) ^ 2 * A) * (1 + (j : ℝ) ^ 2 * A') ≤ (1 + (j : ℝ) ^ 2 * t) ^ 2 := by
        have : (j : ℝ) ^ 2 * A ≤ (j : ℝ) ^ 2 * l i := mul_le_mul_of_nonneg_left hl hj
        have : (j : ℝ) ^ 2 * A' ≤ (j : ℝ) ^ 2 * l' i' := mul_le_mul_of_nonneg_left hl' hj
        have : 0 ≤ (j : ℝ) ^ 2 * A := by positivity
        have : 0 ≤ (j : ℝ) ^ 2 * A' := by positivity
        nlinarith
      have e2 : ((1 + (j : ℝ) ^ 2 * A) * (1 + (j : ℝ) ^ 2 * A')) ^ 3 ≤ ((1 + (j : ℝ) ^ 2 * t) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) e1 3
      have e3 : 0 < ((1 + (j : ℝ) ^ 2 * A) * (1 + (j : ℝ) ^ 2 * A')) ^ 3 := by positivity
      calc (((1 + (j : ℝ) ^ 2 * t) ^ 3)⁻¹) ^ 2 = (((1 + (j : ℝ) ^ 2 * t) ^ 2) ^ 3)⁻¹ := by
            rw [inv_pow, ← pow_mul, ← pow_mul]
        _ ≤ (((1 + (j : ℝ) ^ 2 * A) * (1 + (j : ℝ) ^ 2 * A')) ^ 3)⁻¹ := inv_anti₀ e3 e2
        _ = ρA * ρA' := by rw [mul_pow, mul_inv]
    have hsq' : P.eval (l' i' + l i) * P.eval (l i + l' i') ≤ CP ^ 2 * ρA * ρA' := by
      refine hsq.trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hp0 : 0 ≤ P.eval (l' i' + l i) * P.eval (l i + l' i') := by
      rw [add_comm (l' i')]; exact mul_self_nonneg _
    have hw1 : 0 ≤ w i * (l i)⁻¹ := mul_nonneg (hw0 i) (inv_nonneg.2 hlpos.le)
    have hw1' : 0 ≤ w' i' * (l' i')⁻¹ := mul_nonneg (hw0' i') (inv_nonneg.2 hlpos'.le)
    calc w i * (l i)⁻¹ * (w' i' * (l' i')⁻¹) * (P.eval (l' i' + l i) * P.eval (l i + l' i'))
        ≤ (w i / A) * (w' i' / A') * (CP ^ 2 * ρA * ρA') :=
          mul_le_mul (mul_le_mul h1 h1' hw1' (div_nonneg (hw0 i) hA.le)) hsq' hp0
            (mul_nonneg (div_nonneg (hw0 i) hA.le) (div_nonneg (hw0' i') hA'.le))
      _ = _ := rfl
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => hterm i i').trans ?_
  have hS : ∑ i, ∑ i', (w i / A) * (w' i' / A') * (CP ^ 2 * ρA * ρA') =
      (∑ i, w i / A) * (∑ i', w' i' / A') * (CP ^ 2 * ρA * ρA') := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  rw [hS]
  have hW : ∑ i, w i / A ≤ c⁻¹ := by
    rw [← Finset.sum_div, div_le_iff₀ hA, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hsw
  have hW' : ∑ i, w' i / A' ≤ c⁻¹ := by
    rw [← Finset.sum_div, div_le_iff₀ hA', inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hsw'
  have h0 : 0 ≤ ∑ i, w i / A := Finset.sum_nonneg fun i _ => div_nonneg (hw0 i) hA.le
  have h0' : 0 ≤ ∑ i, w' i / A' := Finset.sum_nonneg fun i _ => div_nonneg (hw0' i) hA'.le
  have hK : 0 ≤ CP ^ 2 * ρA * ρA' := by positivity
  calc (∑ i, w i / A) * (∑ i', w' i' / A') * (CP ^ 2 * ρA * ρA') ≤ c⁻¹ * c⁻¹ * (CP ^ 2 * ρA * ρA') :=
        mul_le_mul_of_nonneg_right (mul_le_mul hW hW' h0' (inv_nonneg.2 hc.le)) hK
    _ = _ := by ring

theorem iter_bound {μ : Measure (Dir → ℝ)} {ι : Type} (s : Finset ι) (f g : ι → (Dir → ℝ) → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ) {ρ : (Dir → ℝ) → ℝ}
    (hρ : Integrable ρ μ) {B : ℝ}
    (h : ∀ᵐ k ∂μ, ∀ᵐ k' ∂μ, ∑ i ∈ s, f i k * g i k' ≤ B * ρ k * ρ k') :
    ∑ i ∈ s, (∫ k, f i k ∂μ) * (∫ k, g i k ∂μ) ≤ B * (∫ k, ρ k ∂μ) ^ 2 := by
  have e1 : ∑ i ∈ s, (∫ k, f i k ∂μ) * (∫ k, g i k ∂μ) = ∫ k, ∑ i ∈ s, f i k * (∫ k', g i k' ∂μ) ∂μ := by
    rw [integral_finsetSum _ fun i _ => (hf i).mul_const _]
    exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm
  rw [e1]
  have hin : ∀ᵐ k ∂μ, ∑ i ∈ s, f i k * (∫ k', g i k' ∂μ) ≤ B * ρ k * ∫ k', ρ k' ∂μ := by
    filter_upwards [h] with k hk
    have e2 : ∑ i ∈ s, f i k * (∫ k', g i k' ∂μ) = ∫ k', ∑ i ∈ s, f i k * g i k' ∂μ := by
      rw [integral_finsetSum _ fun i _ => (hg i).const_mul _]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    rw [e2, ← integral_const_mul]
    exact integral_mono_ae (integrable_finsetSum _ fun i _ => (hg i).const_mul _) (hρ.const_mul _) hk
  calc ∫ k, ∑ i ∈ s, f i k * (∫ k', g i k' ∂μ) ∂μ ≤ ∫ k, B * ρ k * ∫ k', ρ k' ∂μ ∂μ :=
        integral_mono_ae (integrable_finsetSum _ fun i _ => (hf i).mul_const _)
          ((hρ.const_mul B).mul_const _) hin
    _ = B * (∫ k, ρ k ∂μ) ^ 2 := by
        rw [integral_mul_const, integral_const_mul]; ring

end YMFlow.M456.Proofs.QuadApprox
