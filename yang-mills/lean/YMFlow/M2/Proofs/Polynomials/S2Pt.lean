module

public import YMFlow.M2.Proofs.Polynomials.S2Rep

/-!
# Polynomials, helper (Step 2): pointwise bounds of the derivatives of `𝓜_𝓡 f`

With `G = Σ_k Γ(e₁,e₂) p_k r_k` (S2Rep): `|∂_eG|` and `|D_{e'}∂_eG|` are at most sums of products of the values of the
polynomials `p_k`, `∂p_k`, `∂²p_k` and of the sizes of the first three derivatives of `𝓡` (with the link `e₂` first).
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MvPolynomial
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

/-- `𝓜_𝓡 f` as the sum of products. -/
def Gsum (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) (B : Field (Torus Lc) (Lie N))
    (R : Field (Torus Lf) (Lie N) → ℝ) : Field (Torus Lf) (Lie N) → ℝ :=
  fun Y => ∑ k : TIdx Lf N, gT Γ k * (pK Γ J P d B k Y * rK R k Y)

theorem contDiff_rK {R : Field (Torus Lf) (Lie N) → ℝ} {n : ℕ} (hR : ContDiff ℝ (n + 1) R) (k : TIdx Lf N) :
    ContDiff ℝ n (rK R k) :=
  (hR.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

theorem enorm_le_ofReal_of_norm_le {V : Type} [NormedAddCommGroup V] {x : V} {S : ℝ} (h : ‖x‖ ≤ S) :
    ‖x‖ₑ ≤ ENNReal.ofReal S := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- **The gradient of `𝓜_𝓡 f` at a field.** -/
theorem enorm_coordGrad_Gsum_le (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ)
    (B : Field (Torus Lc) (Lie N)) {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 2 R)
    (Y : Field (Torus Lf) (Lie N)) (e : Link (Torus Lf)) :
    ‖coordGrad (Gsum Γ J P d B R) Y e‖ₑ ≤
      ∑ a, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (‖evq B (pderiv (Sum.inl e, a) (YMFlow.Lib.Poly.brP Γ J P d k.1 k.2.2)) Y‖ₑ * cdm R Y ![k.2.1] +
          ‖pK Γ J P d B k Y‖ₑ * cdm R Y ![k.2.1, e]) := by
  have h := norm_coordGrad_sum_mul_le (gT Γ) (pK Γ J P d B) (rK R)
    (fun k => (contDiff_evq _ _ 1).differentiable (by norm_num))
    (fun k => (contDiff_rK (n := 1) hR k).differentiable (by norm_num)) Y e
  refine (enorm_le_ofReal_of_norm_le h).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun k _ => by positivity]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs, ← Real.enorm_eq_ofReal_abs,
    ← Real.enorm_eq_ofReal_abs, ← Real.enorm_eq_ofReal_abs]
  refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' (le_of_eq ?_) (enorm_rK_le (hR.of_le (by norm_num)) k Y))
    (mul_le_mul' le_rfl (enorm_fderiv_rK_le hR k Y e a)))
  simp only [pK]
  rw [fderiv_evq]

/-- **The derivative along `e'` of the gradient of `𝓜_𝓡 f` at a field.** -/
theorem enorm_fderiv_coordGrad_Gsum_le (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ)
    (B : Field (Torus Lc) (Lie N)) {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 3 R)
    (Y : Field (Torus Lf) (Lie N)) (e e' : Link (Torus Lf)) :
    ‖fderiv ℝ (fun X : Lie N => coordGrad (Gsum Γ J P d B R) (Y + atLink e' X) e) 0‖ₑ ≤
      ∑ a, ∑ c, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (‖pK Γ J P d B k Y‖ₑ * cdm R Y ![k.2.1, e, e'] +
          ‖evq B (pderiv (Sum.inl e', c) (YMFlow.Lib.Poly.brP Γ J P d k.1 k.2.2)) Y‖ₑ * cdm R Y ![k.2.1, e] +
          (cdm R Y ![k.2.1] *
              ‖evq B (pderiv (Sum.inl e', c) (pderiv (Sum.inl e, a) (YMFlow.Lib.Poly.brP Γ J P d k.1 k.2.2))) Y‖ₑ +
            cdm R Y ![k.2.1, e'] *
              ‖evq B (pderiv (Sum.inl e, a) (YMFlow.Lib.Poly.brP Γ J P d k.1 k.2.2)) Y‖ₑ)) := by
  have h := norm_fderiv_coordGrad_sum_mul_le (gT Γ) (pK Γ J P d B) (rK R)
    (fun k => contDiff_evq _ _ 2) (fun k => contDiff_rK (n := 2) hR k) Y e e'
  refine (enorm_le_ofReal_of_norm_le (V := Lie N →L[ℝ] Lie N) h).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun k _ => by
    positivity]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun c _ => Finset.sum_nonneg fun k _ => by positivity]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
  have hR2 : ContDiff ℝ 2 R := hR.of_le (by norm_num)
  have hR1 : ContDiff ℝ 1 R := hR.of_le (by norm_num)
  refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_))
  · exact mul_le_mul' le_rfl (enorm_fderiv_fderiv_rK_le hR k Y e e' a c)
  · refine mul_le_mul' (le_of_eq ?_) (enorm_fderiv_rK_le hR2 k Y e a)
    simp only [pK]
    rw [fderiv_evq]
  · refine mul_le_mul' (enorm_rK_le hR1 k Y) (le_of_eq ?_)
    simp only [pK]
    rw [fderiv_fderiv_evq]
  · refine mul_le_mul' (enorm_fderiv_rK_le hR2 k Y e' c) (le_of_eq ?_)
    simp only [pK]
    rw [fderiv_evq]

end YMFlow.M2.Proofs.Polynomials
