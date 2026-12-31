module

public import YMFlow.M1.Proofs.LocalFn.Combine
public import YMFlow.M1.Proofs.LocalFn.Const
public import YMFlow.M1.Statements.Local

/-!
# LocalFn, helper: the four bounds at one level, combined
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem level_combine (F : Flow K) (M I : ℕ) (hM : F.Def M) (G : Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (k : ℕ) (hk4 : k ≤ 4) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X)
    {cP : ℝ} (hcP : 0 < cP) (Bf : Field (Torus (F.side M)) (SU N) → Field ℤ (Lie N)) {d1 d2 d4 : ℝ}
    (h1 : |F.βs M ^ (k / 2) * expM F M hM G -
        ∫ U, (polyK G X k hk4 hCk).eval (Bf U) ∂(F.law M hM)| ≤ d1)
    {qc : ℝ} (hqc : qc = gaussPolyExp (polySc cP (polyK G X k hk4 hCk)) 0 (covMulti K.params M I))
    (h2 : |(∫ U, (polySc cP (polyK G X k hk4 hCk)).eval (Bf U) ∂(F.law M hM)) - qc| ≤ d2)
    (h4 : |formGaussExp (derivForm G X k) 0 (covKernel (Kseq K.params M).transInv) -
        formGaussExp (derivForm G X k) 0 (covMulti K.params M I)| ≤ d4) :
    |F.βs M ^ (k / 2) * expM F M hM G - gaussLeading K.params M k G X| ≤
      d1 + cP⁻¹ * (d2 + cP * ((k.factorial : ℝ)⁻¹) * d4) := by
  refine combine (S0 := ∫ U, (polyK G X k hk4 hCk).eval (Bf U) ∂(F.law M hM)) hcP
    (inv_nonneg.2 (Nat.cast_nonneg _)) ?_ ?_ ?_ h1 h2 h4
  · simp only [sc_eval]
    rw [integral_const_mul]
  · rw [hqc, sc_gaussPolyExp, gauss_polyK]
  · unfold gaussLeading
    rw [div_eq_inv_mul]

theorem asym_d2 {b cs c'' Cm CB Cp4 Ca3 Ca4 ι : ℝ} (hcs : cs ≤ c'') (hCB : 0 ≤ CB)
    (hι : 0 ≤ ι) (h3 : ι * b ^ (-(5 / 12 : ℝ)) ≤ Ca3 * b ^ (-(1 / 3 : ℝ)))
    (h4 : Real.exp (-(cs * ι)) * Real.log b ^ 36 ≤ Ca4 * b ^ (-(1 / 3 : ℝ))) :
    ι * ((2 * |Cm| + 1) * (CB * b ^ (-(1 / 2 : ℝ) + 2 * (1 / 24 : ℝ)))) +
        |Cm| * Real.exp (-(c'' * ι)) * (Cp4 * Real.log b ^ 36) ≤
      ((2 * |Cm| + 1) * CB * Ca3 + |Cm| * |Cp4| * Ca4) * b ^ (-(1 / 3 : ℝ)) := by
  have hexp : (-(1 / 2 : ℝ) + 2 * (1 / 24 : ℝ)) = -(5 / 12 : ℝ) := by norm_num
  rw [hexp]
  have hc0 : 0 ≤ (2 * |Cm| + 1) * CB := by positivity
  have e1 : ι * ((2 * |Cm| + 1) * (CB * b ^ (-(5 / 12 : ℝ)))) ≤
      (2 * |Cm| + 1) * CB * Ca3 * b ^ (-(1 / 3 : ℝ)) := by
    calc _ = (2 * |Cm| + 1) * CB * (ι * b ^ (-(5 / 12 : ℝ))) := by ring
      _ ≤ (2 * |Cm| + 1) * CB * (Ca3 * b ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left h3 hc0
      _ = _ := by ring
  have hL : 0 ≤ Real.log b ^ 36 := by positivity
  have hee : Real.exp (-(c'' * ι)) ≤ Real.exp (-(cs * ι)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e2 : |Cm| * Real.exp (-(c'' * ι)) * (Cp4 * Real.log b ^ 36) ≤
      |Cm| * |Cp4| * Ca4 * b ^ (-(1 / 3 : ℝ)) := by
    calc _ ≤ |Cm| * Real.exp (-(c'' * ι)) * (|Cp4| * Real.log b ^ 36) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hL)
            (by positivity)
      _ ≤ |Cm| * Real.exp (-(cs * ι)) * (|Cp4| * Real.log b ^ 36) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hee (abs_nonneg _)) (by positivity)
      _ = |Cm| * |Cp4| * (Real.exp (-(cs * ι)) * Real.log b ^ 36) := by ring
      _ ≤ |Cm| * |Cp4| * (Ca4 * b ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  linarith

theorem asym_d4 {b cs c' C4 Ca ι : ℝ} (hcs : cs ≤ c') (hC4 : 0 ≤ C4) (hι : 0 ≤ ι)
    (h : Real.exp (-(cs * ι)) ≤ Ca * b ^ (-(1 / 3 : ℝ))) :
    C4 * Real.exp (-(c' * ι)) ≤ C4 * Ca * b ^ (-(1 / 3 : ℝ)) := by
  have hee : Real.exp (-(c' * ι)) ≤ Real.exp (-(cs * ι)) := Real.exp_le_exp.2 (by nlinarith)
  calc C4 * Real.exp (-(c' * ι)) ≤ C4 * (Ca * b ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hee.trans h) hC4
    _ = _ := by ring

theorem level_glue (F : Flow K) (M I : ℕ) (hM : F.Def M) (G : Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (k : ℕ) (hk4 : k ≤ 4) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X)
    {cP : ℝ} (hcP : 0 < cP) (Bf : Field (Torus (F.side M)) (SU N) → Field ℤ (Lie N))
    {C1 C4 Cm CB Cp4 Ca3 Ca4 Ca cs c' c'' : ℝ} (hcs' : cs ≤ c') (hcs'' : cs ≤ c'') (hCB : 0 ≤ CB)
    (hC4 : 0 ≤ C4) (h3 : (I : ℝ) * F.βs M ^ (-(5 / 12 : ℝ)) ≤ Ca3 * F.βs M ^ (-(1 / 3 : ℝ)))
    (h4a : Real.exp (-(cs * I)) * Real.log (F.βs M) ^ 36 ≤ Ca4 * F.βs M ^ (-(1 / 3 : ℝ)))
    (h4b : Real.exp (-(cs * I)) ≤ Ca * F.βs M ^ (-(1 / 3 : ℝ)))
    (h1 : |F.βs M ^ (k / 2) * expM F M hM G -
        ∫ U, (polyK G X k hk4 hCk).eval (Bf U) ∂(F.law M hM)| ≤ C1 * F.βs M ^ (-(1 / 3 : ℝ)))
    {qc : ℝ} (hqc : qc = gaussPolyExp (polySc cP (polyK G X k hk4 hCk)) 0 (covMulti K.params M I))
    (h2 : |(∫ U, (polySc cP (polyK G X k hk4 hCk)).eval (Bf U) ∂(F.law M hM)) - qc| ≤
      I * ((2 * |Cm| + 1) * (CB * F.βs M ^ (-(1 / 2 : ℝ) + 2 * (1 / 24 : ℝ)))) +
        |Cm| * Real.exp (-(c'' * I)) * (Cp4 * Real.log (F.βs M) ^ 36))
    (h4 : |formGaussExp (derivForm G X k) 0 (covKernel (Kseq K.params M).transInv) -
        formGaussExp (derivForm G X k) 0 (covMulti K.params M I)| ≤ C4 * Real.exp (-(c' * I))) :
    |F.βs M ^ (k / 2) * expM F M hM G - gaussLeading K.params M k G X| ≤
      (C1 + cP⁻¹ * ((2 * |Cm| + 1) * CB * Ca3 + |Cm| * |Cp4| * Ca4) +
        ((k.factorial : ℝ)⁻¹) * (C4 * Ca)) * F.βs M ^ (-(1 / 3 : ℝ)) := by
  have hc := level_combine F M I hM G X k hk4 hCk hcP Bf h1 hqc h2 h4
  have hI : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have e2 := asym_d2 (b := F.βs M) (Cm := Cm) (Cp4 := Cp4) hcs'' hCB hI h3 h4a
  have e4 := asym_d4 (b := F.βs M) hcs' hC4 hI h4b
  refine hc.trans ?_
  have hκ : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hcPi : 0 ≤ cP⁻¹ := (inv_pos.2 hcP).le
  calc _ ≤ C1 * F.βs M ^ (-(1 / 3 : ℝ)) + cP⁻¹ * (((2 * |Cm| + 1) * CB * Ca3 + |Cm| * |Cp4| * Ca4) *
        F.βs M ^ (-(1 / 3 : ℝ)) + cP * ((k.factorial : ℝ)⁻¹) * (C4 * Ca * F.βs M ^ (-(1 / 3 : ℝ)))) := by
        gcongr
    _ = _ := by field_simp; ring

end YMFlow.M1.LocalFn
