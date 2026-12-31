module

public import YMFlow.M1.Proofs.Covariance.FrSym
import YMFlow.Lib.Misc.Misc09

/-!
# Covariance: the smoothed transverse approximants `Y S_n g` of a finitely supported field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow
open scoped Matrix

theorem symbolK0_mulVec (k : Dir → ℝ) (u : Dir → ℂ) :
    symbolK0 k *ᵥ u = (hsq k : ℂ) • u - (star (hvec k) ⬝ᵥ u) • hvec k := by
  ext i
  simp [symbolK0, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]

theorem piK_mulVec (k : Dir → ℝ) (v : Dir → ℂ) :
    piK k *ᵥ v = v - ((hsq k : ℂ)⁻¹ * (star (hvec k) ⬝ᵥ v)) • hvec k := by
  ext i
  simp [piK, piOf, projOf, Lib.Misc.hsq_dot, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  ring

/-- The multiplier rule: if `|h|² û = w v̂` then `Ŷ û = w Π v̂`. -/
theorem symbolK0_mul {k : Dir → ℝ} (hk : hsq k ≠ 0) {u v : Dir → ℂ} {w : ℂ}
    (h : (hsq k : ℂ) • u = w • v) : symbolK0 k *ᵥ u = w • (piK k *ᵥ v) := by
  have hk' : (hsq k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [symbolK0_mulVec, piK_mulVec]
  have hu : u = (w / (hsq k : ℂ)) • v := by
    have := congrArg (fun z => (hsq k : ℂ)⁻¹ • z) h
    simp only [smul_smul, inv_mul_cancel₀ hk', one_smul] at this
    rw [this]
    congr 1
    field_simp
  rw [hu]
  simp only [dotProduct_smul, smul_eq_mul, smul_sub, smul_smul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- `s(k) = 1 - |h(k)|²/16`. -/
def sfun (k : Dir → ℝ) : ℝ := 1 - hsq k / 16

/-- `S_n g = (1/16) Σ_{j<n} T^j g`. -/
def Sn (g : Link ℤ →₀ ℝ) : ℕ → Link ℤ →₀ ℝ
  | 0 => 0
  | n + 1 => Sn g n + (1 / 16 : ℝ) • (actF tc)^[n] g

theorem fourierField_zero (k : Dir → ℝ) : fourierField (0 : Field ℤ ℝ) k = 0 := by
  funext i
  simp [fourierField]

theorem fourier_iter (hL : Facts.Fourier.L1Stmt) (g : Link ℤ →₀ ℝ) (k : Dir → ℝ) (j : ℕ) :
    fourierField ⇑((actF tc)^[j] g) k = ((sfun k : ℝ) : ℂ) ^ j • fourierField ⇑g k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', fourier_actF hL, ih, csymb_tc, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, show ((1 - hsq k / 16 : ℝ) : ℂ) = ((sfun k : ℝ) : ℂ) from rfl,
      ← pow_succ']

theorem fourier_Sn (hL : Facts.Fourier.L1Stmt) (g : Link ℤ →₀ ℝ) (k : Dir → ℝ) (n : ℕ) :
    (hsq k : ℂ) • fourierField ⇑(Sn g n) k = (1 - ((sfun k : ℝ) : ℂ) ^ n) • fourierField ⇑g k := by
  induction n with
  | zero => simp [Sn, fourierField_zero]
  | succ n ih =>
    have hsum : Summable fun e => |(⇑(Sn g n)) e| := summable_finsupp _
    have hsum' : Summable fun e => |(⇑((1 / 16 : ℝ) • (actF tc)^[n] g)) e| := summable_finsupp _
    simp only [Sn, Finsupp.coe_add]
    rw [fourierField_add hsum hsum', Finsupp.coe_smul, fourierField_smul, fourier_iter hL,
      smul_add, ih]
    have hs : ((sfun k : ℝ) : ℂ) = 1 - (hsq k : ℂ) / 16 := by simp [sfun]
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [hs]
    push_cast
    ring

/-- The transform of `Y H` for a finitely supported `H` with `|h|² Ĥ = w ĝ`. -/
theorem fourier_Y {hL : Facts.Fourier.L1Stmt} {H : Link ℤ →₀ ℝ} {g : Link ℤ →₀ ℝ} {k : Dir → ℝ}
    (hk : hsq k ≠ 0) {w : ℂ} (h : (hsq k : ℂ) • fourierField ⇑H k = w • fourierField ⇑g k) :
    fourierField ⇑(actF ycK H) k = w • (piK k *ᵥ fourierField ⇑g k) := by
  rw [fourier_actF hL, csymb_yc]
  exact symbolK0_mul hk h

end YMFlow.M1.Covariance
