module

public import YMFlow.M1.Proofs.Stability.Mnorm

/-!
# Stability: the algebra of the transverse inverse and the resolvent identity
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix

/-- The relations of a symbol `K` and its transverse inverse `C` on the complement of `h`. -/
structure TI (K C : Matrix Dir Dir ℂ) (h : Dir → ℂ) : Prop where
  Kh : K *ᵥ h = 0
  Ch : C *ᵥ h = 0
  CK : C * K = piOf h
  KC : K * C = piOf h

theorem TI.K_pi {K C : Matrix Dir Dir ℂ} {h : Dir → ℂ} (t : TI K C h) : K * piOf h = K := by
  unfold piOf
  rw [Matrix.mul_sub, Matrix.mul_one, mul_projOf, t.Kh]
  simp

theorem TI.C_pi {K C : Matrix Dir Dir ℂ} {h : Dir → ℂ} (t : TI K C h) : C * piOf h = C := by
  unfold piOf
  rw [Matrix.mul_sub, Matrix.mul_one, mul_projOf, t.Ch]
  simp

theorem TI.pi_K {K C : Matrix Dir Dir ℂ} {h : Dir → ℂ} (t : TI K C h) : piOf h * K = K :=
  calc piOf h * K = (K * C) * K := by rw [t.KC]
    _ = K * (C * K) := Matrix.mul_assoc _ _ _
    _ = K * piOf h := by rw [t.CK]
    _ = K := t.K_pi

theorem TI.pi_C {K C : Matrix Dir Dir ℂ} {h : Dir → ℂ} (t : TI K C h) : piOf h * C = C :=
  calc piOf h * C = (C * K) * C := by rw [t.CK]
    _ = C * (K * C) := Matrix.mul_assoc _ _ _
    _ = C * piOf h := by rw [t.KC]
    _ = C := t.C_pi

/-- The resolvent identity for the transverse inverses. -/
theorem TI.resolvent {X CX Y CY : Matrix Dir Dir ℂ} {h : Dir → ℂ} (tx : TI X CX h) (ty : TI Y CY h) :
    CX - CY = -(CX * (X - Y) * CY) := by
  have h1 : CX * X * CY = CY := by rw [tx.CK, ty.pi_C]
  have h2 : CX * Y * CY = CX := by rw [Matrix.mul_assoc, ty.KC, tx.C_pi]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc CX Y CY, h2]
  abel

/-- The resolvent identity for the symbols. -/
theorem TI.resolvent' {X CX Y CY : Matrix Dir Dir ℂ} {h : Dir → ℂ} (tx : TI X CX h) (ty : TI Y CY h) :
    X - Y = -(X * (CX - CY) * Y) := by
  have h1 : X * CX * Y = Y := by rw [tx.KC, ty.pi_K]
  have h2 : X * CY * Y = X := by rw [Matrix.mul_assoc, ty.CK, tx.K_pi]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  abel

end YMFlow.M1.Stability
