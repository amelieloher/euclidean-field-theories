module

public import Mathlib.Tactic.Module
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Misc.PI1

/-!
# x.scaling, helper: the continuum kernels scale (`b⁻²`, `b⁻²`, `b⁻³`)

`|bx|² = b²|x|²`, `𝔮(bx) = b²𝔮(x)`, `(bx)^⊥ = b x^⊥`, `ς_{bR}(bx) = ς_R(x)` and `𝔷` for `X/b²` is `b⁻²𝔷`, so
`G̊` and `S̊` for `X/b²` at `bR`, `bx` are `b⁻²` times those for `X` at `R`, `x`; `N̊ = D^{(2)}S̊` gains one more
factor `b⁻¹` from the derivative in `x`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

theorem zz_mul (X : Lie N) (c t : ℝ) :
    zfrak X (c * t) * zfrak X (c * t) = (c * c) • (zfrak X t * zfrak X t) := by
  rw [Lib.Misc.zfrak_mul, smul_mul_smul_comm]

theorem bR_pos {b : ℕ} (hb : 1 ≤ b) : (0 : ℝ) < b := by exact_mod_cast hb

theorem Scirc_scale {b : ℕ} (hb : 1 ≤ b) (X : Lie N) (t R : ℝ) (x : Dir → ℝ) :
    Scirc (fineX b X) t (b * R) ((b : ℝ) • x) = Lib.Gaussian.cb b • Scirc X t R x := by
  have hb' := bR_pos hb
  rw [Lib.Gaussian.Scirc_fineX]
  simp only [Scirc, Lib.Misc.esq_smul, Lib.Misc.qfrak_smul, Lib.Misc.varsig_smul hb', zz_mul]
  have hB : ((b : ℝ) ^ 2) ≠ 0 := by positivity
  match_scalars <;> field_simp

theorem Gcirc_scale {b : ℕ} (hb : 1 ≤ b) (X : Lie N) (t R : ℝ) (i j : Dir) (x : Dir → ℝ) :
    Gcirc (fineX b X) t (b * R) i j ((b : ℝ) • x) = Lib.Gaussian.cb b • Gcirc X t R i j x := by
  have hb' := bR_pos hb
  have hS := Scirc_scale hb X t R x
  rw [Lib.Gaussian.Scirc_fineX] at hS
  rw [Lib.Gaussian.Gcirc_fineX]
  simp only [Gcirc, hS, Lib.Misc.esq_smul, Lib.Misc.perpV_smul, Lib.Misc.varsig_smul hb', Lib.Misc.zfrak_mul, smul_mul_smul_comm]
  have hB : ((b : ℝ) ^ 2) ≠ 0 := by positivity
  split_ifs
  · match_scalars <;> field_simp
  · match_scalars <;> field_simp

/-- `S̊` for `X` at `b⁻²t` and `bR` as a function of the displacement. -/
theorem Scirc_fun_scale {b : ℕ} (hb : 1 ≤ b) (X : Lie N) (t R : ℝ) :
    Scirc X (Lib.Gaussian.cb b * t) (b * R) = fun y => Lib.Gaussian.cb b • Scirc X t R ((b : ℝ)⁻¹ • y) := by
  funext y
  have hb' := bR_pos hb
  have h := Scirc_scale hb X t R ((b : ℝ)⁻¹ • y)
  rw [Lib.Gaussian.Scirc_fineX, smul_smul, mul_inv_cancel₀ hb'.ne', one_smul] at h
  exact h

theorem posDeriv_scale {b : ℕ} (hb : 1 ≤ b) (f : (Dir → ℝ) → LieEnd N) (r : ℝ) (i : Dir) (x : Dir → ℝ) :
    posDeriv (fun y => r • f ((b : ℝ)⁻¹ • y)) i ((b : ℝ) • x) = (r * (b : ℝ)⁻¹) • posDeriv f i x := by
  have hb' := bR_pos hb
  funext α β
  simp only [posDeriv, Matrix.smul_apply, smul_eq_mul]
  have h : (fun s : ℝ => r * f ((b : ℝ)⁻¹ • ((b : ℝ) • x + s • Pi.single i 1)) α β) =
      fun s => r * (fun s' : ℝ => f (x + s' • Pi.single i 1) α β) ((b : ℝ)⁻¹ * s) := by
    funext s
    rw [smul_add, smul_smul, inv_mul_cancel₀ hb'.ne', one_smul, smul_smul]
  rw [h, deriv_const_mul_field']
  beta_reduce
  have key := deriv_comp_mul_left (b : ℝ)⁻¹ (fun s' : ℝ => f (x + s' • Pi.single i 1) α β) 0
  simp only [mul_zero, smul_eq_mul] at key
  rw [mul_assoc]
  exact congrArg (r * ·) key

theorem Ncirc_scale {b : ℕ} (hb : 1 ≤ b) (X : Lie N) (t R : ℝ) (i : Dir) (x : Dir → ℝ) :
    Ncirc (fineX b X) t (b * R) i ((b : ℝ) • x) = ((b : ℝ) ^ 3)⁻¹ • Ncirc X t R i x := by
  have hb' := bR_pos hb
  rw [Lib.Gaussian.Ncirc_fineX]
  simp only [Ncirc, Dop2, Scirc_fun_scale hb, posDeriv_scale hb, Lib.Misc.perpV_smul, Lib.Misc.zfrak_mul]
  rw [smul_mul_smul_comm, inv_smul_smul₀ hb'.ne']
  have hB : (b : ℝ) ≠ 0 := hb'.ne'
  match_scalars <;> field_simp

end YMFlow.M3.Proofs.Scaling
