module

public import YMFlow.M1.Proofs.LinkRP.Block
public import YMFlow.Lib.Misc.Misc11

/-!
# LinkRP: the coordinates `z_ι` of `SU(N)`, and `ρ(A B⁻¹) = 1 - N⁻¹ z(A)·z(B)` (note:2011)
-/

public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory

variable {N : ℕ} {L : ℕ+} {h : ℕ}

/-- The coordinate `ι` of a matrix: the real or the imaginary part of an entry. -/
def zc (N : ℕ) (ι : Lib.Misc.Idx N) (V : SU N) : ℝ :=
  if ι.2.2 then ((V : Matrix (Fin N) (Fin N) ℂ) ι.1 ι.2.1).re
  else ((V : Matrix (Fin N) (Fin N) ℂ) ι.1 ι.2.1).im

theorem continuous_zc (N : ℕ) (ι : Lib.Misc.Idx N) : Continuous (zc N ι) := by
  unfold zc
  split_ifs
  · exact Complex.continuous_re.comp
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))
  · exact Complex.continuous_im.comp
      ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))

theorem rho_mul_inv (A B : SU N) :
    rho (A * B⁻¹) = 1 - (N : ℝ)⁻¹ * ∑ ι : Lib.Misc.Idx N, zc N ι A * zc N ι B := by
  have e : (((A * B⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ).trace).re =
      ∑ ι : Lib.Misc.Idx N, zc N ι A * zc N ι B := by
    have hB : ((B⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (B : Matrix (Fin N) (Fin N) ℂ) := rfl
    have hAB : ((A * B⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) =
        (A : Matrix (Fin N) (Fin N) ℂ) * ((B⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) := rfl
    rw [hAB, hB]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
      Fintype.sum_prod_type, Fintype.sum_bool, zc, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, if_true, if_false, Bool.false_eq_true]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold rho
  rw [e, div_eq_inv_mul]

end YMFlow.M1.LinkRP
