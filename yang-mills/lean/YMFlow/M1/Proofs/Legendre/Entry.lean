module

public import YMFlow.M1.Proofs.Legendre.Transverse
public import Mathlib.Algebra.QuadraticDiscriminant
import YMFlow.Lib.Misc.Misc08

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace YMFlow.M1.Legendre

open YMFlow

theorem entry_le {C : Matrix Dir Dir ℂ} {h : Dir → ℂ} {c : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ C)
    (h1 : C ≤ ((c : ℝ) : ℂ) • piOf h) (i j : Dir) : ‖C i j‖ ≤ c := by
  have hC : C.PosSemidef := h0.posSemidef
  have hle : C ≤ ((c : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := by
    rw [Matrix.le_iff] at h1 ⊢
    have hP := (Lib.Misc.projOf_psd h).smul (Complex.zero_le_real.2 hc : (0 : ℂ) ≤ (c : ℂ))
    have := h1.add hP
    convert this using 1
    rw [piOf]
    simp only [smul_sub]
    abel
  have hdiag : ∀ i, (C i i).re ≤ c := by
    intro i
    have := (Matrix.le_iff.1 hle).diag_nonneg (i := i)
    have h2 := (Complex.nonneg_iff.1 this).1
    simpa [Matrix.sub_apply, Matrix.smul_apply] using h2
  have hdiag0 : ∀ i, 0 ≤ (C i i).re := fun i => (Complex.nonneg_iff.1 hC.diag_nonneg).1
  have hcs := Lib.Misc.psd_cs hC (Pi.single i 1) (Pi.single j 1)
  rw [Lib.Misc.single_form, Lib.Misc.single_form, Lib.Misc.single_form] at hcs
  have h3 : ‖C i j‖ ^ 2 ≤ c ^ 2 :=
    hcs.trans (by nlinarith [hdiag i, hdiag j, hdiag0 i, hdiag0 j])
  exact abs_le_of_sq_le_sq' h3 hc |>.2 |> fun h => by simpa using h

end YMFlow.M1.Legendre
