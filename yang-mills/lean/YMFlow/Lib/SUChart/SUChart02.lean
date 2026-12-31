module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import YMFlow.M1.Statements.Basics
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.SUChart.SUChart01

/-!
# YMFlow.Lib.SUChart.SUChart02

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.Ad`
- `YMFlow.M1.Proofs.PerRule.Log`
- `YMFlow.M1.Proofs.SU.Norm`
- `YMFlow.M1.Proofs.Taylor.Schur`
- `YMFlow.M1.Proofs.TreePoly.Norm`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem coe_inv_SU (V : SU N) : ((V⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (V : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

theorem self_mul_star_SU (V : SU N) :
    (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1

theorem adSU_mat (V : SU N) (X : Lie N) :
    (adSU V X).mat = (V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem hasStrictFDerivAt_exp_mat : HasStrictFDerivAt (NormedSpace.exp : Mat N → Mat N)
    ((ContinuousLinearEquiv.refl ℝ (Mat N) : Mat N ≃L[ℝ] Mat N) : Mat N →L[ℝ] Mat N) 0 :=
  hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat N)

/-- A local inverse of `exp` at `0`. -/
def lmat (N : ℕ) : Mat N → Mat N :=
  (hasStrictFDerivAt_exp_mat (N := N)).localInverse NormedSpace.exp (ContinuousLinearEquiv.refl ℝ (Mat N)) 0

theorem eventually_lmat_exp : ∀ᶠ X in nhds (0 : Mat N), lmat N (NormedSpace.exp X) = X :=
  (hasStrictFDerivAt_exp_mat (N := N)).eventually_left_inverse

theorem eventually_exp_lmat : ∀ᶠ V in nhds (1 : Mat N), NormedSpace.exp (lmat N V) = V := by
  have h := (hasStrictFDerivAt_exp_mat (N := N)).eventually_right_inverse
  rwa [NormedSpace.exp_zero] at h

theorem lmat_one : lmat N 1 = 0 := by
  have h := (eventually_lmat_exp (N := N)).self_of_nhds
  rwa [NormedSpace.exp_zero] at h

theorem exp_scalar (c : ℂ) : NormedSpace.exp (c • (1 : Mat N)) = Complex.exp c • (1 : Mat N) := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Mat N) c
  rw [← Complex.exp_eq_exp_ℂ] at h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  exact h.symm

theorem det_exp_scalar (c : ℂ) : (NormedSpace.exp (c • (1 : Mat N))).det = Complex.exp (N * c) := by
  rw [exp_scalar, Matrix.det_smul, Matrix.det_one, mul_one, Complex.exp_nat_mul]
  simp

theorem star_lmat_eq_neg {M : Mat N} (hM : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ)
    (h1 : NormedSpace.exp (lmat N M) = M)
    (h2 : lmat N (NormedSpace.exp (star (lmat N M))) = star (lmat N M))
    (h3 : lmat N (NormedSpace.exp (-lmat N M)) = -lmat N M) : star (lmat N M) = -lmat N M := by
  have hu : star M * M = 1 := by
    have := (Matrix.mem_specialUnitaryGroup_iff.1 hM).1
    exact Unitary.star_mul_self_of_mem this
  have e1 : NormedSpace.exp (star (lmat N M)) = star M := by
    have := Matrix.exp_conjTranspose (lmat N M)
    rw [h1] at this
    exact this
  have e2 : NormedSpace.exp (-lmat N M) = star M := by
    rw [Matrix.exp_neg, h1]
    exact Matrix.inv_eq_left_inv hu
  rw [← h2, e1, ← e2, h3]

theorem trace_lmat_eq_zero {M : Mat N} (hN : 0 < N)
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) (h1 : NormedSpace.exp (lmat N M) = M)
    (hs : star (lmat N M) = -lmat N M) (h4 : ‖(lmat N M).trace‖ < 2 * Real.pi) :
    (lmat N M).trace = 0 := by
  set μ := lmat N M with hμ
  set τ := μ.trace with hτ
  have hτs : star τ = -τ := by
    have := Matrix.trace_conjTranspose μ
    have h' : Matrix.conjTranspose μ = star μ := rfl
    rw [h', hs, Matrix.trace_neg] at this
    exact this.symm
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set c : ℂ := τ / N with hc
  have hcs : star c = -c := by
    rw [hc, star_div₀, hτs]; simp [neg_div]
  set μ₀ : Mat N := μ - c • 1 with hμ₀
  have h0s : star μ₀ = -μ₀ := by
    rw [hμ₀, star_sub, hs, star_smul, hcs]; simp [neg_smul]; abel
  have h0t : μ₀.trace = 0 := by
    rw [hμ₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [hc, hNc, hτ]
  have hcomm : Commute μ₀ (c • (1 : Mat N)) := (Commute.one_right μ₀).smul_right c
  have hexp : NormedSpace.exp μ = NormedSpace.exp μ₀ * NormedSpace.exp (c • (1 : Mat N)) := by
    calc NormedSpace.exp μ = NormedSpace.exp (μ₀ + c • 1) := by congr 1; rw [hμ₀]; abel
      _ = _ := NormedSpace.exp_add_of_commute hcomm
  have hdet : (NormedSpace.exp μ).det = Complex.exp τ := by
    rw [hexp, Matrix.det_mul, det_exp_scalar]
    have := det_exp_smul μ₀ h0t 1
    rw [one_smul] at this
    rw [this, one_mul]
    congr 1; rw [hc]; field_simp
  have h1' : Complex.exp τ = 1 := by
    rw [← hdet, h1]; exact (Matrix.mem_specialUnitaryGroup_iff.1 hM).2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1'
  have hn0 : n = 0 := by
    by_contra hne
    have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have : ‖τ‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn, norm_mul]; simp [Complex.norm_I, abs_of_pos Real.pi_pos]
    have h2 : 2 * Real.pi ≤ ‖τ‖ := by
      rw [this]; nlinarith [Real.pi_pos]
    exact absurd h4 (not_lt.2 h2)
  rw [hn, hn0]; simp

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The matrix of an element of `SU(N)`. -/
abbrev mat (V : SU N) : Matrix (Fin N) (Fin N) ℂ := V.1

theorem star_mul_self (V : SU N) : star (mat V) * mat V = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1)

theorem self_mul_star (V : SU N) : mat V * star (mat V) = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1)

theorem mat_det (V : SU N) : (mat V).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2

/-- `‖V - 1‖² = 2N - 2 Re tr V`. -/
theorem frob_sq_sub_one (V : SU N) :
    ‖mat V - 1‖ ^ 2 = 2 * N - 2 * (mat V).trace.re := by
  rw [YMFlow.Lib.Misc.frob_sq]
  have h : (mat V - 1)ᴴ * (mat V - 1) = 2 • (1 : Matrix (Fin N) (Fin N) ℂ) - (mat V + (mat V)ᴴ) := by
    have := star_mul_self V
    rw [Matrix.star_eq_conjTranspose] at this
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, this]
    rw [two_smul]
    abel
  rw [h, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_conjTranspose]
  simp [Complex.sub_re, Complex.add_re]
  ring

theorem absSU_eq (hN : 0 < N) (V : SU N) : absSU V = ‖mat V - 1‖ / Real.sqrt N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 2 * rho V = ‖mat V - 1‖ ^ 2 / N := by
    rw [frob_sq_sub_one, rho]
    field_simp
  rw [absSU, h2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem absSU_sq (hN : 0 < N) (V : SU N) : absSU V ^ 2 = 2 - 2 * (mat V).trace.re / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [absSU_eq hN, div_pow, Real.sq_sqrt hN'.le, frob_sq_sub_one]
  field_simp

theorem norm_mul_unitary (M W : Matrix (Fin N) (Fin N) ℂ) (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) :
    ‖M * W‖ = ‖M‖ := by
  have h2 := Unitary.mul_star_self_of_mem hW
  have : ‖M * W‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [Matrix.star_eq_conjTranspose] at h2
    have e : (M * W)ᴴ * (M * W) = Wᴴ * (Mᴴ * M) * W := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [YMFlow.Lib.Misc.frob_sq, YMFlow.Lib.Misc.frob_sq, e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem mem_unitary (V : SU N) : mat V ∈ unitary (Matrix (Fin N) (Fin N) ℂ) :=
  (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem ad_inner (V : SU N) (X Y : Lie N) :
    inner ℝ (adSU V X) (adSU V Y) = inner ℝ X Y := by
  let U : Mat N := V
  have hU : star U * U = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  change -((U * X.mat * star U * (U * Y.mat * star U)).trace).re / N =
    -((X.mat * Y.mat).trace).re / N
  have ht : (U * X.mat * star U * (U * Y.mat * star U)).trace =
      (X.mat * Y.mat).trace := by
    calc
      _ = (U * (X.mat * (star U * U) * Y.mat) * star U).trace := by simp only [mul_assoc]
      _ = (U * (X.mat * Y.mat) * star U).trace := by rw [hU, mul_one]
      _ = ((star U * U) * (X.mat * Y.mat)).trace := by rw [trace_mul_comm, mul_assoc]
      _ = _ := by rw [hU, one_mul]
  rw [ht]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius

theorem star_mul_self' (V : SU N) : star (V : Matrix (Fin N) (Fin N) ℂ) * V = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem lieInner_adSU (V : SU N) (X : Lie N) : lieInner (adSU V X) (adSU V X) = lieInner X X := by
  unfold lieInner
  congr 2
  rw [adSU_mat]
  have h : (V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ) *
      ((V : Matrix (Fin N) (Fin N) ℂ) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ)) =
      (V : Matrix (Fin N) (Fin N) ℂ) * (X.mat * X.mat) * star (V : Matrix (Fin N) (Fin N) ℂ) := by
    calc _ = (V : Matrix (Fin N) (Fin N) ℂ) * X.mat * (star (V : Matrix (Fin N) (Fin N) ℂ) *
          (V : Matrix (Fin N) (Fin N) ℂ)) * X.mat * star (V : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [YMFlow.Lib.SUChart.star_mul_self']; simp [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, YMFlow.Lib.SUChart.star_mul_self', Matrix.one_mul]

theorem norm_adSU (V : SU N) (X : Lie N) : ‖adSU V X‖ = ‖X‖ := by
  have h : ∀ Y : Lie N, ‖Y‖ ^ 2 = lieInner Y Y := fun Y => by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have := h (adSU V X)
  rw [lieInner_adSU, ← h X] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

end YMFlow.Lib.SUChart
