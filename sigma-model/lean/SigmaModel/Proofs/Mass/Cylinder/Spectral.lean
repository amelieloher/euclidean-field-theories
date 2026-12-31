module

public import SigmaModel.Defs.Mass.Cylinder
public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing

/-! Spectral estimates for the cylinder moments, L6574–L6578. -/

public section

open MeasureTheory
open scoped InnerProductSpace Topology

namespace SigmaModel.MassCylinderProof

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A diagonal operator acts coordinatewise on Hilbert basis coefficients. -/
theorem diagonal_repr (e : HilbertBasis ι ℂ E) (A : E →L[ℂ] E)
    (ev : ι → ℝ) (hA : ∀ i, A (e i) = (ev i : ℂ) • e i) (x : E) (i : ι) :
    e.repr (A x) i = (ev i : ℂ) * e.repr x i := by
  classical
  have h := ((e.hasSum_repr x).mapL A).mapL (innerSL ℂ (e i))
  have he (j : ι) :
      (innerSL ℂ (e i)) (A (e.repr x j • e j)) =
        if j = i then (ev i : ℂ) * e.repr x i else 0 := by
    rw [map_smul, hA, innerSL_apply_apply, inner_smul_right, inner_smul_right]
    by_cases hj : j = i
    · subst j
      simp [e.orthonormal.norm_eq_one, mul_comm]
    · simp [hj, e.orthonormal.inner_eq_zero (Ne.symm hj)]
  have hs : HasSum (fun j => if j = i then (ev i : ℂ) * e.repr x i else 0)
      ((ev i : ℂ) * e.repr x i) := hasSum_ite_eq _ _
  rw [HilbertBasis.repr_apply_apply]
  rw [show (fun b => (innerSL ℂ (e i)) (A (e.repr x b • e b))) = _ from funext he] at h
  exact h.unique hs

/-- Parseval for the quadratic form of a real diagonal operator. -/
theorem diagonal_moment (e : HilbertBasis ι ℂ E) (A : E →L[ℂ] E)
    (ev : ι → ℝ) (hA : ∀ i, A (e i) = (ev i : ℂ) • e i) (x : E) :
    HasSum (fun i => ev i * ‖e.repr x i‖ ^ 2) (⟪x, A x⟫_ℂ).re := by
  have h := (Bg.KernelProof.hasSum_basis_inner e x (A x)).mapL Complex.reCLM
  convert h using 1
  funext i
  rw [diagonal_repr e A ev hA x i]
  change ev i * ‖e.repr x i‖ ^ 2 = (⟪e.repr x i, (ev i : ℂ) • e.repr x i⟫_ℂ).re
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ev i * ‖e.repr x i‖ ^ 2 = ((ev i : ℂ) * (‖e.repr x i‖ : ℂ) ^ 2).re
  norm_cast
  rfl

private theorem normalized_apply_basis {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (i : D.Index) :
    D.normalized (D.basis i) = (D.weight i : ℂ) • D.basis i := by
  rw [CountSpectrum.normalized, smul_apply, (D.isEigenbasis i).2,
    smul_smul, CountSpectrum.weight, Complex.ofReal_div, inv_mul_eq_div]

/-- Integer powers of the normalized transfer have the corresponding eigenvalues. -/
theorem normalized_pow_basis {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (t : ℕ) (i : D.Index) :
    (D.normalized ^ t) (D.basis i) = ((D.weight i ^ t : ℝ) : ℂ) • D.basis i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_apply_eq_comp, normalized_apply_basis, map_smul,
      ih, smul_smul, ← Complex.ofReal_mul, pow_succ']

theorem normalized_moment {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (t : ℕ) (f : Bg.OperatorL2 (productUnif (Fin w) n)) :
    HasSum (fun i => D.weight i ^ t * ‖D.basis.repr f i‖ ^ 2)
      (⟪f, (D.normalized ^ t) f⟫_ℂ).re :=
  diagonal_moment D.basis _ _ (normalized_pow_basis D t) f

theorem weight_nonneg {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (i : D.Index) : 0 ≤ D.weight i :=
  div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le

theorem moment_nonneg {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (t : ℕ) (f : Bg.OperatorL2 (productUnif (Fin w) n)) :
    0 ≤ (⟪f, (D.normalized ^ t) f⟫_ℂ).re :=
  (normalized_moment D t f).nonneg fun i =>
    mul_nonneg (pow_nonneg (weight_nonneg D i) _) (sq_nonneg _)

end SigmaModel.MassCylinderProof

