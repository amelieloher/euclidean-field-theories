module

public import YMFlow.M2.Proofs.ScalingAll.Sym.Mat
public import YMFlow.M1.Defs.Aliases
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Covariance of `h`, of transverse inverses and of `T̂_j` under point symmetries

With `P = Pm σ q`: `h(σq) = P h(q)`, `C_K(σq) = P C_K(q) Pᴴ` for an invariant `K`, and
`T̂_j(σq)ᴴ = P(q) T̂_j(q)ᴴ P(ℓq)ᴴ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

theorem ap_self (σ : PointSym) (q : Dir → ℝ) (a : Dir) :
    Lib.LatticeSym.ap σ q (σ.1 a) = (if σ.2 (σ.1 a) then -1 else 1) * q a := by
  rw [Lib.LatticeSym.ap_def]; simp

theorem phs_eq (σ : PointSym) (q : Dir → ℝ) (a : Dir) :
    phs σ q a = if σ.2 (σ.1 a) then -Complex.exp (-(q a : ℂ) * Complex.I) else 1 := by
  unfold phs Lib.Resolvent.fl
  rw [Lib.LatticeSym.sg_def]
  cases h : σ.2 (σ.1 a)
  · simp [Lib.OneStep.ewave_zero]
  · simp only [if_true, Lib.Resolvent.ewave_unit, ap_self, h]
    push_cast; ring_nf

theorem hvec_cov (σ : PointSym) (q : Dir → ℝ) : hvec (Lib.LatticeSym.ap σ q) = Pm σ q *ᵥ hvec q := by
  funext b
  obtain ⟨a, rfl⟩ := σ.1.surjective b
  rw [Pm, sperm_mulVec, Equiv.symm_apply_apply, phs_eq]
  unfold hvec
  rw [ap_self]
  cases h : σ.2 (σ.1 a)
  · simp
  · simp only [if_true]
    have : Complex.exp (-(q a : ℂ) * Complex.I) * Complex.exp (Complex.I * (q a : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have e : Complex.exp (Complex.I * ↑(-1 * q a)) = Complex.exp (-(q a : ℂ) * Complex.I) := by
      push_cast; ring_nf
    rw [e]
    linear_combination this

theorem projOf_cov {U : Matrix Dir Dir ℂ} (hU : Uᴴ * U = 1) (h : Dir → ℂ) :
    projOf (U *ᵥ h) = U * projOf h * Uᴴ := by
  have hd : star (U *ᵥ h) ⬝ᵥ (U *ᵥ h) = star h ⬝ᵥ h := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  unfold projOf
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem transInvMat_cov {U : Matrix Dir Dir ℂ} (hU : Uᴴ * U = 1)
    (Y : Matrix Dir Dir ℂ) (h : Dir → ℂ) :
    transInvMat (U * Y * Uᴴ) (U *ᵥ h) = U * transInvMat Y h * Uᴴ := by
  unfold transInvMat
  by_cases h0 : h = 0
  · subst h0; simp
  · have h1 : U *ᵥ h ≠ 0 := fun h2 => h0 (by
      rw [← one_mulVec h, ← hU, ← mulVec_mulVec, h2, mulVec_zero])
    rw [if_neg h0, if_neg h1, projOf_cov hU, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU,
      Matrix.inv_eq_right_inv hU, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **The transverse inverse of an invariant kernel**: `C_K(σq) = P C_K(q) Pᴴ`. -/
theorem transInv_cov {Y : Kern} (hY : Y.TransInv) (hS : Y.SymInv) (σ : PointSym) (q : Dir → ℝ) :
    Y.transInv (Lib.LatticeSym.ap σ q) = Pm σ q * Y.transInv q * (Pm σ q)ᴴ := by
  unfold Kern.transInv
  rw [symbol_cov' hY hS, hvec_cov, transInvMat_cov (ct_mul_Pm σ q)]

theorem dirichletAvg_even (L : ℕ) (u : ℂ) : dirichletAvg L (-u) = dirichletAvg L u := by
  unfold dirichletAvg
  congr 1
  refine Finset.sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ (fun _ _ => neg_neg _)
    (fun _ _ => neg_neg _) ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro n _; push_cast; ring_nf

theorem whatJ_cov (b r j : ℕ) (σ : PointSym) (q : Dir → ℝ) :
    whatJ b r j (realK (Lib.LatticeSym.ap σ q)) = whatJ b r j (realK q) := by
  unfold whatJ
  rw [← Equiv.prod_comp σ.1]
  refine Finset.prod_congr rfl fun a _ => ?_
  unfold realK
  rw [ap_self]
  split_ifs
  · push_cast; rw [neg_one_mul, dirichletAvg_even]
  · push_cast; rw [one_mul]

end YMFlow.M2.Proofs.ScalingAll
