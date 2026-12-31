module

public import Mathlib.Tactic.Ring
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Torus
public import YMFlow.Lib.Torus.Torus07
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart02
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Torus.Torus04

/-!
# x.laplaceasymp, helper: `Φ(exp A, exp B)` at the flat field

`F(A, B) = Φ(exp A, exp B) = W_0^Λ(exp A) + Σ_f H_{f.2}(π_f A, B_f)` (x.laplaceradius `QTorus`) is `C^n` at `0`
for every `n`, `F(0) = 0`, `DF(0) = 0`, and
`D²F(0)[(A,B),(A,B)] = Σ_{e,e'} K^Λ(e,e') ⟨A_e, A_e'⟩ + Σ_f |B_f - Σ_e T̄(f,e) A_e|²`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.LaplaceAsymp

variable {N : ℕ} {ε : ℝ} (K : Construction N ε)

/-- The derivative of `t ↦ exp(t β)` at `0`, entrywise. -/
theorem hasDerivAt_expE_line (β : Lie N) :
    HasDerivAt (fun t : ℝ => (@Lib.Taylor.expE _ (t • β))) (fun s u => β.mat s u) 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • β.mat) β.mat 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const β.mat
    rw [one_smul] at h
    exact h
  have he : HasFDerivAt (NormedSpace.exp : Lib.SUChart.Mat N → Lib.SUChart.Mat N)
      ((ContinuousLinearEquiv.refl ℝ (Lib.SUChart.Mat N) : Lib.SUChart.Mat N ≃L[ℝ] Lib.SUChart.Mat N) : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N)
      ((fun t : ℝ => t • β.mat) 0) := by
    simpa using (Lib.SUChart.hasStrictFDerivAt_exp_mat (N := N)).hasFDerivAt
  have h := he.comp_hasDerivAt (0 : ℝ) hl
  simp only [ContinuousLinearEquiv.coe_refl] at h
  have hfun : (fun t : ℝ => (@Lib.Taylor.expE _ (t • β))) = fun t s u => (NormedSpace.exp (t • β.mat)) s u := by
    funext t s u; rfl
  rw [hfun]
  refine hasDerivAt_pi.2 fun s => hasDerivAt_pi.2 fun u => ?_
  exact (Lib.Torus.entryL s u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

theorem fderiv_ucomp_zero_snd (i : Dir) (j : Lib.Misc.Idx N) (β : Lie N) :
    fderiv ℝ (Lib.Torus.ucomp K i j) 0 ((0 : Lib.Taylor.Cc K), β) = Lib.Torus.comp (β.mat j.1 j.2.1) j.2.2 := by
  have hd : DifferentiableAt ℝ (Lib.Torus.ucomp K i j) 0 :=
    (Lib.Taylor.ucomp_contDiffAt_n K i j 1).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => Lib.Torus.ucomp K i j (t • (((0 : Lib.Taylor.Cc K), β) : Lib.Taylor.Cc K × Lie N)))
      (fderiv ℝ (Lib.Torus.ucomp K i j) 0 ((0 : Lib.Taylor.Cc K), β)) 0 := by
    have hf : HasDerivAt (fun t : ℝ => t • (((0 : Lib.Taylor.Cc K), β) : Lib.Taylor.Cc K × Lie N)) ((0 : Lib.Taylor.Cc K), β) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (((0 : Lib.Taylor.Cc K), β) : Lib.Taylor.Cc K × Lie N)
    have hl : HasFDerivAt (Lib.Torus.ucomp K i j) (fderiv ℝ (Lib.Torus.ucomp K i j) 0)
        ((fun t : ℝ => t • (((0 : Lib.Taylor.Cc K), β) : Lib.Taylor.Cc K × Lie N)) 0) := by
      simpa using hd.hasFDerivAt
    exact hl.comp_hasDerivAt (0 : ℝ) hf
  have he : HasDerivAt (fun t : ℝ => (@Lib.Taylor.expE _ (t • β) j.1 j.2.1)) (β.mat j.1 j.2.1) 0 :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_expE_line β) j.1) j.2.1
  have h2 : HasDerivAt (fun t : ℝ => Lib.Torus.ucomp K i j (t • (((0 : Lib.Taylor.Cc K), β) : Lib.Taylor.Cc K × Lie N)))
      (Lib.Torus.comp (β.mat j.1 j.2.1) j.2.2) 0 := by
    have hfun : (fun t : ℝ => Lib.Torus.ucomp K i j (t • (((0 : Lib.Taylor.Cc K), β) : Lib.Taylor.Cc K × Lie N))) =
        fun t => Lib.Taylor.compL j.2.2 ((@Lib.Taylor.expE _ (t • β) j.1 j.2.1) - Lib.Taylor.qhat K i 0 j.1 j.2.1) := by
      funext t
      simp only [Lib.Torus.ucomp, Lib.Torus.phiE, Lib.Taylor.comp_eq, Prod.smul_mk, smul_zero]
    rw [hfun, Lib.Taylor.comp_eq]
    have h3 := he.sub (hasDerivAt_const (0 : ℝ) (Lib.Taylor.qhat K i 0 j.1 j.2.1))
    rw [sub_zero] at h3
    exact (Lib.Taylor.compL j.2.2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  exact h1.unique h2

theorem fderiv_ucomp_zero_gen (i : Dir) (j : Lib.Misc.Idx N) (c : Lib.Taylor.Cc K) (β : Lie N) :
    fderiv ℝ (Lib.Torus.ucomp K i j) 0 (c, β) =
      Lib.Torus.comp ((β - Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) c) ((0 : Pt ℤ), i)).mat j.1 j.2.1) j.2.2 := by
  have e : ((c, β) : Lib.Taylor.Cc K × Lie N) = (c, 0) + (0, β) := by simp
  rw [e, map_add, Lib.Taylor.fderiv_ucomp_zero, fderiv_ucomp_zero_snd, Lib.Taylor.comp_eq, Lib.Taylor.comp_eq, Lib.Taylor.comp_eq]
  have : (β - Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) c) ((0 : Pt ℤ), i)).mat =
      β.mat - (Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) c) ((0 : Pt ℤ), i)).mat := rfl
  rw [this, Matrix.sub_apply, map_sub]
  ring

/-- `D²H_i(0)[(c, β), (c, β)] = |β - (T̄ c)_{(0,i)}|²`. -/
theorem Hq_hess_zero_gen (hN : 0 < N) (i : Dir) (c : Lib.Taylor.Cc K) (β : Lie N) :
    iteratedFDeriv ℝ 2 (Lib.Torus.Hq K i) 0 ![(c, β), (c, β)] =
      ‖β - Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) c) ((0 : Pt ℤ), i)‖ ^ 2 := by
  set T := β - Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) c) ((0 : Pt ℤ), i)
  have hc : ∀ j : Lib.Misc.Idx N, ContDiffAt ℝ 2 (fun w => Lib.Torus.ucomp K i j w ^ 2) 0 := fun j =>
    (Lib.Taylor.ucomp_contDiffAt_n K i j 2).pow 2
  have hHq : Lib.Torus.Hq K i = fun w => (2 * (N : ℝ))⁻¹ • ∑ j : Lib.Misc.Idx N, Lib.Torus.ucomp K i j w ^ 2 := by
    funext w; rfl
  rw [hHq, iteratedFDeriv_const_smul_apply' (ContDiffAt.sum fun j _ => hc j),
    iteratedFDeriv_fun_sum_apply (fun j _ => hc j)]
  have e := map_sum (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Lib.Taylor.Cc K × Lie N) ℝ
    ![(c, β), (c, β)]) (fun j => iteratedFDeriv ℝ 2 (fun w => Lib.Torus.ucomp K i j w ^ 2) 0) Finset.univ
  simp only [ContinuousMultilinearMap.apply_apply] at e
  rw [_root_.smul_apply, e]
  have hj : ∀ j : Lib.Misc.Idx N, iteratedFDeriv ℝ 2 (fun w => Lib.Torus.ucomp K i j w ^ 2) 0 ![(c, β), (c, β)] =
      2 * Lib.Torus.comp (T.mat j.1 j.2.1) j.2.2 ^ 2 := by
    intro j
    rw [Lib.Taylor.iter_sq_zero (Lib.Taylor.ucomp_contDiffAt_n K i j 2) (Lib.Taylor.ucomp_zero K i j), fderiv_ucomp_zero_gen]
  simp only [hj, ← Finset.mul_sum]
  rw [Lib.Torus.sum_comp_sq (fun s t => T.mat s t), Lib.SUChart.lie_norm_sq, smul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem Hq_hasFDerivAt_zero (i : Dir) : HasFDerivAt (Lib.Torus.Hq K i) (0 : Lib.Taylor.Cc K × Lie N →L[ℝ] ℝ) 0 := by
  have hd : DifferentiableAt ℝ (Lib.Torus.Hq K i) 0 := (Lib.Taylor.Hq_contDiffAt_n K i 1).differentiableAt (by norm_num)
  have hmin : IsLocalMin (Lib.Torus.Hq K i) 0 :=
    Filter.Eventually.of_forall fun w => by rw [Lib.Torus.Hq_zero]; exact Lib.Torus.Hq_nonneg K i w
  rw [← hmin.fderiv_eq_zero]
  exact hd.hasFDerivAt

/-! ## The function `F(A, B) = Φ(exp A, exp B)` -/

variable {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (Lc : ℕ+)

theorem Fphi_hasFDerivAt_zero :
    HasFDerivAt (Lib.Taylor.Fphi K W0 Lc)
      (0 : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) →L[ℝ] ℝ) 0 := by
  unfold Lib.Taylor.Fphi
  have h1 : HasFDerivAt (fun w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
      W0.onTorus (expField w.1)) (0 : _ →L[ℝ] ℝ) 0 := by
    have h := Lib.OneStep.psi_hasFDerivAt_zero W0.toLocalTerms (K.fineSide Lc)
    have := h.comp (0 : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N))
      (hasFDerivAt_fst (𝕜 := ℝ))
    simp only [ContinuousLinearMap.zero_comp] at this
    exact this
  have h2 : ∀ f : Link (Torus Lc), HasFDerivAt
      (fun w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
        Lib.Torus.Hq K f.2 (Lib.Taylor.pairL K Lc f w)) (0 : _ →L[ℝ] ℝ) 0 := by
    intro f
    have h := Hq_hasFDerivAt_zero K f.2
    have h' : HasFDerivAt (Lib.Torus.Hq K f.2) (0 : Lib.Taylor.Cc K × Lie N →L[ℝ] ℝ) (Lib.Taylor.pairL K Lc f 0) := by
      simpa using h
    have := h'.comp (0 : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N))
      (Lib.Taylor.pairL K Lc f).hasFDerivAt
    simp only [ContinuousLinearMap.zero_comp] at this
    exact this
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun f _ => h2 f
  have h4 := h1.add h3
  simp only [Finset.sum_const_zero, add_zero] at h4
  exact h4

/-- **The Hessian at the flat field.** -/
theorem Fphi_hess (w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) :
    iteratedFDeriv ℝ 2 (Lib.Taylor.Fphi K W0 Lc) 0 ![w, w] =
      ∑ e, ∑ e', perKern (K.fineSide Lc) (K.fineSide Lc) W0.kernel e e' * inner ℝ (w.1 e) (w.1 e') +
        ∑ f, ‖w.2 f - ∑ e, TbT K.params Lc (K.fineSide Lc) f e • w.1 e‖ ^ 2 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hψ : ContDiffAt ℝ 2 (fun w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
      W0.onTorus (expField w.1)) 0 := by
    have h := Lib.OneStep.psi_contDiffAt_zero W0.toLocalTerms (K.fineSide Lc) (n := 2)
    exact ContDiffAt.comp (g := fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
      W0.onTorus (expField A)) (f := Prod.fst) 0 (by simpa using h) contDiffAt_fst
  have hH : ∀ f : Link (Torus Lc), ContDiffAt ℝ 2
      (fun w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
        Lib.Torus.Hq K f.2 (Lib.Taylor.pairL K Lc f w)) 0 := by
    intro f
    have h := Lib.Taylor.Hq_contDiffAt_n K f.2 2
    exact ContDiffAt.comp (g := Lib.Torus.Hq K f.2) (f := Lib.Taylor.pairL K Lc f) 0 (by simpa using h)
      (Lib.Taylor.pairL K Lc f).contDiff.contDiffAt
  have e0 : Lib.Taylor.Fphi K W0 Lc = (fun w => W0.onTorus (expField w.1)) +
      fun w => ∑ f, Lib.Torus.Hq K f.2 (Lib.Taylor.pairL K Lc f w) := rfl
  rw [e0, iteratedFDeriv_add_apply hψ (ContDiffAt.sum fun f _ => hH f),
    _root_.add_apply, iteratedFDeriv_fun_sum_apply (fun f _ => hH f)]
  congr 1
  · -- the action part
    have hψ' : ContDiffAt ℝ (2 : ℕ) (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
        W0.onTorus (expField A))
        ((ContinuousLinearMap.fst ℝ (Field (Torus (K.fineSide Lc)) (Lie N))
          (Field (Torus Lc) (Lie N))) 0) := by
      simpa using Lib.OneStep.psi_contDiffAt_zero W0.toLocalTerms (K.fineSide Lc) (n := 2)
    have := Lib.Taylor.iteratedFDeriv_comp_clm_at (ContinuousLinearMap.fst ℝ (Field (Torus (K.fineSide Lc)) (Lie N))
      (Field (Torus Lc) (Lie N))) hψ' (i := 2) le_rfl
    have e1 : (fun w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
        W0.onTorus (expField w.1)) = (fun A => W0.onTorus (expField A)) ∘
          (ContinuousLinearMap.fst ℝ (Field (Torus (K.fineSide Lc)) (Lie N))
            (Field (Torus Lc) (Lie N))) := rfl
    rw [e1, this, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have e2 : (fun i : Fin 2 => (ContinuousLinearMap.fst ℝ (Field (Torus (K.fineSide Lc)) (Lie N))
        (Field (Torus Lc) (Lie N))) (![w, w] i)) = ![w.1, w.1] := by
      funext i; fin_cases i <;> rfl
    simp only [map_zero]
    rw [e2, Lib.OneStep.psi_hess]
  · -- the likelihood part
    have e := map_sum (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 => Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)) ℝ ![w, w])
      (fun f => iteratedFDeriv ℝ 2 (fun w => Lib.Torus.Hq K f.2 (Lib.Taylor.pairL K Lc f w)) 0) Finset.univ
    simp only [ContinuousMultilinearMap.apply_apply] at e
    rw [e]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hH' : ContDiffAt ℝ (2 : ℕ) (Lib.Torus.Hq K f.2) (Lib.Taylor.pairL K Lc f 0) := by
      simpa using Lib.Taylor.Hq_contDiffAt_n K f.2 2
    have := Lib.Taylor.iteratedFDeriv_comp_clm_at (Lib.Taylor.pairL K Lc f) hH' (i := 2) le_rfl
    have e1 : (fun w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N) =>
        Lib.Torus.Hq K f.2 (Lib.Taylor.pairL K Lc f w)) = Lib.Torus.Hq K f.2 ∘ Lib.Taylor.pairL K Lc f := rfl
    rw [e1, this, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have e2 : (fun i : Fin 2 => Lib.Taylor.pairL K Lc f (![w, w] i)) = ![(Lib.Torus.piQ K f w.1, w.2 f), (Lib.Torus.piQ K f w.1, w.2 f)] := by
      funext i; fin_cases i <;> rfl
    rw [e2, map_zero, Hq_hess_zero_gen K hN, Lib.Taylor.Tbar_piQ]

end YMFlow.M2.Proofs.LaplaceAsymp
